# `flash_bwd_dot_do_o_kernel` 的 `dq_accum` 状态

清单行 `specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean` 要求首个反向 kernel 在计算 `softmax_d` 之外给出 `dq_accum` 启动后的值。本文记录 AITER 官方反向路径中谁清零该累加区，以及完整证明该行还需要什么。AITER 固定在 `bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df`，CK 取该提交的子模块（tree `43648b36…`）。行号均指这些版本。

**该行保持 `todo`。** 目前验证的 `_bwd_preprocess` 只计算 Delta，单独不能给出 `Clear_dQaccum=true` 的结果。

## 规格要求的状态更新

`flash_bwd_launch_template.lean` 82–83 行的 `f_machine` 为

```lean
fun b i h d => if input.Clear_dQaccum then 0 else state[b, i, h, d]
```

94–97 行在 `Clear_dQaccum` 为真时把同一状态列为输出。原 8 个 Goal 中 4 个为 `true`，4 个为 `false`。清零时原 kernel 还会写到每个问题末尾 tile 的余下行，最多为其后的 128 行。

`AMDGPU.Shared.Flash2.dot_do_o_state_expected` 分别陈述并证明了规格在两种情形下的取值。它约束规格，未涉及任何 AMD kernel。

## 官方路径

| 路径 | 首个 kernel | 累加区 | 清零者 |
| --- | --- | --- | --- |
| Triton `dao_ai/bwd.py` | `_bwd_preprocess`，800–887 行，唯一的存储是 887 行的 Delta | 无独立累加区，最终 `dq` 使用输入的 dtype | 主机 `dq.zero_()`，`interface_v2.py` 257、601 行，`interface_v3.py` 497 行 |
| FlyDSL `fmha_bwd_gfx942.py` | `k_delta` | 直接累加到调用者的 bf16 `dq` | 融合构建的 `k_delta` 自身，见下节 |
| CK，group、deterministic、非 QrQtrDor | `DqAccPrezeroKernel` | 工作区中的 FP32 `dq_acc` | `DqAccPrezeroKernel` |
| CK，其余需要清零的情形 | `fmha_bwd_dq_dk_dv` | 同上 | 主机 `hipMemsetAsync`，`fmha_bwd.hpp` 687–691、701–705 行 |
| ASM | 预处理 kernel 或直接进入主 kernel | FP32 或 16 位 `dq_acc_ptr` | 主机 `workspace_alloc(…, /*zero_init=*/true)` |

`csrc/py_itfs_cu/fmha_bwd_pre_post_kernel_generate.py` 只生成 `FmhaBwdOGradDotOKernel`（106 行）与 `FmhaBwdConvertQGradKernel`（251 行）。前者计算 Delta，后者转换 `dq`，均不清零累加区。

### CK

`ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp`：

- 566–583 行的 `NeedsZeroDqAcc` 决定主机是否清零。group、persistent、deterministic 的组合返回 `false`，注释说明由单独的 `DqAccPrezeroKernel` 完成。其余 persistent 或非 deterministic 情形返回 `true`，因为主 kernel 用 `atomic_add`。剩余的 deterministic 情形仅在有 mask 时返回 `true`。
- 900–901 行 `kNeedsKernelPrezeroDqAcc = kIsGroupMode && kIsDeterministic && !kUseQrQtrDorPipeline`。
- 904–935 行 `DqAccPrezeroKernel` 从 `*total_elem_ptr` 取 FP32 元素数，把 `dq_acc_ptr` 起的这些元素写成 0，末尾不足 4 个的元素由第 0 个工作组写。它不计算 Delta。

`example/ck_tile/01_fmha/codegen/ops/fmha_bwd.py` 164–173 行在同一次 `launch_kernel` 中先启动它，再启动主 kernel。183–192 行的 oneshot 版本顺序相同。

`fmha_bwd.hpp` 787 行设置 `needs_zero_dq_acc_`，主机清零见 687–691 行与 701–705 行。AITER 从 `csrc/cpp_itfs/mha_bwd.cu` 175 行以 `zero_init=false` 分配该工作区，因此清零由 CK launcher 负责。

### ASM

`csrc/cpp_itfs/mha_bwd.cu` 601–602、621–622 行以 `zero_init=true` 分配 `dq_acc_ptr`，注释写明 “ASM kernel atomically accumulates into dq_accum; require zero-init.”。`csrc/py_itfs_cu/asm_mha_bwd.cu` 134–136 行、`asm_mha_varlen_bwd.cu` 156–158 行将其实现为 `torch::zeros`。`zero_tensors` 选项（`asm_mha_varlen_bwd.cu` 172–177 行）清零的是最终梯度与 `softmax_d`。

### FlyDSL `k_delta`

这是所查路径中唯一在同一个 kernel 内计算 Delta 并清零 dQ 的官方实现，因此与 `Clear_dQaccum=true` 最接近。

- `aiter/ops/flydsl/kernels/fmha_bwd_gfx942/fmha_bwd_core.py` `_delta_body`（至 734 行）。`FUSED` 为真时 702–712 行向 `DQZ` 的 `T * H * d_qk` 个 bf16 元素写 0。740–748 行的签名带 `DQZ`，768–772 行的签名不带。
- `aiter/ops/flydsl/fmha_bwd_gfx942.py` 356–363 行只在融合构建传入 `dq`。
- `fused_role_enabled`（`fmha_bwd_core.py` 193–211 行）要求非 deterministic、环境选项 `AITER_FMHA_BWD_FLYDSL_OPT` 含 `fuse`（默认包含）、`n_split == 1` 或 `fuse_split`，且 `_geom(d_qk, d_v).fusable`。后者要求每个 wave 只有一个 dQ tile（181–185 行），因此 `d_qk` 至多为 128。

公开分派不会到达融合构建。`aiter/ops/mha.py` 5256–5282 行的 `can_impl_fmha_bwd_flydsl` 只接受 gfx942 上 `hdim_q == 192 and hdim_v == 128`，5259–5261 行的注释说明该尺寸 “never takes the atomic-dQ fused kernel”，较窄的 head dim 仅供直接调用者使用。直接入口是 `aiter/ops/flydsl/fmha_kernels.py` 3372 行的 `flydsl_flash_attn_varlen_bwd`。没有 gfx950 版本。

它与原 kernel 的差别为

- 清零对象是 bf16 的最终 `dq`，布局为 `[T, H, d_qk]`。原状态是 FP32、按 tile 重排并带 padding 的 `dq_accum`。
- 只接受 causal、bf16、THD varlen 自注意力，且头数相等。

尚未捕获其代码对象。

## 完整证明需要的内容

`Clear_dQaccum=false`，4 个 Goal

- 首个 kernel 的框架条件。对 `_bwd_preprocess`，`MemSpec.frame` 陈述除 Delta 外的字节不变。还须证明累加区与 Delta 不重叠，并把该区域的字节解释为规格的 `state`。

`Clear_dQaccum=true`，4 个 Goal，须选定一条官方路径并证明其组合

1. 清零步骤。候选为 CK `DqAccPrezeroKernel`、融合构建的 FlyDSL `k_delta`，或主机的 `hipMemsetAsync` 与 `torch::zeros`。前两者需要捕获官方代码对象并证明。主机步骤需要作为启动前内存的假设，由负责人确认是否接受。
2. 清零区域。证明写入范围覆盖规格的全部 `[b, i, h, d]`，并限定额外写入的 padding。
3. 顺序与内存可见性。证明清零先于任何累加完成，且中间没有其他写入。
4. 格式与布局。给出累加区元素的数值格式和位置，并与规格的 `state` 对应。bf16 的 `dq` 与 FP32 的 `dq_accum` 需要分别陈述。
5. 与 Delta 组合。两个步骤由不同 kernel 完成时，证明清零不改变 Delta 的输入和输出，Delta 计算不改变累加区。

合并 F2-7 与 F2-9 的 Triton 路径没有累加区。`AMDGPU.AITER.BwdNoncausal` 直接规定最终 `dQ`，其启动前的 `dq` 取值不参与结果，因此主机的 `dq.zero_()` 不是它的前提。这种合并是否算作该行的适配，由合同登记决定。

## `sm90_82bb0af90f` 的反证

`FA2/flash_bwd_dot_do_o_kernel/sm90_82bb0af90f` 同时有 Goal 和 BugDisproof，属 [dispatch-map.md](dispatch-map.md) 的 F2-6 组。源函数为 Dao-AILab/flash-attention `csrc/flash_attn/src/flash_bwd_preprocess_kernel.h` 的 `compute_dot_do_o`，实例参数为 `Clear_dQaccum=true`、`kBlockM=64`、`kHeadDim=128`、bf16。

`BugDisproof.lean` 引用 `not_null_safe_zero_headdim_bwd_crash`。它说明 `head_size=0` 时 `dq_accum_ptr` 为空指针，而 `ctaid=(0,0,0)`、`tid=0` 处的清零存储（`site 448`）无条件执行，写入全局地址 0。同目录的 `not_contiguous_dq_accum_bwd_int32_row_stride_step_overflow` 没有被 `BugDisproof.lean` 引用。

反证依赖于 kernel 自己清零累加区。两个镜像中的官方路径如下。

| 路径 | 由谁清零 | 出处 |
| --- | --- | --- |
| Triton `_bwd_preprocess` | 签名没有 `dq_accum`，主机执行 `dq.zero_()` | `interface_v2.py` 268、613 行（`581579ab`） |
| ASM | 主机 `workspace_alloc(…, zero_init=true)`，即 `torch::zeros`。分派前主机另对 `dq` 执行 `zero_()` | `mha_bwd.cu` 575、595 行，`asm_mha_bwd.cu` 134-136 行，`mha.py` 2847-2848 行（`581579ab`）。`mha_bwd.cu` 628 行，`mha.py` 2536 行（`e7d2453f`） |
| CK | `DqAccPrezeroKernel` 或主机 `hipMemsetAsync` | 见上文 CK 一节 |
| FlyDSL 融合构建 `k_delta` | kernel 自己清零 bf16 的最终 `dq` | 见上文。公开分派到不了，且没有 gfx950 版 |

- ASM 的 gfx950 分派条件要求 `hdim_q > 64`（`mha.py` 2811-2814、3675 行，`581579ab`），因此 `head_size=0` 不会选中它。
- 在 97 至 128 之外的 head size 不会进入四个 F2-7 Goal 所用的 `HEAD_DIM_V=128` 版本。
- 已采集的产物中没有以空指针清零累加区的代码对象。`DqAccPrezeroKernel` 从内存读取元素数，元素数为 0 时不写，这一条来自源码，未经证明。
- 没有在设备上运行 `head_size=0`，也没有逐条核对 CK 对该输入的分派条件。

因此，没有找到与该反证对应的 AMD 官方 kernel。最接近的是融合构建的 `k_delta`，只能由直接调用者使用。该格是否记为 skip 由负责人裁定，在此之前保持 `todo`。同实例的 Goal 需要上文「完整证明需要的内容」中 `Clear_dQaccum=true` 的组合证明。
