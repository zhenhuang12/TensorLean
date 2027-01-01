# Triton 反向 kernel 的头数在编译时固定

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 8 个 Goal，只针对下表列出的实现的证书。

请你审批的是范围：反向证书只覆盖 2 个查询头、2 个 KV 头的启动，长度可以变化，但要被 16 整除。PTX 的每个 Goal 覆盖所有头数。范围的 Lean 定义是 [BwdNoncausalShape.lean](../../../specs/AMDGPU/AITER/BwdNoncausalShape.lean) 的 `ShapeServed`。[BwdNoncausalShapeProof.lean](../../../specs/AMDGPU/AITER/BwdNoncausalShapeProof.lean) 的 `launches_served` 证明证书接受的启动恰好是这个范围，再加上该定理中 `Rest` 列出的条件：PTX 也固定的选项、grid、没有用到的步长，以及 [address-space.md](address-space.md) 的地址上限。

目前只有 gfx950 有证书，对象为 `811b8721`。gfx942 的对象 `365b305c` **没有证书**，命题与 gfx950 相同。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## 需要你先知道的两条路线

| | AITER Triton `bwd_kernel_fused_noncausal`（本页） | AITER 汇编 `dqdkdv` |
| --- | --- | --- |
| 头数 | 编译期常量，每组头数是单独的代码对象 | 启动参数 |
| 长度 | 启动参数，要被 16 整除。其他长度由别的对象处理 | 启动参数，定长与变长各有对象 |
| 排除的输入 | 见下文 | 32 位偏移回绕，定长 `Lq ≤ 16`，确定性调用，见 [offsets.md](offsets.md) 和 [routes.md](../evidence/routes.md#asm-dqdkdv) |
| 证明 | gfx950 的一个对象已证明 | **尚未证明** |
| 缺少的工具 | 无 | 直接载入 LDS 的指令，多出口流水循环的不变量，多个工作组对同一单元做浮点原子加的误差界 |

- 批准本页，只表示接受 2 个头的证书作为这些 Goal 在 Triton 路线上的结果。再加头数需要新的证书，范围也要重新审批。
- 不批准本页，这些 Goal 保持 `review` 或 `todo`，等待汇编路线。

汇编路线是否能证完是推断，没有试证。

## PTX 要求

[flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L395) 的头数、batch 和长度都是启动参数。长度为 0 至 131072（[418](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L418)）。步长和 Q、K、V、dO、dK、dV 的指针只受布局约束，没有整除要求。

8 个 Goal 的头维度都等于 128。`Is_even_MN = 1` 的 4 个 Goal 另要求定长，`Lq` 被 64 整除，`Lk` 被 128 整除（[577](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L577)），所以长度总是满足 AMD 的条件。

## AMD 的实际行为

| 固定的量 | 被排除的输入 | 官方代码 |
| --- | --- | --- |
| 头数 `HQ = HK = 2` | 其他头数 | [gfx950 4032–4033](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4032-L4033)、[gfx942 4010–4011](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4010-L4011) |
| `IS_VARLEN = 0` | 变长批次 | [gfx950 4058](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4058)、[gfx942 4036](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4036)，取值在 [gfx950 4449](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4449)、[gfx942 4427](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4427) |
| 长度的整除标记 | `Lq` 或 `Lk` 不被 16 整除 | Triton 3.8.0 按实参特化，`kernel.ttir` 的 `tt.divisibility = 16` |
| 步长和指针的整除标记 | 步长不被 16 整除，指针没有按 16 字节对齐 | 同上 |
| 步长的符号 | 负步长。PyTorch 没有负步长 | 规格 `spec` 的布局条款 |
| 存储标记 | 有一块存储达到 `2^31` 字节 | Triton 3.8.0 `backends/amd/compiler.py` 217–228，`tt.pointer_range = 32` |

除负步长外，表中各行的输入由 AITER 编译出的其他代码对象处理，这些对象没有证书。

- **自动调优**：默认开启（[gfx950 138–143](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/utils.py#L138-L143)、[gfx942 121–126](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/utils.py#L121-L126)）。Triton 按头数、长度等键（[gfx950 36–45](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L36-L45)、[gfx942 35–44](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L35-L44)）对多个配置计时，选用最快的一个。范围内的启动也可能选中另一个没有证书的对象。304 个 CU 的 gfx942 有 3 个候选配置（[gfx942 343–383](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L343-L383)）。
- **XCD 数**：对象按 `NUM_XCD = 8` 编译。gfx942 的宿主固定传 8（[4793](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4793)），gfx950 的宿主读取设备的 XCD 数（[4815](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4815)）。XCD 数不是 8 的 gfx950 设备会得到另一个对象。
- **KV 头求和**：PTX 按查询头写 dK 和 dV，AMD 对同一 KV 头的各查询头求和后写出（布局按 KV 头，[gfx950 4253–4261](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4253-L4261)、[gfx942 4231–4239](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4231-L4239)）。本页范围内每个 KV 头只有一个查询头，两种结果相同。
- **PTX 的选项**：8 个 Goal 都没有 dropout、因果掩码、窗口、ALiBi 和 softcap，这些选项不构成差异。

## 实测

`365b305c`，MI300X（gfx942），36 次运行，形状 `(B, Lq, Lk)` 为 (1,128,128)、(1,16,16)、(2,256,384)、(3,144,2048)、(1,2048,128)、(1,4096,4096)。

| 输出 | 相对误差 | 最大误差 / 容差 |
| --- | --- | ---: |
| dQ | 2.2e-3 至 2.6e-3 | 0.010 |
| dK | 2.2e-3 至 2.7e-3 | 0.014 |
| dV | 2.2e-3 至 2.4e-3 | 0.066 |

`811b8721`，MI355X（gfx950），形状相同，36 次运行中有 27 次启动本对象，下表只统计这 27 次。其余 9 次由默认调优选了别的代码对象。

| 输出 | 相对误差 | 最大误差 / 容差 |
| --- | --- | ---: |
| dQ | 2.2e-3 至 2.6e-3 | 0.010 |
| dK | 2.2e-3 至 2.7e-3 | 0.015 |
| dV | 2.2e-3 至 2.4e-3 | 0.066 |

| 内容 | 结果 |
| --- | --- |
| 其他形状由别的代码对象处理时的结果 | (2, 2) 头非整除长度、变长和 (2, 1) 头各有一例，dQ、dK、dV 相对误差 2.3e-3 至 3.3e-3，两个架构相同，见 [capture-paths.md](../evidence/capture-paths.md)。这些对象没有证书 |

数据和口径见 [bwd-noncausal.md](../evidence/bwd-noncausal.md#实测)。

## 各 Goal 的范围

| 范围 | Goal | 头数 | 长度 |
| --- | --- | --- | --- |
| `fa2-backward-even` | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce` | (2, 2) | PTX 允许的全部长度 |
| `fa2-backward-varlen` | `sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | (2, 2) | 定长，`Lq`、`Lk` 被 16 整除 |

两行都适用于 gfx950 `811b8721` 和 gfx942 `365b305c`。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-backward-even`、`fa2-backward-varlen` | `AITER/bwd_kernel_fused_noncausal` |
