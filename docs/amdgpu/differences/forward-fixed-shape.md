# Triton 前向 kernel 的形状在编译时固定

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 12 个 Goal，只针对下表列出的实现的证书。

请你审批的是范围：现有前向证书只覆盖下面三组形状。PTX 的每个 Goal 覆盖所有头数和所有长度，所以这个范围只是 PTX 定义域中很小的一部分。范围的 Lean 定义是 [AttnFwdShape.lean](../../../specs/AMDGPU/AITER/AttnFwdShape.lean) 的 `shapes` 和 `HeadsAndLengths.Served`。[AttnFwdShapeProof.lean](../../../specs/AMDGPU/AITER/AttnFwdShapeProof.lean) 的 `launches_served` 证明证书接受的启动恰好是这个范围，再加上该定理中 `Rest` 列出的条件：PTX 也固定的选项、grid、没有用到的步长，以及 [address-space.md](address-space.md) 的地址上限。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## 需要你先知道的两条路线

| | AITER Triton `attn_fwd`（本页） | AITER 汇编 `fmha_fwd_hd128_bf16` |
| --- | --- | --- |
| 头数和长度 | 编译期常量，每组取值是一个单独的代码对象 | 启动参数，定长一个对象，变长一个对象 |
| 能覆盖的长度 | 有限份证书只能覆盖有限组长度 | 头维度 128 的任意长度，另有 32 位偏移等限制 |
| 证明 | 三组形状已证明 | **尚未证明** |
| 缺少的工具 | 无 | 直接载入 LDS 的指令，多出口流水循环对任意次数的不变量 |

- 批准本页，只表示接受这三组形状的证书作为这些 Goal 在 Triton 路线上的结果。再加形状需要新的证书，范围也要重新审批。
- 不批准本页，这些 Goal 保持 `review` 或 `todo`，等待汇编路线。头维度小于 128 的 4 个 Goal 在推荐路线中使用 Composable Kernel，同样尚未证明。

汇编路线是否能证完是推断，没有试证。两条路线的完整比较见 [routes.md](../evidence/routes.md#推荐)。

## PTX 要求

[flash_fwd_kernel](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L64) 的头数、batch、长度和比例都是启动参数。`Lk` 至多 131072，比例在 `2^-126` 与 1 之间（[75](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L75)）。Q、K、V、O 的指针被 16 整除（[215](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L215)），步长非负且被 8 整除（[217](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L217)）。头维度被 8 整除（[258](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L258)）。4 个 `Is_even_K = 0` 的 Goal（`d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f`）允许不超过 128 的头维度，其余 8 个等于 128（[254](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L254)）。`Is_even_MN = 1` 的 4 个 Goal 另要求定长和整块长度（[267](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L267)）。

## AMD 的实际行为

| 固定的量 | 被排除的输入 | 官方代码 |
| --- | --- | --- |
| 头数 `HQ`、`HK` | 其他头数 | [gfx950 844–845](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L844-L845)、[gfx942 977–978](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L977-L978) |
| 头维度 | 小于 128 的头维度，只涉及 `Is_even_K = 0` 的 4 个 Goal | [gfx950 846–847](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L846-L847)、[gfx942 979–980](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L979-L980) |
| 长度 `MAX_SEQLENS_Q`、`MAX_SEQLENS_K` | 其他长度 | [gfx950 848–849](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L848-L849)、[gfx942 981–982](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L981-L982) |
| `IS_VARLEN` | 变长批次，包括给出 `cu_seqlens_q`、`cu_seqlens_k`、`leftpad_k` 或 `seqused_k` 的启动。已采集的变长对象只有反证 | [gfx950 850](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L850)、[gfx942 983](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L983) |
| 比例 `SM_SCALE` | `128^(-1/2)` 的 fp32 值以外的比例 | [gfx950 851](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L851)、[gfx942 984](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L984) |
| 整除标记 | 步长只被 8 整除的输入，LSE 指针不被 16 整除的输入 | Triton 3.8.0 按实参特化，`kernel.ttir` 的 `tt.divisibility = 16` |
| 存储标记 | 有一块存储达到 `2^31` 字节 | Triton 3.8.0 `backends/amd/compiler.py` 217–228，`tt.pointer_range = 32` |

表中最后两行对应的输入由 AITER 编译出的其他代码对象处理，这些对象没有证书。(201, 330) 的对象没有给 LSE 步长加整除标记，所以它们接受任意非负的 LSE 步长。

- **自动调优**：默认设置下 Triton 对每组形状的多个配置计时，选用最快的一个。同一形状也可能启动另一个没有证书的对象。
- **PTX 的选项**：12 个 Goal 都没有 dropout、因果掩码、窗口、ALiBi 和 softcap，这些选项不构成差异。
- **变长参数**：AITER 的 Triton 变长入口拒绝 `leftpad_k` 和 `seqused_k`（[gfx950 389–400](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py#L389-L400)、[gfx942 388–399](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py#L388-L399)）。变长整体不在本页范围内。

## 实测

| 形状 (HQ, HK, Lq, Lk) | gfx950 | gfx942 |
| --- | --- | --- |
| (2, 2, 201, 330) | O 2.2e-3，LSE 4.9e-8 | O 2.2e-3，LSE 4.9e-8 |
| (2, 1, 201, 330) | O 2.2e-3，LSE 5.0e-8 | O 2.2e-3，LSE 5.0e-8 |
| (2, 2, 128, 128) | 运行过，只比较了 Delta | 同左 |
| 变长 | O 1.8e-3，LSE 4.9e-8 | O 1.8e-3，LSE 4.9e-8 |

数字为相对误差，见 [capture-paths.md](../evidence/capture-paths.md) 和 [fa2-delta.md](../evidence/fa2-delta.md)。

## 各 Goal 的范围

| 范围 | Goal | 适用的形状 | gfx950 对象 | gfx942 对象 |
| --- | --- | --- | --- | --- |
| `fa2-forward-even` | `b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44` | (2, 2, 128, 128) | `89051081` | `6a31b9f9` |
| `fa2-forward` | `e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3`、`d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f` | (2, 2, 128, 128) | `89051081` | `6a31b9f9` |
| | 同上 | (2, 2, 201, 330) | `5cb9d681` | `74faf337` |
| | 同上 | (2, 1, 201, 330) | `8bc8dd85` | `09bbc1c2` |

(201, 330) 不是整块长度，不在前 4 个 Goal 的定义域内。证书仓另有因果掩码的对象，它们没有对应的公开 PTX Goal。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-forward-even`、`fa2-forward` | `AITER/attn_fwd` |
