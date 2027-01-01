# FA3 反向在没有可见 key 的行上读到的 LSE

状态由 `python3 scripts/lint/differences.py` 显示。涉及 8 个 Goal，AMD 侧按本页陈述的证明尚未开始，只针对下表列出的实现。

因果掩码下，`Lq > Lk` 时最前面的 `Lq - Lk` 行没有可见 key，前向写出的 LSE 为 `-∞`。PTX 的预处理 kernel 先把它改为 0，AMD 的主 kernel 直接读到 `-∞`。请你审批的是输入的对应方式：在这些行上，命题用 0 代替输入的 `-∞`。Lean 定义是 [KeylessRows.lean](../../../specs/AMDGPU/Shared/KeylessRows.lean) 的 `rowLogSumExp`。

结果没有差异。PTX 的公式在这些行上得到 dQ 为 0，对 dK、dV 没有贡献，AMD 的命题要求相同的值。

## PTX 要求

`FlashAttnBwdPreprocess` 写出 `nan_to_num(softmax_lse, neginf := 0) / log 2`（[70–74](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_preprocess_kernel.lean#L70)），`FlashAttnBwdSm90` 读取这个值。

## AMD 的实际行为

| 实现 | 处理 |
| --- | --- |
| AITER 汇编，gfx950，因果 | LSE 等于 `0xff800000` 时换成 0，再乘 `log2 e`。`a16` 对象 `df0c12ca` 的反汇编中首处为 `v_cmp_eq_u32`、`v_mov_b32 0`、`v_cndmask_b32` 三条 |
| AITER 汇编，gfx942，因果定长，`3acb4486` | 从不读取这些行。每个 key 块从第 `max(块起点 - (Lk - Lq), 0)` 行开始，Q、dO 和 LSE 的地址都从该行算起（地址 4388–439C、4584–45AC），所以 `Lq > Lk` 时前 `Lq - Lk` 行没有被访问。`Lk`、`Lq` 所在的寄存器由用法推断 |
| AITER 汇编，gfx942，因果变长 | 反汇编没有核对，只有下文的实测 |
| CK | `get_validated_lse` 把 `-∞` 换成 0，只在有掩码或逐元素偏置时启用，[575–593](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/pipeline/block_fmha_bwd_dq_dk_dv_pipeline_kr_ktr_vr.hpp#L575-L593) |

没有掩码时，只有 `Lk = 0` 的序列才有这样的行，此时没有 key 块要处理。

## 实测

设备为 MI300X（gfx942），AITER `e7d2453f`，4 个头，`d = 128`，bf16，参考为 float64。「空行」是没有可见 key 的行，输入的 LSE 都确认为 `-∞`。

| 用例 | 空行 / 总行数 | dQ | dK | dV |
| --- | --- | --- | --- | --- |
| 汇编，定长 200 × 130 | 70 / 200 | 2.8e-03 | 2.8e-03 | 2.3e-03 |
| 汇编，定长 512 × 128 | 384 / 512 | 2.5e-03 | 2.5e-03 | 2.2e-03 |
| 汇编，定长 512 × 128 | 384 / 512 | 2.5e-03 | 2.5e-03 | 2.3e-03 |
| 汇编，定长 200 × 130，2 个 KV 头 | 70 / 200 | 2.5e-03 | 3.1e-03 | 3.0e-03 |
| 汇编，定长 200 × 130，2 个 KV 头 | 70 / 200 | 2.6e-03 | 3.1e-03 | 3.0e-03 |
| 汇编，变长 200 × 50 | 150 / 200 | 2.6e-03 | 2.6e-03 | 2.3e-03 |
| 汇编，变长 64 × 16 | 48 / 64 | 2.9e-03 | 2.7e-03 | 2.2e-03 |
| CK 确定性，定长 200 × 130，2 条序列 | 70 / 200 | 6.2e-03 | 6.2e-03 | 5.9e-03、6.1e-03 |
| CK 确定性，变长 200 × 50 | 150 / 200 | 6.3e-03 | 6.3e-03 | 5.9e-03 |
| CK 确定性，变长 64 × 16 | 48 / 64 | 6.4e-03 | 6.3e-03 | 6.2e-03 |

- 空行上的 dQ 全部恰好为 0，dQ、dK、dV 没有 NaN。
- 变长用例还有一条 257 × 1 的序列，256 行没有 key。唯一的 key 概率为 1，dQ、dK 的精确值为 0，两种实现都没有 NaN。
- gfx950 上没有空行的实测。已有的因果用例都是 `Lq = Lk`。

脚本和结果在 [edge-launches-gfx942.zip](../evidence/edge-launches-gfx942.zip)。

## 各 Goal 的范围

| 范围 | 架构 | Goal |
| --- | --- | --- |
| `fa3-asm-gfx950`、`fa3-asm-gfx942` | 各自 | 同下 8 个。4 个确定性 Goal 推荐用 CK，汇编一行只是备用 |
| `fa3-ck` | 两者 | `a432c8a67d`、`b2656a37e7`、`sm90_54aefe98c6`、`sm90_56970d1c5e`、`e671f468a0`、`sm90_0b2555204f`、`sm90_0fb4469546`、`sm90_4a765dea3e` |

定义都是 `rowLogSumExp`。FA2 的主 kernel 直接读自然对数 LSE，8 个 Goal 都没有因果掩码，不受影响。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa3-asm-gfx950` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a16_psskddv` |
| `fa3-asm-gfx942` | `AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_rtna_psskddv` |
| `fa3-ck` | `CK/FmhaBwdDQDKDVKernel` |
