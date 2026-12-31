# f3-combine-fp32

提案：gfx950 和 gfx942 跳过 `FlashAttnFwdCombine` 中输出类型为 FP32 的 18 个 Goal 和 2 个 BugDisproof，即 [F3-3](../dispatch-map.md#实例归组)。原 kernel 读取 FP32 的归一化局部结果与自然对数 LSE，合并后写 FP32 的 O。

## 检索

版本见 [检索的版本](README.md#检索的版本)。检索词：`combine`、`splitkv`、`split_kv`、`splitK_reduce`、`fwd_combine`、`o_fp32`、`fp32`、`num_splits`。

| 实现 | 结果 |
| --- | --- |
| CK `fmha_fwd_splitkv_combine` | 生成脚本 `example/ck_tile/01_fmha/codegen/ops/fmha_fwd_splitkv.py`（`6ea412f8`）818-832 的 `get_combine_pipelines` 只接受 `fp16`、`bf16`、`bf8`，其余进入 `assert False`。其余 CK 提交和分支的列表最多再加上 `fp8`，都没有 FP32 |
| AITER 原生 split-KV | 输出 BF16。见下方第一项 |
| AITER FlyDSL `fmha_gfx950/op_combine.py` | 读取 BF16 局部结果、行最大值和归一化因子，输出 BF16，仅 gfx950 |
| AITER v3 `fwd_combine` | 未实现 |
| ROCm fork 的 FA3 分支 | 使用 CK 的 FA2 后端，类型为 BF16 和 FP16 |

## 拒绝位置与实测

| 公开入口 | 位置 | 两种架构的输出 |
| --- | --- | --- |
| `interface_v3.fwd_combine(…, dtype=torch.float32)` | `aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v3.py` 615-616，`e7d2453f` 与 `581579ab` 相同。`bd6c17ec` 在 `attention/dao_ai/interface_v3.py` 612-613 | `NotImplementedError: fwd_combine is not yet implemented in the AMD Triton backend` |
| CK `tile_example_fmha_fwd -prec=fp32 -num_splits=4 -d=128` | `example/ck_tile/01_fmha/fmha_fwd_runner.hpp`（`6ea412f8`）1844 | `[fp32\|batch\|bhsd] … num_splits:4, not supported yet` |

## 复核时须判断的两项

1. AITER 原生 D64 combine 带有可选的 FP32 输出 `o_fp32`（`csrc/kernels/mha_native/fused/op_combine.hpp` 114-134、203，参数定义 `runner/params.hpp` 96）。唯一的调用方 `csrc/kernels/mha_native/mha_fwd_native_splitkv.cu` 105 固定传 `nullptr`，注释写明默认关闭。提案据此认为它没有公开入口。分支 `ipanfilo/gfx942_split_kv` 123 行同样传 `nullptr`。
2. Triton v3 decode 在 FP8 输入时由 `_splitK_reduce` 写 FP32 的 O，用例 `fa3-paged-decode-fp8` 已采集。它读取未归一化的累加值和 (max, sum)，与原规格的 `oaccum`、`softmax_lseaccum` 含义不同。

## 重查条件

CK 的 `get_combine_pipelines` 加入 `fp32`，或 AITER 的公开入口传入非空的 `o_fp32`，或 v3 `fwd_combine` 有实现。
