# 跳过提案

供独立复核使用。提案尚未登记，[coverage.tsv](../../coverage.tsv) 中对应格保持 `todo`。

| 提案 | 目标 | 清单行 |
| --- | --- | --- |
| [f3-combine-fp32](f3-combine-fp32.md) | gfx950、gfx942 | F3-3，18 个 Goal、2 个 BugDisproof |
| [f3-varlen-append](f3-varlen-append.md) | gfx950、gfx942 | F3-8，1 个 BugDisproof |
| [dg-fp8-accumulate-gfx942](dg-fp8-accumulate-gfx942.md) | 仅 gfx942 | DG-5、DG-7、DG-8，2 个 Goal、2 个 BugDisproof |

组名与实例的对应见 [dispatch-map.md](../dispatch-map.md#实例归组)。

## 已撤回的提案

| 原提案 | 撤回依据 |
| --- | --- |
| DG-2，gfx942 的 BF16 累加 | AITER `bd6c17ec` 的 `gemm_a16w16_atomic(accumulate=True)` 在 gfx942 上运行，相对误差 7.8e-8，用例 `gemm-bf16-accumulate`。该行须适配，gfx942 需改用此提交 |
| DG-5、DG-7、DG-8 的 gfx950 部分 | `bd6c17ec` 的 `k_grouped_fp8_blockscale_gemm_tn_contiguous(c=d)` 启动 OPUS kernel 并累加到 FP32，相对误差 3.8e-8 和 3.7e-8，用例 `opus-gemm-fp8-accumulate`、`opus-bmm-fp8-accumulate` |
| F2-5 的 n ≥ 4、F3-1、F3-2 | CK 自己的入口支持 9 至 128 个分片，实测见 [combine-splits.md](../combine-splits.md) |

## 检索的版本

| 仓库 | 提交 |
| --- | --- |
| ROCm/aiter | `e7d2453f`（2026-09-25）、`581579ab`（2026-11-07）、`bd6c17ec`（2026-12-30）、main `39a262a9`（2026-12-31）。相关文件在后两者中相同 |
| ROCm/aiter 分支 | `eppaneamd/cktile-splitk-fp32-workspace` `069d6f6e`、`ipanfilo/gfx942_split_kv` `7a24cd87`，读取原生 split-KV、CK 变长接口、`mha_common.h` 和 `mha.py` |
| ROCm/composable_kernel | `af9e1d1f`、`96afae1d`、`6ea412f8`、`43648b36`，分支 `ck_tile/splitkv_combine_v2` `0708d47b`、`ck_tile/fa3_fremont` `aa44be01`、`Ali_FA3_BWD` `acddcee9` |
| Dao-AILab/flash-attention | `928cdea0` |
| ROCm/flash-attention | `002acd59`，分支 `ck_tile/fa3` `8533e3eb`、`ck_tile/fa3_update_ck` `1f5d2928`、`ck_tile/fa3_ali` `a0a27dcc`、`ck_tile/fa3_fremont` `7fc33eb3` |
| ROCm/rocm-libraries | `d7a50730`（hipBLASLt 源码）。镜像内安装的是 hipBLASLt 1.4.1 和 rocBLAS 5.6.0 |
