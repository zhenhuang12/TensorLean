# dg-fp8-accumulate-gfx942

提案：仅 gfx942 跳过以下四行。gfx950 有官方实现，须适配。

| 组 | 清单行（`proofs/DeepGEMM/` 下） |
| --- | --- |
| DG-5 | `sm100_fp8_fp4_gemm_1d1d_impl/sm100_91663a94fc/Goal.lean`、`sm90_fp8_gemm_1d1d_impl/sm90_58105840a4/BugDisproof.lean` |
| DG-7 | `sm100_fp8_fp4_gemm_1d1d_impl/sm100_d72bd7383c/Goal.lean` |
| DG-8 | `sm90_fp8_gemm_1d2d_impl/badc1a3c53/BugDisproof.lean` |

原 kernel 计算 FP8 矩阵乘法，按每 128 个元素的块缩放，并累加到已有的 FP32 输出。

## 检索

版本见 [检索的版本](README.md#检索的版本)。检索词：`accumulate`、`beta`、`existing_out`、`blockscale`、`mxfp8`、`e8m0`、`VEC128`、`BLK128x128`、`OUTER_VEC`、`f8_r`、`gemm_ex3`。

| 实现 | gfx942 的结果 |
| --- | --- |
| AITER OPUS `k_grouped_fp8_blockscale_gemm_tn_contiguous(c=d)`，`bd6c17ec` | kernel 只支持 gfx950 |
| AITER Triton `gemm_a8w8_blockscale` | 输出 BF16 或 FP16，覆盖写，用例 `gemm-fp8-blockscale` |
| CK `deepgemm` | FP8 输入、BF16 输出，覆盖写，用例 `ck-deepgemm-fp8` |
| CK `ck_tile/ops/gemm`、`16_batched_gemm`、`17_grouped_gemm` | 没有累加到已有输出的 FP8 kernel |
| hipBLASLt | 没有可用的 128 元素块缩放，见下节 |
| rocBLAS 5.6.0 | 头文件没有 FP8 GEMM |

## 拒绝位置与实测

`k_grouped_fp8_blockscale_gemm_tn_contiguous(…, backend="opus")` 的输出：

```text
RuntimeError: k_grouped_fp8_blockscale_gemm_tn_contiguous: backend='opus', but the OPUS kernels do not take this request (device)
```

位置为 `aiter/ops/opus/gemm_op_a8w8_blockscale_grouped.py`（`bd6c17ec`）160-163、169-172。宿主代码 `csrc/opus_gemm/opus_gemm_grouped.cu` 87 为 `": gfx950 only"`。该文件在 `e7d2453f` 中不存在。

hipBLASLt 1.4.1 在 gfx942 上的结果，D 为 FP32，`beta=1`：

| 缩放方式 | 结果 |
| --- | --- |
| 无缩放 | 可运行，相对误差 1.0e-7 |
| `OUTER_VEC_32F`，每个 128 元素块调用一次 | `hipblasLtMatmulAlgoGetHeuristic` 返回状态 0、算法数 0 |
| 模式 4 `VEC128_32F`、模式 5 `BLK128x128_32F` | `hipblasLtMatmulDescSetAttribute` 返回 3，头文件注明 `Not supported yet`（rocm-libraries `d7a50730`，`hipblaslt.h` 360-361） |
| `VEC128_UE8M0_EXT` | 仅见于 `d7a50730`，头文件限定 gfx1250 和 BF16 输出（380） |

## 复核时须判断的一项

不指定 `backend` 时，同一 AITER 函数在 gfx942 上返回正确结果，相对误差 2.5e-8。`last_dispatch` 为 `("per_group", "device")`，即先用 PyTorch 反量化，再以 float64 逐组做矩阵乘法并加上 `c`。提案把它视为 PyTorch 备用路径，依据是 [AGENTS.md](../../../../AGENTS.md) 对静默 fallback 的规定。

## 重查条件

OPUS 的 K 分组 kernel 支持 gfx942，或 hipBLASLt 支持带 FP32 输出的 128 元素块缩放，或 AITER 的其他 FP8 kernel 增加累加参数。
