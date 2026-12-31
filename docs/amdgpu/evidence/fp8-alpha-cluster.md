# `sm100_fp8_fp4_gemm_1d1d` 的 alpha 与 cluster

PTX 规格的布局没有绑定 `alpha`，也没有 cluster 条件。这是上游规格自身的写法，我们的命题没有漏掉已有条目。`specs/CUDA` 与发布提交 `b188b44` 一致。

## 原文

| 位置 | fp8/fp4 | bf16 |
| --- | --- | --- |
| 注释 | [sm100_fp8_fp4_gemm_1d1d.lean](../../../specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_fp8_fp4_gemm_1d1d.lean:133)：“the epilogue's `alpha` (`epilogue_operator`) is not written yet” | [sm100_bf16_gemm.lean](../../../specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_bf16_gemm.lean:52)：同样的句子，但布局已写 |
| epilogue 类型 | 八个布局都有 `epilogue.className`（首个在 `:216`） | 有（`:116`） |
| `alpha` | 八个布局都没有 | `input.epilogue.alpha` 对 `epilogue_operator.alpha`（`:118`） |
| cluster | 八个布局都没有 | `cluster := (kNumMulticast, 1, 1)`（`:122`） |

证书仓的 lowered 文件 `Lowered/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_fp8_fp4_gemm_1d1d/sm100/sm100_fp8_fp4_gemm_1d1d.lean` 已给出 `epilogue_operator.alpha`（`:34`）和 `clusterDim.x/y/z`（`:110` 至 `:112`），规格没有引用它们。

## 影响

- 结果项 `d + alpha * gemm` 和误差的 scale 都用到 `alpha`。epilogue 为 `scaleByAlpha` 时，同一份内存与任意 `alpha` 都相容，`post` 对每个 `alpha` 都要成立。乘积不为零时没有结果能同时满足，这类实例的规格无法实现。
- lowered 文件登记的 5 个实例都用 `Identity`，证书仓 `DeepGEMM/sm100_fp8_fp4_gemm_1d1d_impl` 的 4 份 `kernel.ptx` 也是 `Identity`。`className` 能唯一确定 `identity`，这时 `alpha = 1`，现有 PTX 证书不受影响。
- 缺少 cluster 条件时，规格允许 `clusterDim` 与 `kNumMulticast` 不一致的启动，前提比 bf16 弱。

## 处理

`KernelGemmSm100` 的命题按规格原文陈述，没有补写这两项。若上游补上，对应的布局命题会因条目数变化而失败，需要一起更新。gfx950 的官方对应实现是 AITER OPUS 的 FP8 GEMM（见 [library-support.md](../library-support.md) 的 DeepGEMM 一节），它的布局尚未写，届时按该 kernel 的实际参数陈述缩放与分组条件。
