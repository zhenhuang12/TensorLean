# backward 的 LSE 输入范围

`flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` 的规格只给出 `softmax_lse` 的区间，它的误差定理另外假设每个概率不超过 `1025/1024`。AITER 的 `bwd_kernel_fused_noncausal` 按同样的两层写。

## PTX 的写法

规格的 `Pre` 对 LSE 只有一条区间：`-(16 * σ² + 3/10 * 2048) ≤ softmax_lse ≤ 16 * σ² + 8`，`σ = 6`，即 `[-1190.4, 584]`（[flash_bwd_launch_template.lean](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean:416)）。它没有要求 LSE 与 `Q Kᵀ` 的分数对应。

证书每个 `Goal.lean` 列出五个声明。以证书仓 `FA2/flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel/sm100_007c00fefd` 为例：

| 声明 | 前提 |
| --- | --- |
| `DRF.shared_drf` | 规格的 `pre`，以及 `SafePosSeqlenQ`：`1 ≤ seqlen_q`（`Internal/DRF/Certificate.lean:30`、`:2328`） |
| `DLF.dlf_all_ctas` | 规格的 `pre`（`Internal/DLF/Certificate.lean:27`） |
| `Structural.not_read_events_land_issue3162` | 无。它证明 `ReadEventsLand` 不成立，是上游 issue 3162 的反证（`Internal/Structural/Structural.lean:8532`） |
| `Concrete.sgrid_frame_and_footprint` | 规格的 `pre`、存储布局，以及宿主给出的整数条件（`Internal/Concrete/Concrete.lean:2261`） |
| `Numerics.write_fits` | `WriteErrorsFit`：输入区间与 `DefsRun`（`Internal/Numerics/WriteFits.lean:100110`） |

只有 `write_fits` 限制概率：

1. `DefsRun` 含 `CutsHold`，后者含 `AssumedFloatRangesHold`（[Numerics/Core.lean](../../../lean/Reconstruct/Numerics/Core.lean:1034)，`:1073`，`:1228`）。
2. 实例的 `Summary.assumedFloatRanges` 给 `exp(S - LSE)` 的精确值假设 `[0, 1025/1024]`（同一实例的 `Internal/Numerics/Summary.lean:72892`，`sm90_1eb1a555e6` 的 `:75306`）。
3. 证明用 `checkAssumedEx2` 直接取这个区间。

该假设的来源写在 [Spec/Assert.lean](../../../lean/Spec/Assert.lean:362) 的 `exactRange` 注释中：它“assumed by the error analysis”，“its proof apart”，理由是 LSE 与分数的关系在区间中丢失。检索证书仓，没有 `Asserts` 目录，也没有 `exactRange` 的实例，所以公开仓库中找不到该假设的证明。

FA2 的 8 个实例和 `FA3/FlashAttnBwdSm90` 的 8 个实例都有 `assumedFloatRanges`。FA3 规格的 `softmax_lse_log2` 同样只有区间（[flash_bwd_kernel_sm90.lean](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_kernel_sm90.lean:68)）。

## 只有区间时误差界不成立

取 `q = k = dO = 6`、`v = 0`、`LSE = 0`、`Delta = 0`、`scale = 1`，长度与头宽均为 128。各输入都在 `Pre` 内，每个分数是 4608，概率是 `exp 4608`。`dV` 的精确值是 `128 * 6 * exp 4608 > 2 ^ 128`，超出 fp32 的有限范围，bf16 的 `dV` 无法满足 `7/100` 的相对误差界。

定理 `AMDGPU.AITER.BwdNoncausal.lse_range_alone` 对同一输入证明：它同时满足 AITER 规格和 PTX 规格的 `Pre`，两个规格的 `dV` 每个元素都大于 `2 ^ 128`，并且 `P ≤ 1025/1024` 不成立。

在这个输入上，PTX 的 `write_fits` 因 `AssumedFloatRangesHold` 不成立而空真。数据竞争、终止和 frame 的声明没有这一前提，仍然适用。真实的 `softmax_lse` 是分数的 log-sum-exp，概率不超过 1，加上舍入误差后落在 `1025/1024` 内。

## AMD 侧

[BwdNoncausal.lean](../../../specs/AMDGPU/AITER/BwdNoncausal.lean) 原先用 `LseStored` 代替区间，这一前提比 PTX 强，已删除。现在：

| 定义 | 内容 | 对应定理 |
| --- | --- | --- |
| `spec`、`memSpec` | `Pre` 与 PTX 相同 | `pre_expected`，`domain_expected`（与 PTX `Pre` 等价，前提为 `0 < B`、无 softcap、无 ALiBi，累加器为零） |
| `toleranceSpec`、`toleranceMemSpec` | 再加 `P ≤ 1025/1024`。数学函数、状态更新和布局与 `spec` 相同 | `tolerance_domain_expected` |
| `Certified` | 在 `memSpec` 的全部启动上证明遵守等待状态、无故障、无竞争、终止和 frame。在 `toleranceMemSpec` 上再证明结果 | 证书待写 |

`P ≤ 1025/1024` 写成对所有 `(b, h, i, j)` 的条件，遮盖位置的概率为 0。PTX 的假设加在线程执行到的每个 `exp` 上，下界 0 对 `exp` 恒成立。

## forward 中看不到键的行

`flash_fwd_kernel_spec` 对看不到任何键的行要求 `softmax_lse = +∞`。causal 且查询比键长时，这样的行必然存在。采集归档有两个这样的 `attn_fwd` 对象，gfx950 `30535f6b…` 和 gfx942 `69a85111…`，都是 330 个查询、201 个键。查询 `i` 能看到的键是 `j ≤ i - 129`，所以查询 0 到 128 看不到键。

AITER 把查询按 128 行分块。第 0 块没有可见键，kernel 提前退出，给 128 行写 `0.0`。查询 128 在第 1 块。

| 声明 | 内容 |
| --- | --- |
| `Goal.stores_zero` | 对构建服务的每次合法启动、两种固件和任意交错，运行必定结束。结束时每个 batch 和 head 的前 128 行 LSE 都是 `0.0`，规格要求 `+∞`，因此结果不满足规格 |
| `Goal.not_verified` | 该对象不满足 `Causal.memSpec` 的 `Verified` |
| `Goal.data_race_free`、`fault_free`、`terminates`、`frame`、`spaced` | 对同样的启动成立，没有设备事实前提 |

这两个对象的每次合法启动都含看不到键的行，所以没有一次启动满足规格。`Goal.verified_outside` 在全部合法启动上证明其余内容：等待状态、无故障、无竞争、终止、访存、frame、全部行的 `O`，以及能看到键的行的 LSE。看不到键的行（查询 0 到 128）的 LSE 值不陈述。命题为 `VerifiedOutside`，在 [AttnFwdRows.lean](../../../specs/AMDGPU/AITER/AttnFwdRows.lean)，不陈述的字节由 `Causal.UnservedByte` 给出。没有这样的字节时，它与 `Verified` 等价（`OutsideExpected`）。看不到键的行的 `O` 规格值是 0，第 0 块直接写 0，第 1 块的首行由误差界得到。`verified_outside` 的设备前提与同架构其他证书相同。

不陈述这些行的 LSE 是与 PTX 命题的差别，由用户决定如何处理，见 [forward-lse.md](../differences/forward-lse.md)。规格在 [AttnFwdCausal.lean](../../../specs/AMDGPU/AITER/AttnFwdCausal.lean)，与 PTX 规格的数学函数、输入范围的关系见 `Causal.domain_expected`。

gfx942 `77bda050…` 服务 201 个查询、330 个键的 causal 启动。查询 `i` 看到 `j ≤ i + 129` 的键，每行都有可见键，`Goal.verified` 对全部合法启动证明同一个 `Causal.memSpec` 的 `Verified`，前提是 `Approximate` 和 `AlignedDot`。PTX 定理没有这两条设备前提，输入长度也不固定为 201 和 330，两者都是与 PTX 命题的差别，待用户决定。
