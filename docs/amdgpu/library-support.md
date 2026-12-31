# AMD 官方库与 TensorLean.proof 目标对照

2026-12-30 UTC 核对了用户 fork 的 36 个 kernel 家族和 202 个证书入口。下表记录源码对应关系。另在 gfx950 和 gfx942 上分别采集了 [官方 AITER FA2 的一次实际分派](evidence/fa2-delta.md)，记录各镜像使用的独立提交。202 个原入口的 AMD 生产证书仍须逐条核验或按依据跳过。原 PTX 目标名仅供查找规格和回归，AMD 证书必须使用实际提供方、入口和 kernel 符号。

| 基线 | 用途 |
| --- | --- |
| [TensorLean.proof 948dc9e](https://github.com/zhenhuang12/TensorLean.proof/tree/948dc9e985b96bd908e6a716c627393b2a728504) | 逐个核对原规格、Lowered、证明和反证 |
| [ROCm/aiter bd6c17e](https://github.com/ROCm/aiter/tree/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df) | AMD 官方实现、架构分派、生产入口和测试。下文未注明的 AITER 链接取自此提交 |
| [gfx950 镜像 581579a](https://github.com/ROCm/aiter/tree/581579ab51ca26ddd4a08a6aa6aa983a78aaf276) · [gfx942 镜像 e7d2453](https://github.com/ROCm/aiter/tree/e7d2453f25e5aaeea72a3a40b284ba453e026624) | 两个镜像的固定提交，采集和证书默认使用。各实例的分派见 [分派对照](evidence/dispatch-map.md) |
| [ROCm/flash-attention 002acd5](https://github.com/ROCm/flash-attention/tree/002acd59d1157adabcbee674b6fb7a08fe0cb449) · [Dao-AILab 928cdea](https://github.com/Dao-AILab/flash-attention/tree/928cdea0aaa96ea99a366109cc64d4207a69b84d) | ROCm fork、上游 AMD 后端和版本边界 |
| [deepseek-ai/DeepGEMM 09e7d8e](https://github.com/deepseek-ai/DeepGEMM/blob/09e7d8e7edfb12b84042526bff814844b2c1dbbf/README.md#requirements) | 原库要求 NVIDIA SM90/SM100，AMD 的对应项需核对 AITER 的具体实现 |

## 如何决定适配或跳过

1. **先找官方实现**。接受 AMD/ROCm 正式维护的生产实现，或上游正式接入并由 AMD 支持的 ROCm 后端。记录来源 URL、不可变 SHA、文件、入口、支持范围、构建选项。上游 FA 的 `third_party/aiter` 在所查版本固定为 `f0966b0a`，与本对照表的独立 AITER 快照不同。使用哪一个就验证哪一个，保留实际依赖锁和导入路径。[上游安装选项](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/README.md#amd-rocm-support)
2. **逐条核对**。从原定理取出数据类型、特化尺寸、布局、掩码、状态、工作区、副作用、误差和待证性质，核对各 gfx 的官方分派。存在对应阶段或官方融合实现时必须适配，证明映射成立。若一个阶段被融合，仍须跟踪该阶段的性质。仅有类似运算、接口占位符、仓库同名文件或 GPU 型号支持表不足以匹配实例。
3. **保留真实来源**。从官方 API 运行到最终 kernel，记录调用参数、选中 backend、JIT/预编译路径、全部相关代码对象的哈希和入口。禁止 agent 自写、拼接、改写或移植 kernel 补缺。禁止把 PyTorch 参考实现、其他代 FA、通用 GEMM、隐藏 fallback 或合成反例改名计入。可写工具、Lean 绑定、证明和独立测试。
4. **按证据更新 [coverage.tsv](coverage.tsv)**。有官方对应的实例必须完成。仅查到候选时继续核对，缺机器、权限、源码、工具链或暂时无法证明时标记阻塞。确认无官方对应后用 `skip@理由`，逐项保留原始路径。当前共同理由见下节。新增跳过须给出版本、gfx、明确的查询或拒绝路径、合同差异和重查条件，并调整检查器允许范围。上游支持变化时恢复待办。

## 已找到的官方路径

括号中的数字为原 Goal / BugDisproof 文件数。每架构目前有 132 个 Goal、26 个 BugDisproof 待逐实例核验与适配，另有 37 个 Goal、7 个 BugDisproof 按下方依据跳过。待办数量包含候选路径。各入口允许同时包含不同性质的证明和反证。

### FA2

上游明确列出 ROCm CK 和 Triton 两个 FA2 后端。不能从某一个后端缺少某特性推出整个实例都应跳过。尤其注意 Triton v2 的 FP8、softcap、paged KV 和显式多 split 限制。[上游支持表](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/README.md#amd-rocm-support) · [AITER v2，gfx950](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py) · [AITER v2，gfx942](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py)

| PTX 目标 | 必查的官方路径 |
| --- | --- |
| `flash_fwd_kernel` (12/4) | v2 fwd、varlen_fwd 及 CK。核对局部窗口、因果、长度和 LSE。[prefill，gfx950](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L793) · [prefill，gfx942](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L926) |
| `flash_fwd_splitkv_kernel` (8/2)、`flash_fwd_splitkv_combine_kernel` (14/1) | CK appendkv/splitkv、Triton decode 的 `_fwd_kernel_splitK` 与 `_splitK_reduce`。核对 KV 原地更新、分片和合并结果。[CK](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_fwd_kvcache.cpp) · [decode，gfx950](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_decode.py#L1435) · [decode，gfx942](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_decode.py#L1434) |
| `flash_bwd_dot_do_o_kernel` (8/1)、`flash_bwd_convert_dq_kernel` (4/0) | CK 的 dot_do_o 和 convert_dq 生成路径。核对预处理、梯度累加和写回精度。[CK 生成器](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/csrc/py_itfs_cu/fmha_bwd_pre_post_kernel_generate.py#L89) |
| `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` (8/1) | v2 bwd、varlen_bwd 的实际融合反向路径，分别核对 dQ/dK/dV 和竞争条件。[bwd，gfx950](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L3344) · [bwd，gfx942](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L3335) |

#### gfx950 首个生产目标的验收边界

FA2 的 `flash_bwd_dot_do_o_kernel` 规格同时规定逐行 `sum(dO * O)` 和状态 `dq_accum`。当 `Clear_dQaccum` 为真时必须清零，否则必须保留初始值。AITER Triton 的 `_bwd_preprocess` 接收 O、DO 和 Delta，参数中没有 dQ 累加区。先核对变长偏移、行尾掩码、累加精度和 Delta，再分别验证保留和清零两个分支。清零分支必须在官方分派中找到对应行为并证明组合效果。若仅覆盖 Delta，保持该行待完成。禁止另写清零 kernel 填补缺口。[原规格](../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean) · [预处理定义，gfx950](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2775) · [预处理定义，gfx942](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2770) · [实际调用，gfx950](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4769) · [实际调用，gfx942](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4747)

### FA3

上游 Hopper 目录的接口在 ROCm 上能路由至 AITER v3。原 SM90 kernel 与实际 AMD 分派要分别记录。[上游入口](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/hopper/flash_attn_interface.py#L11) · [AITER 兼容层](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/__init__.py)

| PTX 目标 | 官方路径与限制 |
| --- | --- |
| `FlashAttnFwdSm90` (1/2)、`FlashAttnBwdSm90` (8/0) | v3 fwd、bwd。核实 QV、softcap、pack_gqa、split、FP8、变长及追加 KV 限制。[v3 参数检查，gfx950](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v3.py#L110) · [v3 参数检查，gfx942](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v3.py#L110) |
| `FlashAttnBwdPreprocess` (2/1)、`FlashAttnBwdPostprocessConvertdQ` (3/0) | 核实 `_bwd_preprocess`、融合写回或官方独立转换的实际调用和输出。检查 delta、dQ 和状态更新。[v3 bwd，gfx950](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v3.py#L412) · [v3 bwd，gfx942](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v3.py#L412) |
| `FlashAttnFwdCombine` (54/2) | v3 `fwd_combine` 直接抛出 `NotImplementedError`。另有 CK combine、gfx950 FlyDSL、gfx942 D64 BF16 的原生 combine 候选。逐实例核对实际可达的独立阶段、变长、单 split 保留原值、全掩码行与 LSE。只有满足原命题的官方路径才适配，否则 skip。当前为待核对。[v3，gfx950](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v3.py#L595) · [v3，gfx942](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v3.py#L595) · [gfx950](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/aiter/ops/flydsl/kernels/fmha_gfx950/op_combine.py) · [gfx942](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/op_tests/test_mha_native_splitkv.py#L11) |

#### FA3 combine 的具体匹配条件

54 个 Goal 分为定长和变长各 27 个，另有两个 BugDisproof。原规格接受每个 batch 各自的 split 数。大于 1 时写 O 和 LSE，全掩码行输出零。其余情况保留原 O 和 LSE。实际核验要对照每条定理的特化前提。[原规格](../../specs/CUDA/flash_attention_3/src/hopper/flash_fwd_combine_kernel.lean) · [定长](https://github.com/zhenhuang12/TensorLean.proof/blob/948dc9e985b96bd908e6a716c627393b2a728504/FA3/FlashAttnFwdCombine/NonVarlen.lean) · [变长](https://github.com/zhenhuang12/TensorLean.proof/blob/948dc9e985b96bd908e6a716c627393b2a728504/FA3/FlashAttnFwdCombine/VarlenBase.lean)

- gfx950 的 FlyDSL FP8 路径在启用 split-K 时启动独立 combine，读取 BF16 局部结果、行最大值和归一化因子，支持可选 LSE。拒绝 paged split-K 和 FP16 split-K 输出。要证明内部三组值与原 O/LSE 的表示关系及误差，并核对每个 batch 的分片条件。[分派约束](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/aiter/ops/flydsl/kernels/fmha_gfx950/flash_attn_fp8_gfx950.py#L87) · [实际启动](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/aiter/ops/flydsl/kernels/fmha_gfx950/flash_attn_fp8_gfx950.py#L936)
- gfx942 的原生 D64 BF16 路径读取归一化 FP32 分片结果与自然对数 LSE，整次启动共用一个 split 数。密集输入、维度、输出格式和 LSE 开关均须匹配。不能据此覆盖变长调度。[合并公式](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/csrc/kernels/mha_native/fused/op_combine.hpp#L10) · [启动参数](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/csrc/kernels/mha_native/mha_fwd_native_splitkv.cu#L95)
- 两个目标的 CK combine 读取 FP32 归一化局部结果与自然对数 LSE，写 BF16 或 FP16，单次启动至多 128 个分片。实测见 [分片数检查](evidence/combine-splits.md)。
- Triton v3 decode 拒绝变长。内部 `_splitK_reduce` 使用最大值和求和元数据，直接写 O、LSE。它不能单独证明原规格的单 split 状态保护。对 gfx1250 也须查实际分派，禁止套用前两种架构的结论。[v3 decode，gfx950](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v3.py#L213) · [v3 decode，gfx942](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v3.py#L213) · [reduce 写回，gfx950](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_decode.py#L790) · [reduce 写回，gfx942](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_decode.py#L790)

### DeepGEMM

| PTX 目标 | 官方路径与限制 |
| --- | --- |
| `sm90_bf16_gemm_impl` (3/1)、`sm100_bf16_gemm_impl` (3/1) | AITER OPUS 有 gfx950 DeepGEMM 风格 grouped BF16，文件只见于 `bd6c17ec`。两个镜像提交的连续分组路径是 Triton `gmm`。普通累加为 `gemm_a16w16_atomic(accumulate=True)`，gfx942 须用 `bd6c17ec`。检查 normal、M/K grouped、masked、转置及累加，核对 `last_dispatch`。CK deepgemm 测试只在 gfx942 启用。[OPUS](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/aiter/ops/opus/gemm_op_a16w16_grouped.py#L3) · [CK 测试](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/op_tests/test_deepgemm.py#L46) |
| `sm90_fp8_gemm_1d1d_impl` (0/1)、`sm90_fp8_gemm_1d2d_impl` (0/3)、`sm100_fp8_fp4_gemm_1d1d_impl` (3/1) | gfx950 OPUS M-grouped 和 K-grouped 的缩放方式不同，文件只见于 `bd6c17ec`，K-grouped 可累加到 FP32。另查 Triton/Gluon blockscale。按实际 dtype、scale 粒度、分组、epilogue 细分，禁止由 FP8 推断 FP4。[OPUS 分派](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/aiter/ops/opus/gemm_op_a8w8_blockscale_grouped.py#L24) · [blockscale](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/aiter/ops/triton/gemm/basic/gemm_a8w8_blockscale.py#L41) |
| `sm90_fp8_mqa_logits`、`sm100_mqa_logits`、`sm90_fp8_paged_mqa_logits`、`sm100_paged_mqa_logits` (各 0/1) | AITER 有 FP8 MQA 和 paged MQA 实现。paged 路径列出 gfx942、gfx950、gfx1250。逐项核对 FN/FNUZ、权重、页表、有效区间和原缺陷。[MQA](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/aiter/ops/triton/attention/fp8_mqa_logits.py) · [paged](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/aiter/ops/triton/attention/pa_mqa_logits.py#L46) |
| `sm90_tf32_hc_prenorm_gemm_impl` (0/1)、`sm100_tf32_hc_prenorm_gemm_impl` (1/0) | mHC 内部有 split-K partial GEMM 和 sqrsum。待核对中间输入能否覆盖原规格及每个 split 的两种输出，禁止仅凭名称认定等价。[融合阶段](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/aiter/ops/triton/_triton_kernels/fusions/mhc.py#L1238) |

## 当前跳过依据

以下判定限上述快照，适用于 gfx950 和 gfx942。清单精确列出受影响的规格、Lowered 和入口。新官方实现、原规格或目标特性有变更时重查。原 PTX 仍全部构建。gfx1250 的 537 项全部待定，恢复时独立核实各项分派和跳过依据。

### fa4

`skip@fa4`。上游 FA4 为 Hopper/Blackwell CuTeDSL。ROCm fork 的支持说明指向 FA2，AITER 兼容层仅列出 v2/v3。未发现 AMD 官方 FA4 对应版本。跳过 BlockSparsityKernel、CuSeqlensToBlocksKernel、FlashAttentionBackwardPostprocess、FlashAttentionBackwardPreprocess、FlashAttentionBackwardSm90、FlashAttentionForwardCombine、FlashAttentionForwardSm90、FlashPrepareScheduler 共 17 个 Goal 及配套规格和 Lowered，含仅有 lowering 的 CuBlocksToBatchKernel 和 DSinkReduceKernel。禁止用 FA2/FA3 改名填充。[FA4](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/flash_attn/cute/README.md) · [ROCm 支持说明](https://github.com/ROCm/flash-attention/blob/002acd59d1157adabcbee674b6fb7a08fe0cb449/README.md#amd-rocm-support)

### fa3-scheduler

`skip@fa3-scheduler`。对应 `prepare_varlen_num_blocks_kernel` (12/1)。v3 拒绝传入 scheduler metadata，`get_scheduler_metadata` 直接抛出未实现。未找到等价写回动态分片数、块数、排序索引、L2 head 数和 semaphore 的官方实现。[原规格](../../specs/CUDA/flash_attention_3/src/hopper/flash_prepare_scheduler.lean) · [v3 实现，gfx950](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v3.py#L620) · [v3 实现，gfx942](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v3.py#L620)

### f3-combine-fp32

`skip@f3-combine-fp32`。gfx950 和 gfx942 跳过 `FlashAttnFwdCombine` 中输出为 FP32 的 18 个 Goal 和 2 个 BugDisproof。CK 与 AITER 的合并 kernel 只写 BF16 或 FP16，AITER 原生分支的 FP32 输出没有调用方。检索范围、拒绝位置和重开条件见 [f3-combine-fp32](evidence/skips/f3-combine-fp32.md)。

### f3-varlen-append

`skip@f3-varlen-append`。gfx950 和 gfx942 跳过 `FlashAttnFwdSm90/b1c44e7c77` 的 BugDisproof。AITER 拒绝变长解码，CK 的 KV 追加只支持定长。依据见 [f3-varlen-append](evidence/skips/f3-varlen-append.md)。

### dg-fp8-accumulate-gfx942

`skip@dg-fp8-accumulate-gfx942`。仅 gfx942 跳过 2 个 Goal 和 2 个 BugDisproof。累加到 FP32 的官方 FP8 分块缩放 GEMM 只支持 gfx950。依据见 [dg-fp8-accumulate-gfx942](evidence/skips/dg-fp8-accumulate-gfx942.md)。

### 已重开的 dg-einsum

原先跳过 `sm90_bmn_bnk_mn_gemm_impl` 和 `sm100_bmn_bnk_mn_gemm_impl`，两架构现均改回 `todo`。官方 `gemm_a16w16_atomic(accumulate=True)` 对 BF16 输入计算 `Y += X Wᵀ` 并累加到 FP32，两架构均已采集 (`gemm-bf16-accumulate`)。依次启动 S 次即得到原规格的跨批求和。证明须覆盖这一组合。[原规格](../../specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_bmk_bnk_mn.lean)

### dg-layout

`skip@dg-layout`。对应 `transpose_fp32`、`pack_fp32_into_ue8m0` 和 `transpose_and_pack_fp32_into_ue8m0` (各 2/2)。所查官方转置为连续二维输出，原规格要求分组、补齐后的 stride 或指定的 FP32 到 UE8M0 打包。OPUS（只见于 `bd6c17ec`）消费 E8M0 scale，未找到对应的三种布局转换入口。[原规格](../../specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/smxx_layout.lean) · [AITER 转置](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/aiter/ops/triton/quant/fast_transpose.py#L22) · [scale 合同](https://github.com/ROCm/aiter/blob/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df/aiter/ops/opus/gemm_op_a8w8_blockscale_grouped.py#L24)
