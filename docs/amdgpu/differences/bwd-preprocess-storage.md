# `_bwd_preprocess` 在存储超过 2^31 - 1 字节时的结果

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 `flash_bwd_dot_do_o_kernel` 的 4 个 Goal，gfx950 与 gfx942 相同。

本页只涉及一件事：`Out`、`DO` 或 `Delta` 中有存储超过 `2^31 - 1` 字节时，是否接受 AMD 的结果与 PTX 不同。范围的 Lean 定义是 [BwdPreprocessStorage.lean](../../../specs/AMDGPU/AITER/BwdPreprocessStorage.lean) 的 `Call.Within2GB` 和 `Call.Oversized`。

本页只处理这一个原因。这 4 个 Goal 还有其他差异，例如 [步长宽度](bwd-preprocess-strides.md)、[启动条件](bwd-preprocess-launch.md)、[地址上界](address-space.md) 和 [NaN 的比较](result-form.md)，全部获批后才能登记。

首批两份证书另有一组直接以 kernel 参数为前提的命题，它限制的是活动行的末端离指针不超过 `2^31` 字节，不限制整块存储。本页针对登记用的命题。

## PTX 要求

[flash_bwd_dot_do_o_kernel](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L51) 对每一行写 `softmax_d = Σ dO * O`。规格没有存储大小上限，步长是 64 位参数。

## AMD 的实际行为

步长在 32 位内时，AITER 用 32 位整数计算元素索引，到 `2^31` 个元素后回绕，读写会落到错误的地址。代码不检查存储大小，所以这类输入会被接受。

| 内容 | gfx950 | gfx942 |
| --- | --- | --- |
| 输入的元素索引 | [gfx950 2814–2827](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2814-L2827) | [gfx942 2809–2822](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2809-L2822) |
| 读取 `Out`、`DO` | [gfx950 2836–2837](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2836-L2837) | [gfx942 2831–2832](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2831-L2832) |
| `Delta` 的索引和写入 | [gfx950 2841–2847](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2841-L2847) | [gfx942 2836–2842](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2836-L2842) |

「排除」的范围比实际出错的范围大。对 bf16 输入，索引在 4 GiB 处才回绕，`Delta` 在 8 GiB 处。存储超过 `2^31 - 1` 字节而索引不回绕的启动没有发现错误，六条声明的正确性在这部分启动上也没有证明，只有六个代码对象的终止性已证明。按 `2^31 - 1` 字节划分，是因为 Triton 以它为界编译不同的代码对象。

## 实测与反证

| 内容 | 结果 |
| --- | --- |
| 形状 `(2, 65600, 128, 128)`，每个输入 4.3 GB，每行应得 128。MI300X（gfx942）和 MI355X（gfx950） | 索引低于 `2^31` 的 16,777,216 行为 128，其余 16,384 行为 768 |
| Lean 反证，每个架构的定长和变长各一个代码对象 | 存在合法启动，结果不符合规格 |

命令和数据见 [bwd-preprocess-variants.md](../evidence/bwd-preprocess-variants.md)。

## 对各声明的影响

「额外条件」只列 PTX 防止回绕或约束放置的前提。各声明都还有规格自身的前提。

| 声明 | PTX 的额外条件 | 「排除」范围内的 AMD 结果 |
| --- | --- | --- |
| `drf_holds` | 单写者部分要求输出区已分离 | 四个代码对象有反例 |
| `write_fits` | 无 | 四个代码对象有反例 |
| `sgrid_frame_and_footprint` | `B * H * seqlen_q_rounded < 2^31`，只限定长，输出区已分离，另有执行模型的条件（[709–723](../../../proofs/FA2/flash_bwd_dot_do_o_kernel/d091f5de45/Internal/Concrete/Concrete.lean#L709)） | 四个代码对象有反例。其中两个是变长，PTX 的这一条不涉及变长。两个定长反例满足乘积条件 |
| `final_values`，`d091f5de45`、`sm90_0fe11858d3` | `SafeFromIssue3162`：总行数不回绕，Delta 与 `cu_seqlens_q` 分离 | 四个代码对象有反例，启动满足行数条件 |
| `final_values`，两个 `sm100` | 无 | 四个代码对象有反例 |
| `dlf_all_ctas` | 无 | 没有发现反例。六个代码对象的终止性已在整个定义域上证明。其他性质不在这六份证明内 |
| `not_writes_land_issue3162` | 结论是存在写到缓冲区外的启动 | 另外两个代码对象已在 Lean 中证明有同类启动，没有在设备上运行 |

服务大存储的其余代码对象没有反例，也没有在整个「排除」范围上证明过任何一条声明。首批两份证书的代码对象只在三块存储都不超过 `2^31 - 1` 字节时被选中，不服务「排除」范围内的启动。

## 各 Goal 的范围

| 范围 | Goal | 包含 | 排除 |
| --- | --- | --- | --- |
| `fa2-delta` | `d091f5de45`、`sm90_0fe11858d3`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b` | 三个存储都不超过 `2^31 - 1` 字节 | 至少一个存储超过 `2^31 - 1` 字节 |

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`。

| 范围 | kernel |
| --- | --- |
| `fa2-delta` | `AITER/_bwd_preprocess` |
