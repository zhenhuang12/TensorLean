# 证书 Goal 与 PTX 命题的逐项对照

证书仓 `work-certs` 分支有 707 个 AMD `Goal.lean`，没有一个的命题与 PTX 命题相同。全部差异待用户决定，相关清单行不得记为 `pass`。

[certificate-statements.tsv](certificate-statements.tsv) 每行对应一个 Goal、汇总、终止证明或反证模块，列出对应的 PTX Goal、差异编号和定义域。编号的含义如下。对照由阅读两侧的定理陈述得出，没有在 Lean 中证明两侧的强弱关系。

所有 AMD 命题都以 AMD 的机器模型、代码对象和启动状态陈述，程序按描述符的模式解码。这一点不单列编号。

## `_bwd_preprocess`：696 个 Goal

对应 `flash_bwd_dot_do_o_kernel` 的 `d091f5de45`、`sm90_0fe11858d3`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`。

| 编号 | 条款 | PTX | AMD |
| --- | --- | --- | --- |
| P1 | 存储大小 | 不限 | `Out`、`DO`、`Delta` 各不超过 `2^31 - 1` 字节。更大的存储上有反证，终止性除外 |
| P2 | 启动范围 | 一个 Goal 覆盖整个定义域 | 一个 Goal 只覆盖选中该代码对象的启动，整数参数在 32 位内。六个声明陈述 `uses` 中的第一组，`serves` 陈述全部各组。`served_on` 证明各对象合起来覆盖 P1 范围内步长都在 32 位的全部启动。步长超出 32 位的启动没有证书，见 [合成清单中的一行](bwd-preprocess-variants.md#合成清单中的一行) |
| P3 | `not_writes_land_issue3162` | 证明存在越界写入 | 在 P1 范围内证明相反的结论 `WritesLand` |
| P4 | `final_values` | 值是 PTX 程序的求和式。两个 Goal 另有前提 `SafeFromIssue3162` | 值是某个固定求和次序的舍入结果，次序随代码对象而定，NaN 的位不限 |
| P5 | `write_fits` | 每次写出的误差 | 终态每个 `Delta` 元素的误差。包含与 PTX 相同的界，另有一条按乘积绝对值之和给出的界 |
| P6 | 数据竞争 | `TrackedDRF` | wave 之间只允许向同一 LDS 地址写入同一个 binary32 数 |

PTX 的 `sgrid_frame_and_footprint` 另有前提 `B * H * seqlen_q_rounded < 2^31`，AMD 在 P1 范围内不需要它。

## `attn_fwd`：9 个 Goal

| 编号 | 条款 | PTX | AMD |
| --- | --- | --- | --- |
| F1 | 头数、长度、头维度 | 任意 | 每个对象固定，只有 batch 任意。数值见 TSV |
| F2 | 布局 | 只受布局约束 | 行内连续，stride 非负，指针和编译时标记的 stride 被 16 整除，每块存储小于 2 GiB，地址小于 `2^48` |
| F3 | 设备前提 | `write_fits` 对符合 ISA 和 TensorCore 模型的设备陈述 | `verified` 以 `Approximate`、`AlignedDot` 为前提，gfx950 另加 `BlockTranspose` |
| F4 | `write_fits` | 每次写出的误差 | 终态 `O` 与 LSE 的误差。容差取 PTX 规格原文 |
| F5 | `not_writes_land_issue3162` | 证明存在越界写入 | 没有对应的命题。在 F2 范围内证明 frame 和访问范围 |
| F6 | 变长与其他选项 | 8 个 Goal 接受变长 | 只有定长，没有窗口、ALiBi 和 softcap |
| F7 | 没有 key 的行 | LSE 为 `+∞` | 反证，变长对象写 `0` |
| F8 | 结果 | LSE 为 `+∞` | `stores_zero`、`not_verified`。每次合法启动都有 128 行写成 `0`。没有证明 `O` 和其余行的 LSE |

因果对象 `30535f6b`、`69a85111`、`77bda050` 没有对应的公开 PTX Goal，这些公开 Goal 都没有因果掩码。上表对它们比较的是同一个 PTX 规格 `flash_fwd_kernel_spec`。

### 整体受 `Served` 限制的证书

`forward-lse` 的差异只涉及没有可见 key 的行的 LSE（`RowServed`），其余结论须对每次启动成立。没有任何 `attn_fwd` 定理以 `Split.Served` 为显式前提。限制来自 F1 固定的长度。

| 证书 | 状态 |
| --- | --- |
| gfx950 `89051081`、`5cb9d681`、`8bc8dd85`，gfx942 `6a31b9f9`、`74faf337`、`09bbc1c2`、`77bda050` | 所有定理只覆盖每个 query 都有可见 key 的启动，即整体受限。数据竞争、终止、访问、frame、`O` 也不例外 |
| gfx950 `30535f6b`，gfx942 `69a85111` | 启动中总有看不到 key 的行。数据竞争、故障、终止、frame 对该对象的全部启动成立。`O` 与其余行的 LSE 未证明 |
| gfx950 `a13f07de`，gfx942 `eb2e8087` | 变长对象，只有一次启动的反证。没有对每次启动成立的定理 |

其他 kernel 也有名为 `Served` 的范围，含义不同，与 `forward-lse` 无关。它们同样限制整个证书：

- `_bwd_preprocess` 的 696 个 Goal，范围是 P1。例外是 6 个 `Termination` 模块，它们对任意存储大小成立。
- `fmha_bwd_hd128_dq_convert_bf16` 的 Goal，范围是 `DqConvert.Served`，见 C2、C3。
- `bwd_kernel_fused_noncausal` 的 Goal，范围见 B1 至 B7。

## `bwd_kernel_fused_noncausal`：1 个 Goal

对应 `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` 的 8 个 Goal。

| 编号 | 条款 | PTX | AMD |
| --- | --- | --- | --- |
| B1 | 头数 | 任意 `Hk`、`G` | 查询头和 KV 头都是 2 |
| B2 | 长度形式 | 4 个 Goal 接受变长 | 定长 |
| B3 | 长度 | 0 至 131072 | 两个长度都被 16 整除 |
| B4 | stride | 任意 | 非负且被 16 整除 |
| B5 | 指针 | 只受布局约束 | 16 字节对齐，地址小于 `2^48` |
| B6 | 存储 | 不限 | 每块小于 2 GiB |
| B7 | 累加份数 | `deterministic` 时可有多份 | 一份 |
| B8 | `dQ` 输出 | 写 fp32 累加区，比例由另一个 kernel 相乘 | 直接写 bf16 的 `DQ`，已乘比例 |
| B9 | `dK`、`dV` | 按查询头输出 | 按 KV 头求和。这里每个 KV 头只有一个查询头，结果相同 |
| B10 | `write_fits` | 每次写出的误差 | 终态的误差，容差相同 |
| B11 | `Lk = 0` | grid 为 0（`BugDisproof`） | 仍然启动，`DQ` 为 0 |
| B12 | `not_read_events_land_issue3162` | `H = 32768` 的反例 | 没有对应的命题，该头数由其他对象处理 |
| B13 | 概率上限 | 数值证明中的 `assumedFloatRanges` | 规格中的前提，概率不超过 `1025 / 1024` |
| B14 | 设备前提 | ISA 和 TensorCore 模型 | `Approximate`、`AlignedDot`、`BlockTranspose` |
| B15 | 数据竞争 | 6 个 Goal 为 `shared_drf`，2 个为 `drf_holds` | wave 之间允许向同一 LDS 地址写入同一个值 |

## `dq_convert`：1 个 Goal

对应 `flash_bwd_convert_dq_kernel` 的 4 个 Goal。

| 编号 | 条款 | PTX | AMD |
| --- | --- | --- | --- |
| C1 | 结果 | `dQ = Σ accum * c` | 只转换一次，没有比例参数。比例由梯度 kernel 相乘，该步骤未证明 |
| C2 | 分片与长度 | 可有多个分片，可变长 | 一个分片，定长，且 AITER 选中该对象（`decision` 为 `dqConvert`） |
| C3 | 地址 | 只受布局约束 | 每行的偏移都没有回绕，行之间不重叠，地址小于 `2^48`。序列步长达到 `2^32` 字节时有反证 |
| C4 | `final_values` 的舍入 | PTX 的舍入 | binary32 非规格化数先变为零。依据是 gfx950 实测 |
| C5 | `write_fits` | 规格容差 | 一次 BF16 舍入，绝对项 `2^-126`，输入须在 BF16 范围内。与规格容差的关系见 [dq-convert.md](dq-convert.md) |
| C6 | 同步 | 无竞争 | 仅 gfx942，反证。对象使用尚未写回的寄存器 |
