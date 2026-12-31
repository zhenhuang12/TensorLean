# `_bwd_preprocess` 的特化版本与 32 位索引回绕

FA2 `flash_bwd_dot_do_o_kernel`（`Clear_dQaccum=false`）的四个 Goal 对应 AITER 的 `_bwd_preprocess`。Triton 按参数取值编译出多个代码对象。本页给出选择规则、完整列表、实测摘要和 `2^31` 字节以上存储的行为。四行仍为 `todo`。

AITER 行号取自 gfx950 镜像的 `581579ab`，路径前缀为 `aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/`。gfx942 镜像的 `e7d2453f` 中启动代码约提前 20 行。两个镜像的 Triton 3.8.0 使用同一个 `libtriton.so`。

## 选择规则

| 输入 | 特化 | 来源 |
| --- | --- | --- |
| 头维度、dtype、`IS_VARLEN`、`PRE_BLOCK` | `tl.constexpr`，每个取值一份代码 | `bwd.py` 2775 起的签名 |
| 整数等于 1，或 `None` | 编译期常量 | `native_specialize_impl` 实测 |
| 其他整数 | 32 位范围内为 `i32`，更大为 `i64`，`2^63` 起为 `u64`，`2^64` 起抛 `OverflowError` | 同上 |
| 整数被 16 整除（含 0） | 附加整除标记 `D` | 同上 |
| 指针 16 字节对齐 | 附加整除标记 `D` | 同上 |
| 张量存储不超过 `2^31 - 1` 字节 | 附加 `tt.pointer_range=32`，下文记为 `S` | Triton `backends/amd/compiler.py` 217-228 |
| `FLASH_ATTENTION_TRITON_AMD_AUTOTUNE`，默认开启 | Triton 逐个计时后选用最快的配置 | `utils.py` 138，`bwd.py` 225-241、334-343、413-424 |

自动调优的配置如下，格式为 (`PRE_BLOCK`, `waves_per_eu`, `num_stages`, `num_warps`)。

| 设备 | 配置 |
| --- | --- |
| gfx942，少于 304 CU | (64,1,1,8)、(64,2,2,8)、(128,2,1,4) |
| gfx942，304 CU（本机 MI300X） | (64,2,2,8)、(64,1,1,4) |
| gfx950 | (64,2,2,8)、(64,2,1,8)、(64,2,2,4)，前两个的代码相同 |

关闭自动调优时的配置见 `bwd.py` 50-130，已包含在上表中。`sweep` 模式不能由环境变量选中。

## 列表与覆盖证明

[BwdPreprocessSelect.lean](../../../specs/AMDGPU/AITER/BwdPreprocessSelect.lean) 定义 `variants`，每个配置 1,440 个：四个头维度，三个存储标记，`Out` 与 `DO` 步长是否全部被 16 整除，以及长度类别。[BwdPreprocessSelectProof.lean](../../../specs/AMDGPU/AITER/BwdPreprocessSelectProof.lean) 证明以下命题。

| 定理 | 内容 |
| --- | --- |
| `covers` | 整数参数都在 32 位内的每次启动恰好选中列表中的一个版本 |
| `tight` | 列表中的每个版本都有启动会选中 |
| `reachable_exact` | 每个配置的 1,440 个版本中，四个 PTX Goal 的定义域恰好选中 1,120 个 |
| `served_exact` | 三个存储都不超过 `2^31 - 1` 字节时，恰好选中其中 180 个 |
| `wide_strides_are_large` | 超出 32 位的步长要求存储超过 `2^31 - 1` 字节，长度为 1 的维度除外 |

`covers` 假设 `Arguments.Fit`。步长超出 32 位时 Triton 生成 `i64` 版本，这些版本以及长度为 1 的维度上的超宽步长不在列表内。

版本决定代码对象，这是对编译器的实测，未证明。gfx942 的 153,600 种和 gfx950 的 92,160 种 32 位参数组合均符合。

## 编译与分派

| 目标 | 配置数 | 不同的 HSACO | 经 AITER 分派的调用 | 分派到的不同对象 | `Delta` 最大绝对误差 |
| --- | ---: | ---: | ---: | ---: | ---: |
| gfx942 | 4 | 5,760 | 176 | 126 | 4.5e-6 |
| gfx950 | 3 | 2,880 | 176 | 116 | 3.9e-6 |

编译不需要 GPU。源码路径写在调试字符串里，必须是 `/tmp/aiter-clean`。分派到的对象摘要全部在离线表中。已采集的 `bcc995a5`、`3fb2add4`、`9367e91f`、`e331d723` 与离线结果逐字节相同。

gfx942 另用仓库中的 `specialise.py dispatch` 复跑 160 次调用，得到 184 次启动和 125 个不同对象，全部在表中，最大误差 4.6e-6。gfx950 的分派只用等价的临时脚本运行过，用仓库脚本复跑时没有等到节点。

```bash
specialise.py table --target gfx942 --aiter /tmp/aiter-clean
specialise.py dispatch --target gfx942 --aiter /tmp/aiter-clean
specialise.py wrap --target gfx942 --aiter /tmp/aiter-clean
```

工具为 [specialise.py](../../../tools/amdgpu/specialise.py)，在采集镜像内运行。结果在 [bwd-preprocess-variants.zip](bwd-preprocess-variants.zip)。

| 文件 | 内容 |
| --- | --- |
| `table-<gfx>.json` | 每个配置按 `variants` 的顺序列出 HSACO 的 SHA-256 |
| `dispatch-gfx942-paired.jsonl`、`dispatch-gfx950.jsonl` | 两个目标上的同一组 176 次调用 |
| `dispatch-gfx942.jsonl` | 仓库脚本的复跑 |
| `wrap-<gfx>.json` | `2^31` 个元素以上的首次运行 |
| `wrap-runs-<gfx>.jsonl` | 同一输入的定长与变长运行，自动调优开和关各一次 |

## 存储达到 `2^31` 字节以上

AITER 接受这种输入。`bwd.py` 4470-4790 和 `interface_v2.py` 没有大小检查。kernel 用 int32 计算元素索引（`bwd.py` 2806-2830）。没有 `tt.pointer_range` 的代码把索引符号扩展到 64 位，因此从元素 `2^31` 起的行会从其位置之前 `2^32` 个元素处读取。

实测形状为 `(2, 65600, 128, 128)`，每个张量 4.3 GB，步长都在 32 位内。张量内全为 1，张量外为 2 和 3，每行应得 128。

每次运行都得到同样的结果：索引低于 `2^31` 的 16,777,216 行均为 128，索引从 `2^31` 起的 16,384 行均为 768。变长输入为两个各 65,600 行的序列。

| 设备 | 自动调优 | 定长代码对象 | 变长代码对象 |
| --- | --- | --- | --- |
| MI300X，gfx942 | 关、开 | `d876fe39`，8 warps | `23586b37`，8 warps |
| MI355X，gfx950 | 关 | `63a5aec5`，8 warps | `2b278503`，8 warps |
| MI355X，gfx950 | 开 | `4006f967`，4 warps | `e12eec76`，4 warps |

`d876fe39`、`23586b37`、`63a5aec5` 和 `2b278503` 各有证书，每份证明两个命题。`4006f967` 和 `e12eec76` 只有实测。

| 命题 | 内容 |
| --- | --- |
| `LoadIndexWraps`，变长为 `Packed.LoadIndexWraps` | 两种固件入口各有一个合法启动，其中某个 wave 从 `Out` 之前 `2^32` 个元素处读取，该地址在所有缓冲区之外，因此这次启动不满足 `Machine.Correct` |
| `Shared.FootprintFails` | 这次启动在四个 PTX Goal 的定义域内，满足它们的 `NoDpsumInt32Overflow`，但越出允许读取的范围 |

`i64` 步长版本在同样大小下的行为尚未检查。

## 按声明拆分定义域

[BwdPreprocessSplit.lean](../../../specs/AMDGPU/AITER/BwdPreprocessSplit.lean) 为四个 Goal 的六个声明各写一条命题，`limit` 给出适用的启动。四个 Goal 的 kernel 都同时处理定长和变长，定义域相同，因此命题也相同。

| PTX 声明 | PTX 的附加条件 | 存储不超过 `2^31 - 1` 字节 | 更大的存储 |
| --- | --- | --- | --- |
| `drf_holds` | 无 | 未证 | 未证 |
| `dlf_all_ctas` | 无 | 未证 | 未证 |
| `not_writes_land_issue3162` | 无，结论为否定 | `WritesLand`，未证 | 对应 `IndexWraps`，四个对象已证 |
| `sgrid_frame_and_footprint` | `B * H * seqlen_q_rounded < 2^31` | 未证 | 为假，四个对象已证 |
| `final_values` | `d091f5de45` 和 `sm90_0fe11858d3` 为 `SafeFromIssue3162`，两个 `sm100` 无 | 未证 | 实测为假，未证 |
| `write_fits` | 无 | 未证 | 未证 |

PTX 的缺陷是 `dsoftmax_sum` 的写入回绕，条件是总行数超过 `2^31`。这里的缺陷是输入的读取回绕，条件是元素索引达到 `2^31`。上面的反例只有 1,680 万行，满足 PTX 的条件，所以 PTX 已证正确的一部分启动在 AMD 上是错的。

## 存储不超过 `2^31 - 1` 字节的 428 个程序

各配置的代表程序按代码字去重后有 428 个，gfx942 为 260，gfx950 为 168。全部可以解码并符号执行到 `s_endpgm`。

| 检查 | 通过 | 方式 | 说明 |
| --- | ---: | --- | --- |
| `checkWords`，控制流、等待、寄存器和 LDS | 300 | Lean 内核 | 12 核共 17 分 53 秒，每个程序的中位数 19 秒 |
| `Shape.check`，全局读写的掩码和地址 | 428 | 求值 | 12 个分片共 26 分 53 秒。内核检查尚不可行：默认递归上限下四个试验程序均失败，提高上限后第一个程序超过 64 GB 内存 |

其余 128 个程序分两级汇总，有两个 barrier，两个 wave 会把同一个值写到同一个 LDS 字。`checkWords` 目前只处理一个 barrier。对 `6eca7ffa41` 已证明现有的 `Correct` 因这一写入冲突而不成立，需要允许同值写入的机器级命题。PTX 的 `BenignSharedOverlap` 允许这种情况。

[BwdPreprocessAddressesSound.lean](../../../specs/AMDGPU/AITER/BwdPreprocessAddressesSound.lean) 证明单个读写通过检查后与源码的索引和掩码一致，存储不超过 `2^31 - 1` 字节时地址准确，并证明预加载固件入口的状态。尚缺四步：可在内核中运行的地址检查，普通固件入口的状态，求和次序的检查，以及组合成 `Shared.Served`。因此这 428 个程序都还没有完整的正确性定理。
