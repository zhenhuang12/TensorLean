# `_bwd_preprocess` 的特化版本与 32 位索引回绕

FA2 `flash_bwd_dot_do_o_kernel`（`Clear_dQaccum=false`）的四个 Goal 对应 AITER 的 `_bwd_preprocess`。Triton 按参数取值编译出多个代码对象。本页给出选择规则、完整列表、实测摘要和 `2^31` 字节以上存储的行为。四行都没有完成。

AITER 行号取自 gfx950 镜像的 `581579ab`，路径前缀为 `aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/`。gfx942 镜像的 `e7d2453f` 中启动代码约提前 20 行。两个镜像的 Triton 3.8.0 使用同一个 `libtriton.so`。

## 选择规则

| 输入 | 特化 | 来源 |
| --- | --- | --- |
| 头维度、dtype、`IS_VARLEN`、`PRE_BLOCK` | `tl.constexpr`，每个取值一份代码 | `bwd.py` 2775 起的签名 |
| 整数等于 1，或 `None` | 编译期常量 | `native_specialize_impl` 实测 |
| 其他整数 | 32 位有符号范围内为 `i32`，到 `2^63` 之前为 `i64`，`2^63` 起为 `u64`，`2^64` 起抛 `OverflowError` | 同上 |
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
| `covers` | 定义域内的每次启动恰好选中列表中的一个版本 |
| `tight` | 列表中的每个版本都有启动会选中 |
| `reachable_exact` | 每个配置的 1,440 个版本中，四个 PTX Goal 的定义域恰好选中 1,120 个 |
| `served_exact` | 三个存储都不超过 `2^31 - 1` 字节时，恰好选中其中 180 个 |
| `wide_strides_are_large` | 超出 32 位的步长要求存储超过 `2^31 - 1` 字节，长度为 1 的维度除外 |

非负步长从 `2^31` 到 `2^63 - 1` 时 Triton 使用 `i64`，从 `2^63` 到 `2^64 - 1` 时使用 `u64`，达到 `2^64` 时报错。代码对象由版本、配置和超宽步长的集合 `Call.wide` 共同决定，`Call.wide` 的第 k 位对应签名中的第 k 个步长。

版本决定代码对象，这是对编译器的实测，未证明。`specialise.py exhaustive` 对每个配置编译 30,720 种 32 位参数组合，gfx950 三个配置共 92,160 种，gfx942 四个配置共 122,880 种，均符合。归档只有结果表，没有逐组合的运行日志。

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

排除的范围和待用户决定的事项见 [差异页](../differences/bwd-preprocess-storage.md)。四个 Goal 都不是 `pass`。

四个 Goal 的 kernel 都同时处理定长和变长，定义域相同，AMD 一侧六个声明的命题也相同。PTX 一侧四个 Goal 的前提不完全相同，见下表。AMD 命题在 [BwdPreprocessSplit.lean](../../../specs/AMDGPU/AITER/BwdPreprocessSplit.lean)，超限部分在 [BwdPreprocessExceeded.lean](../../../specs/AMDGPU/AITER/BwdPreprocessExceeded.lean)。

| PTX 声明 | PTX 的附加条件 | 存储不超过 `2^31 - 1` 字节 | 更大的存储 |
| --- | --- | --- | --- |
| `drf_holds` | 全局内存的单写者部分要求 `WritesPlaced` | 已证 | 四个对象已证为假 |
| `dlf_all_ctas` | 无 | 已证 | 六个对象已在整个定义域上证真 |
| `not_writes_land_issue3162` | 无，结论为否定 | `WritesLand` 已证 | 两个对象已证为假 |
| `sgrid_frame_and_footprint` | 定长，`B * H * seqlen_q_rounded < 2^31`，输出区已分离，另有 CTA 数、cluster 和内存单元的条件 | 已证 | 四个对象已证为假 |
| `final_values` | `d091f5de45` 和 `sm90_0fe11858d3` 为 `SafeFromIssue3162`，两个 `sm100` 无 | 已证 | 四个对象已证为假，对每种求和次序 |
| `write_fits` | 符号环境和数值模型的假设 | 已证 | 四个对象已证为假 |

「已证」指步长都在 32 位内的启动，见下文的 `served_on`。步长超出 32 位的启动见「64 位步长」一节。

PTX 的缺陷是 `dsoftmax_sum` 的写入回绕，条件是含填充的总行数超过 `2^31`。`NoDpsumInt32Overflow` 要求这个行数不超过 `2^31`，定长的内存保护条件则要求严格小于 `2^31`。这里的缺陷是输入的读取回绕，条件是元素索引达到 `2^31`。

反证的命题是某个超限启动失败。所用启动有 3 行，query 步长为 `2^30`，第 2 行的元素索引为 `2^31`。

- 一个 head 时，代码不读取索引 `2^31` 处的行。该行全为 1 或全为 2 时，`Delta` 的结果相同，而正确值是 128 和 512。
- 两个 head 时，`Delta` 位于回绕后的地址。一个 workgroup 在那里加载，另一个在那里写入。

### `Delta` 的写入也会回绕

[BwdPreprocessLands.lean](../../../specs/AMDGPU/AITER/BwdPreprocessLands.lean) 的启动为 3 个 batch、`2^10` 个 head、每行 `2^20` 个 query，`Delta` 有 `3 * 2^30` 个元素，即 12 GiB。两个输入是 `expand` 得到的视图，各占 256 字节。batch 2、head 0 的首个元素索引为 `2 * 2^30 = 2^31`。代码用 32 位计算索引，于是写到 `Delta` 之前 `2^33` 字节处。

`not_writes_land` 证明这次启动中有未完成的存储落在 `Delta` 之外，对象为 gfx942 `7b28cda8`（8 warps）和 gfx950 `5fab3cbf`（8 warps），两种固件入口都成立。它对应 PTX 的 `not_writes_land_issue3162`，后者同样没有大小条件。`Delta` 的行数超过 `2^31`，所以这次启动不满足 PTX 的 `NoDpsumInt32Overflow`。这一条只在 Lean 机器模型上证明，没有在设备上运行。

### 终止性与存储大小无关

[Termination.lean](../../../lean/AMDGPU/Lowering/Termination.lean) 的 `terminates` 对没有循环的程序证明：所有执行在同一步数内结束，且每个可达状态都能走到结束。前提是启动状态满足 `Launched`，并且每个 wave 已经结束或从入口起通过 `ends` 检查。它不限制参数取值和内存内容，竞争和回绕的地址都不影响结论。`ends` 沿两个分支检查程序，只要求每条指令都有定义，包括缓冲描述符为 raw 格式和 LDS 地址对齐。

`terminates_everywhere` 由此得到整个定义域上的 `Terminates`。已对上述四个读取回绕的对象和两个写入回绕的对象求值，每个对象数秒。其余选中超限启动的代码对象尚未逐个求值。

`DomainSplit`（[BwdPreprocessDomain.lean](../../../specs/AMDGPU/AITER/BwdPreprocessDomain.lean)）证明两部分不相交，并且合起来是整个 PTX 定义域，包括步长超出 32 位的启动。`Split.within` 还说明存储不超限的每次启动选中 `served` 中的一个版本，它的超宽步长集合在 `wideFor` 列出的范围内。

## 存储不超过 `2^31 - 1` 字节的 696 个代码对象

各配置的代表程序按代码字去重后有 428 个。但是，同一份代码可以配不同的描述符和参数区，二者都进入命题，所以实际需要 696 份证书，gfx942 为 464，gfx950 为 232。其中 268 份的代码字与另一份相同。gfx950 的 64 份和 gfx942 的 128 份，描述符和参数表都不同，原因是变长 kernel 不读取的 `max_seqlen_q` 是否编译为常量 1。gfx942 的另外 76 份参数表相同，只有描述符不同，例如 `010e49b0fa` 与 `bcc995a557` 都是定长、`L > 1`，配置不同，描述符第 13 个字分别为 `0xaf0103` 和 `0xaf0315`。这 268 份证书由 `share_checks` 或 `share_rounds` 从另一份得到，不重复求值。

每份 `Goal.lean` 给出四个 Goal 的全部六个声明，包括两种固件入口，前提 `Serves` 中含等待状态检查 `Meets`。登记用的 `PlacedGoal` 命题本身不合取 `Meets`。

`all_served/AllServed.lean` 的 `served_on` 对每个目标证明：`served` 的每个版本在每个配置下都有一份已证的代码对象。对应关系由内核查表检查。`Serves` 要求参数大小与调用一致，所以 `served_on` 只说明参数大小与代码对象一致的调用。它是条件性的：调用须满足 `Pre` 中的 `Passed`，由它不能单独推出某次调用的实参宽度一定相符。表中「某版本编译成这份代码」来自对编译器的实测，没有证明。

### 多个 barrier 的程序

192 份证书的程序分多级汇总，不同的代码字有 128 组。每一级从 LDS 读部分和，写回它们的和。下表按不同的代码字计数。

| target | 代码字组数 | barrier | LDS 字节 |
| --- | ---: | ---: | ---: |
| gfx942，8 wave | 32 | 3 | 512 |
| gfx942，4 wave，`PRE_BLOCK` 64 | 24 | 5 | 256 |
| gfx942，4 wave，`PRE_BLOCK` 128 | 24 | 9 | 512 |
| gfx950，8 wave | 24 | 3 | 512 |
| gfx950，4 wave | 24 | 3 | 512 |

它们都用 `DS_WRITE_B128`，其中一部分有多个 wave 把同一行的和写到同一个 16 字节单元。没有保存逐个程序的统计，所以不给出数目。命题中的 `joined` 只列出 fp32 数值相同的写入，见 `JointSpec`。

编译器在部分行上把加法并入乘加，因此各行的求和次序可以不同。`HoldsTree` 的次序是行号的函数，对所有启动相同，每种次序都恰好包含每个乘积一次，且至多十次舍入。

### 回放开销

在 a16-31 上以 `LEAN_NUM_THREADS=1` 多进程并行测量。下表早于等待状态检查的优化，当前版本没有全量重测。

| 证书 | 份数 | CPU 时间合计 |
| --- | ---: | ---: |
| 单 barrier，gfx942 | 180 | 25,820 s |
| 单 barrier，gfx950 | 120 | 12,782 s |
| 多 barrier，gfx942 | 80 | 15,590 s |
| 多 barrier，gfx950 | 48 | 6,705 s |
| 共享代码的证书 | 268 | 894 s |

72 份多 barrier 证书拆成多个模块后，`Internal/Wave*` 峰值为 5.03 GB，`Internal/Start` 为 10.34 GB，而 `Goal.lean` 仍达 24 GB。原因是等待状态检查对每条指令向前看 20 个状态。[WaitStatesNear.lean](../../../lean/AMDGPU/Semantics/WaitStatesNear.lean) 的 `spacedNear` 只看到该指令可能要求的距离，`unspaced_of_near` 证明它不会接受原检查拒绝的程序。对 `gfx942_cd77997c26/Goal.lean`，在本机单份测量，峰值从 25.2 GB 降到 9.9 GB，CPU 时间从 122 s 降到 40 s。

四份读取回绕反证的分块在 a16-31 上峰值为 5.94 GB。gfx950 `6eca7ffa41` 的 LDS 重复写反证原为两个 27.3 GB 的模块，现按固件入口和 wave 分为八个。每个 wave 在任意 LDS 内容下单独求值，由 [BwdPreprocessPhases.lean](../../../specs/AMDGPU/AITER/BwdPreprocessPhases.lean) 合成一次执行。在本机逐个测量，峰值为 6.1 至 7.4 GB，每个约 20 秒。

## 合成清单中的一行

四个 PTX Goal 各占一行，每个目标分开登记。AMD 的一行由该目标的全部代码对象合成，任何单个证书都不能代表这一行。

| target | `served` 的版本 | 配置 | 版本与配置的组合 | 证书 |
| --- | ---: | ---: | ---: | ---: |
| gfx942 | 180 | 4 | 720 | 464 |
| gfx950 | 180 | 3 | 540 | 232 |

每个组合恰好归一份证书，由证书中的 `uses` 列出。组合对应的 HSACO 在 gfx950 有 360 份，在 gfx942 有 720 份。代码字、描述符和参数都相同的 HSACO 共用一份证书，例如 gfx950 位置 (3,0) 的 `8d843e695f` 和 (4,1) 的 `bf725dad37`。设备归档中每个架构各有 128 对这样的 HSACO，逐字段比对相同。gfx942 的配置 (64,1,1,8) 和 (128,2,1,4) 没有设备归档，也没有这项逐字段比对。登记变长证书时，要按位置保存各 HSACO 的摘要，并核对程序等价。自动调优按计时选择配置，同一次调用可能选中任一配置，所以每个配置都要覆盖。

### 登记方式

`CONTRACTS[(target, PTX Goal)]` 的值是一组 `Contract`，目前每组各 1 个。登记齐时 gfx942 需 464 个，gfx950 需 232 个。`check_contract` 要求如下。

- 每个 `Contract` 的 `capture_sha256` 不同，与证据记录 `variants` 的键一一对应，缺一个或多一个都会拒绝。
- 同一声明在各 `Contract` 中的命题和结论类别相同，所属定理不同。
- 声明记 `restricted`。其余定义域上的反证已证明的代码对象可以记 `served`，另加 `<声明>/exceeded` 和 `<声明>/domain`，前者为反证，后者说明两部分合起来是 PTX 的定义域。
- 证据的 `code_objects` 写明已登记几份、共需几份。没有登记齐的行只能是 `review`。

清单行和 `variants` 都没有陈述「这些对象覆盖全部启动」。`all_served/AllServed.lean` 的 `served_on` 给出每个 `served` 版本和配置对应的证书。`ServedOn.every_call` 的结论仍要求启动满足 `Pre`，其中 `Passed` 要求实参与选中对象的参数表一致。合同目前没有绑定这两个定理的位置。

### 启动的覆盖情况

| PTX 定义域中的启动 | 代码对象 | 状态 |
| --- | --- | --- |
| 三个存储都不超过 `2^31 - 1` 字节，步长都在 32 位内 | 696 份，均有证书 | 已证，适用于满足 `Pre`（含 `Passed`）且选中对应对象的启动，见 `ServedOn.every_call` |
| 三个存储都不超过 `2^31 - 1` 字节，有步长超出 32 位 | gfx942 需 10,036 份证书，gfx950 需 5,016 份 | 没有证书，总命题 `EveryCall` 未证明 |
| 有存储超过 `2^31 - 1` 字节 | 每个配置另有 940 个版本，步长超出 32 位时更多 | 四个对象有读取回绕的反证，两个有写入回绕的反证，终止性只对这六个对象证明 |
| 因果版本 | `_bwd_preprocess` 没有因果参数 | 不适用 |

这些结论还依赖以下没有在 Lean 中证明的前提。

- 某个版本和配置编译成哪份代码，由编译器实测得出。
- `Serves` 针对参数大小与代码对象一致的启动，`kernargs` 取自对象的元数据。
- `Launch.Pre` 要求 O、dO、Delta 以及变长时 `cu_seqlens_q` 的首地址加整块存储长度都不超过 `2^48`。此上界不适用于参数区。

### 每个对象的分派记录

[capture_variants.py](../../../tools/amdgpu/capture_variants.py) 为 `served` 的 180 个版本各发起一次未改动的 AITER 反向调用。每次调用前清空自动调优的缓存，与新进程的状态相同，因此 Triton 会把 AITER 为该设备列出的配置逐个启动。记录按 HSACO 摘要存放，换到另一份 HSACO 时先把 `Delta` 填为 NaN，每份 HSACO 启动后与 float64 结果比较。连续两个配置的 HSACO 相同时，只留下后一个的记录，中间没有重新填 NaN，所以不能当作两个配置各自的独立测量。`_bwd_preprocess` 之后的 kernel 不启动。

| 目标 | 设备 | 主机 | 用例 | 启动过的配置 | 得到记录的证书 | `Delta` 最大绝对误差 |
| --- | --- | --- | ---: | --- | ---: | ---: |
| gfx942 | MI300X，304 CU | smc300x-ccs-aus-a16-40，GPU 7 | 180 | 180 批、360 条记录。(64,2,2,8) 和 (64,1,1,4) 各 180 条 | 232 / 464 | 3.7e-6 |
| gfx950 | MI355X | `crusoe-safe:1798787996078`，GPU 7 | 180 | 180 批、360 条记录。(64,2,2,8) 83 条，(64,2,1,8) 97 条，(64,2,2,4) 180 条。前两个的代码对象相同，每批只留一条 | 232 / 232 | 3.7e-6 |

记录在 [captures-gfx942-variants.zip](captures-gfx942-variants.zip) 和 [captures-gfx950-variants.zip](captures-gfx950-variants.zip)，含 `verified_revision`，HSACO 摘要与离线表中对应位置的一致。证书目录按代表程序组织。gfx950 有 192 个位置、gfx942 有 256 个位置的 HSACO 摘要与代表不同。已归档的设备样本中，每个架构各有 128 对不同 HSACO 的程序字段相同。gfx942 配置 0 和 2 尚缺同样的逐字段实测比对。复查用 `capture_pack.py --check`。

gfx942 的其余 232 份对应配置 (64,1,1,8) 和 (128,2,1,4)。AITER 只在少于 304 CU 的设备上使用它们，现有的 MI300X 分派不到。完整清单见 [bwd-preprocess-not-launched.tsv](bwd-preprocess-not-launched.tsv)。这些证书没有 `kernel.json`，不得登记。因此 gfx942 的四行目前凑不齐全部代码对象。

### 登记所需的内容

- 描述符第 5 个字取 HSACO 中的真实入口偏移，为 4160、4288 或 4352。
- 登记的命题在 [BwdPreprocessPlacedGoal.lean](../../../specs/AMDGPU/AITER/BwdPreprocessPlacedGoal.lean)。它们与 [BwdPreprocessSharedGoal.lean](../../../specs/AMDGPU/AITER/BwdPreprocessSharedGoal.lean) 的六个命题范围相同，区别是后者写「存在一组版本和配置」，前者对合同列出的每一组成立。参数都从代码对象读出，`places` 取自证书目录的 `uses.json`，计入合同摘要。
- 合同另外固定完整 HSACO 的 SHA-256、描述符的 16 个字、`places`、对应的启动配置、TTIR 去掉注释和源码位置后的摘要、归档 ZIP 的 SHA-256 和其中三次启动、六个定理名，见 [contracts.py](../../../scripts/lint/contracts.py) 的 `BWD_PREPROCESS_OBJECTS`。测试用官方采集包和离线编译表核对这些值，不读证书。
- 目前只有 gfx950 `9367e91f00` 和 gfx942 `bcc995a557` 有这种形式的定理，由 `place_goals` 生成。其余证书只有 `SharedGoal` 的命题和 `serves_places`，登记前要同样生成。
- 这些证书没有按对象给出 `/exceeded` 和 `/domain`，六个声明都记 `restricted`。

### 首批两份证书的回放

主机 smc300x-ccs-aus-a16-31，2027-01-01，内存模型为 `b0616aea`。最近一次回放的主仓提交为 `6e02c542`，证书提交为 `55587701`，此后登记前的提交没有改动 Lean 文件。删除本地构建后重建，再按 [verify.py](../../../tools/amdgpu/verify.py) 的声明行流程检查。

| | gfx950 `9367e91f00` | gfx942 `bcc995a557` |
| --- | --- | --- |
| 登记的定理 | 24 条，4 个 Goal 各 6 条 | 24 条，4 个 Goal 各 6 条 |
| 传递公理 | `propext`、`Classical.choice`、`Quot.sound`，见 [日志](bwd-preprocess/axioms-gfx950.jsonl) | 同左，见 [日志](bwd-preprocess/axioms-gfx942.jsonl) |
| leanchecker | 213 个模块通过 | 213 个模块通过 |
| 第 216 / 223 个字的 `v_pk_add_f32` 改为 `v_pk_mul_f32` | `Served.lean` 被内核拒绝 | `Served.lean` 被内核拒绝 |
| 描述符 `rsrc2` 由 `0x3a0` 改为 `0x3a2` | `Served.lean` 被内核拒绝 | `Served.lean` 被内核拒绝 |
| 位置改为 `(1082, 2)` | `Goal.lean` 被内核拒绝 | `Goal.lean` 被内核拒绝 |
| 绝对误差界缩小到约百分之一 | `BwdPreprocessParts.lean` 无法证明 | `BwdPreprocessParts.lean` 无法证明 |
| 合同改用 `SharedGoal.DataRaceFree` | `audit_module` 拒绝 | `audit_module` 拒绝 |

## 64 位步长

PTX 的步长参数为 64 位（`params.o_row_stride` 等，`.int .w64`），所以超宽步长在定义域内。batch、head、序列长度和总行数是 32 位有符号数，因此 `max_seqlen_q` 不会超出 32 位，`InPtxDomain.lengths` 记录了这个条件。

存储不超过 `2^31 - 1` 字节时，超宽步长只能属于长度为 1 的维度，或没有行的变长输入。按未修改的 AITER 离线编译全部可达组合，得到的不同代码对象如下。

| target | 每个头维度的组合 | 代码对象 | 不同的代码 | 需要的证书 |
| --- | ---: | ---: | ---: | ---: |
| gfx942 | 59,904 | 13,872 | 6,269 | 10,036 |
| gfx950 | 44,928 | 6,936 | 4,046 | 5,016 |

批量证明没有启动，这些证书都不在仓库中。步长超出 32 位的启动因此尚未证明，差异清单中有对应条目。

[BwdPreprocessEveryCall.lean](../../../specs/AMDGPU/AITER/BwdPreprocessEveryCall.lean) 的 `EveryCall` 是总覆盖命题：定义域内存储不超限的每次调用，在设备可能使用的每个配置下，都有一份已证的代码对象，其参数大小与该调用传入的参数一致。`every_call` 从按头维度和超宽步长集合分组的 `GroupProved` 推出它。
