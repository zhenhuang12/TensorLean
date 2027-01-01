# FA2 反向主 kernel 与 AITER `bwd_kernel_fused_noncausal`

本页对应 `proofs/FA2/flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel/` 的 8 个 `Goal.lean` 和 1 个 `BugDisproof.lean`。gfx950 已采集对象的证书在受限定义域内成立，命题与 PTX 不同。9 行在两个架构上均保持 `todo`，差异见「与 PTX 命题的差异」。

## 代码对象与证书

| 目标 | `kernel.hsaco` SHA-256 | 证书 |
| --- | --- | --- |
| gfx950 | `811b872114935b811701d97af9e587400d85339ac9fe5c2dc7339ded5f54723c` | `AMDGPU/gfx950/AITER/bwd_kernel_fused_noncausal/gfx950_811b872114/Goal.lean` |
| gfx942 | `365b305c…` | 无 |

对象是 AITER 经 Triton 编译的未修改产物，与证书放在同一目录。定理的命名空间为 `AMDGPU.gfx950.AITER.bwd_kernel_fused_noncausal.gfx950_811b872114.Goal`。

| 定理 | 内容 | 设备前提 |
| --- | --- | --- |
| `decoded` | 程序是 `.text` 在描述符模式下的完整解码 | 无 |
| `descriptor_abi` | 描述符给出规格要求的启动状态 | 无 |
| `satisfiable` | 规格的定义域非空 | 无 |
| `served` | AITER 恰在哪些调用中选中该对象 | 无 |
| `dispatched` | 这些调用满足规格的布局、常量和整除条件，且 PTX 与 AMD 的 `Pre` 等价 | 无 |
| `sound` | 等待状态、无故障、无死锁、终止、frame | 无 |
| `spaced` | 全部指令对的等待状态 | 无 |
| `verified` | `sound` 的各项和梯度误差界 | `DeviceFacts` |
| `certified` | `BwdNoncausal.Certified`，含 `sound` 与 `verified` | `DeviceFacts` |

`DeviceFacts` 含 `Approximate`、`AlignedDot`、`BlockTranspose`，依据见 [device-facts.md](device-facts.md)。

结论对 `B`、`Lq`、`Lk`、stride、地址、两种固件入口和全部交错成立。`sound` 的定义域是 `memSpec`。`verified` 的定义域是 `toleranceMemSpec`，它另要求概率不超过 `1025 / 1024`。容差取 PTX 规格原文。

## 逐个 Goal 的子义务

8 个 Goal 各有 5 条声明。

| PTX 声明 | 内容 | gfx950 定理 |
| --- | --- | --- |
| `DRF.drf_holds`（`sm90_1eb1a555e6`、`sm90_4c8bf76e69`）或 `DRF.shared_drf`（其余 6 个） | 无数据竞争 | `sound`。wave 之间只允许向同一 LDS 地址写入同一个值 |
| `DLF.dlf_all_ctas` | 无死锁 | `sound`，另含终止 |
| `Structural.not_read_events_land_issue3162` | 反例，`B = 2`、`H = 32768` 时 LSE 偏移超出 32 位 | 见「PTX 的两个反例」 |
| `Concrete.sgrid_frame_and_footprint` | 写入范围与 frame | `sound` |
| `Numerics.write_fits` | 写出值的误差界 | `verified` |

`verified` 陈述每个执行终态的 DQ、DK、DV。`write_fits` 陈述每次写出的误差。

## 与 PTX 命题的差异

**状态：差异，待用户决定。** 两个架构用同一条 AMD 命题，它与 PTX 命题不同，因此 9 行都不是 `pass`。gfx950 的证书只在下表的受限定义域内成立，gfx942 的证书也将如此。

PTX 的定义域见 `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec`（`flash_bwd_launch_template.lean` 395 行起）。AMD 的定义域见 `BwdNoncausal.spec` 和 `BwdNoncausal.divisibleBy`。

审批页按差异原因分开，编号对应下文各表。

| 差异 | 审批页 |
| --- | --- |
| 1 至 4、6、9，以及 5 的对齐 | [backward-fixed-shape.md](../differences/backward-fixed-shape.md) |
| 5 的地址上限 | [address-space.md](../differences/address-space.md) |
| 7、8 | [dq-scale.md](../differences/dq-scale.md) |
| 10 | [result-form.md](../differences/result-form.md) |
| 11、12 | [ptx-defects.md](../differences/ptx-defects.md) |
| 13 | [probability-range.md](../differences/probability-range.md) |
| 14 | [device-premises.md](../differences/device-premises.md) |
| 15 | [lds-same-value.md](../differences/lds-same-value.md) |

### 被排除的输入

行号写作 gfx942（AITER `e7d2453f`）/ gfx950（`581579ab`）。未写文件名的行号属于 `aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py`。

| # | PTX 要求 | 本对象 | 被排除的输入 | 官方代码 |
| --- | --- | --- | --- | --- |
| 1 | 任意 `Hk`、`G` | `HQ = HK = 2` | 其他头数，全部 GQA 和 MQA | 调优键 35-44 / 36-45，constexpr 参数 |
| 2 | 每批各自的长度，可带 `cu_seqlens` | `IS_VARLEN = 0` | 变长批次 | 4427 / 4449 |
| 3 | 每批长度 0 到 131072 | 两个长度都被 16 整除 | 其他长度 | Triton 3.8.0 按实参特化 |
| 4 | 任意行、头、批 stride | stride 非负且被 16 整除 | 其他 stride | 同上 |
| 5 | 指针只受布局约束 | 9 个指针 16 字节对齐，地址小于 `2^48` | 其他指针 | 同上 |
| 6 | 存储大小不限 | 每块存储至多 `2^31 - 1` 字节 | 更大的存储 | Triton `backends/amd/compiler.py` 217-228 |
| 7 | `deterministic` 时按 key 块拆成多份累加 | 只有一份 | `Nsplit > 1` | 无对应参数 |

第 1 至 6 项的输入由 AITER 编译出的其他代码对象处理，这些对象没有证书。AMD 对象另固定 `NUM_XCD = 8`，并要求调用不带 `rng_state`。

`BackwardCoversExpected` 把每个 PTX 启动归入 `Served`、`Uncaptured` 或 `Rejected`。这是对调用的分类，不补足上表的差异。

### 改变的结果与陈述

| # | PTX | AMD |
| --- | --- | --- |
| 8 | 写 fp32 的 `dq_accum`，值为初值加 `dQ / scale`，由 `flash_bwd_convert_dq_kernel` 乘 `scale` | 直接写 bf16 的 `DQ`，已乘 `sm_scale`（4373-4374 / 4395-4396） |
| 9 | `dk`、`dv` 按查询头输出 | 对同一 KV 头的 `G` 个查询头求和。`G = 1` 时两者相同 |
| 10 | `write_fits` 约束每次写出的值 | `verified` 约束终态的 DQ、DK、DV。容差同为 `.scaled (7/100) (1/100000)` |
| 11 | `Lk = 0` 时 grid 的 x 为 0（`BugDisproof`） | grid 取 `max(Lq, Lk)`（4790-4800 / 4812-4822），`Lq > 0` 时启动并把 DQ 写为 0 |
| 12 | `H = 32768` 时 LSE 偏移溢出（`not_read_events_land_issue3162`，反例） | 该头数由其他对象处理，是否溢出未查 |

### 前提

| # | 前提 | PTX 的对应项 |
| --- | --- | --- |
| 13 | 概率不超过 `1025 / 1024`（`toleranceMemSpec`） | `assumedFloatRanges`，在数值证明中使用 |
| 14 | `DeviceFacts`：两个架构都用 `Approximate`、`AlignedDot`，gfx950 另用 `BlockTranspose` | `unspecified.WithinIsa`、`TensorCoreModel` |
| 15 | wave 之间可向同一 LDS 地址写同一个值 | 6 行用 `shared_drf`，2 行用 `drf_holds`。逐行的强弱关系未证明 |

### 每行的范围

9 行都有差异 1、4 至 10、12 至 15。

| 行 | `Is_even_MN` | 差异 2（变长） | 差异 3（长度） | 差异 11（`Lk = 0`） |
| --- | --- | --- | --- | --- |
| `cc284c516e` Goal、`sm90_2547bedbce`、`sm100_007c00fefd`、`sm100_f1c1de48c8` | 1 | 实例本身无变长 | 无。长度已被 64 或 128 整除 | 有 |
| `sm90_1eb1a555e6`、`sm90_4c8bf76e69`、`sm100_5be3ae0a6d`、`sm100_c537daee20` | 0 | 有 | 有 | 有 |
| `cc284c516e` BugDisproof | 1 | 实例本身无变长 | 无 | 该行的命题就是此项，AMD 上没有同一反例 |

8 个实例的公共部分为 BF16、头维度 128、`BlockM = 64`，无 dropout、因果、窗口、ALiBi 和 softcap。

### 同一输入还可能选中其他代码对象

`FLASH_ATTENTION_TRITON_AMD_AUTOTUNE` 默认开启（`flash_attn_triton_amd/utils.py` 121-126 / 138-143）。Triton 对每组调优键逐个计时，选用最快的配置。`365b305c…` 和 `811b8721…` 对应 `BLOCK_M1 = BLOCK_N1 = BLOCK_M2 = BLOCK_N2 = 64`、`waves_per_eu = 1`、`num_stages = 1`、`num_warps = 4`。

| 设备 | 默认参加计时的配置 (`M1`, `N1 = M2`, `N2`, `waves_per_eu`, `num_stages`, `num_warps`) | 代码 |
| --- | --- | --- |
| gfx942，304 CU | (32,128,64,1,1,4)、**(64,64,64,1,1,4)**、(32,64,64,2,1,4) | 343-383，`e7d2453f` |
| gfx942，少于 304 CU | 4 个，不含本对象的配置 | 239-292，`e7d2453f` |
| gfx950 | 含本对象的配置，其余见源码 | 425 行起，`581579ab` |

因此即使输入落在受限定义域内，默认设置也可能启动另一个没有证书的对象。

### 实测

`365b305c…` 在 MI300X（gfx942，304 CU）上测得，主机 smc300x-ccs-aus-a16-40 GPU 7，镜像 `9ff1dae50b3f`，断网，AITER `e7d2453f`，Triton 3.8.0。输入为 bf16、2 头、头维度 128、正态分布，种子 913 至 915，形状 `(B, Lq, Lk)` 为 (1,128,128)、(1,16,16)、(2,256,384)、(3,144,2048)、(1,2048,128)、(1,4096,4096)。默认调优和只保留官方 (64,64,64,1,1,4) 配置各运行 18 次，36 次都按 HSACO 的 SHA-256 核对为本对象。两轮误差在所列位数内相同。

参考值由独立的 float64 计算得到。容差为规格原文 `0.07 * scale + 1e-5`，末列为各元素「误差 / 容差」的最大值。

| 参考的输入 | 输出 | 相对 Frobenius 误差 | 最大绝对误差 | 最大误差 / 容差 |
| --- | --- | --- | --- | ---: |
| kernel 收到的 LSE、Delta、scale | dQ | 2.22e-3 至 2.38e-3 | 6.05e-3 | 0.010 |
| | dK | 2.24e-3 至 2.39e-3 | 9.99e-3 | 0.013 |
| | dV | 2.22e-3 至 2.40e-3 | 8.87e-3 | 0.066 |
| 只用 q、k、v、dO，全程 float64 | dQ | 2.29e-3 至 2.62e-3 | 6.06e-3 | 0.010 |
| | dK | 2.30e-3 至 2.65e-3 | 1.05e-2 | 0.014 |
| | dV | 2.22e-3 至 2.40e-3 | 8.87e-3 | 0.066 |

`811b8721…` 在 MI355X（gfx950，256 CU）的一张空闲 GPU 上测得，位于 SaFE 集群 crusoe-safe，AITER `581579ab`，Triton 3.8.0，torch 2.11.0+rocm10.0.0，输入、种子、形状和轮次同上。36 次中有 27 次启动了本对象，下表只统计这 27 次。默认调优在 (1,16,16)、(3,144,2048)、(1,4096,4096) 的 9 次选了别的对象。只保留 (64,64,64,1,1,4) 配置时，六种形状全部启动本对象。

| 参考的输入 | 输出 | 相对 Frobenius 误差 | 最大绝对误差 | 最大误差 / 容差 |
| --- | --- | --- | --- | ---: |
| kernel 收到的 LSE、Delta、scale | dQ | 2.22e-3 至 2.38e-3 | 6.05e-3 | 0.010 |
| | dK | 2.24e-3 至 2.39e-3 | 9.34e-3 | 0.015 |
| | dV | 2.22e-3 至 2.40e-3 | 8.87e-3 | 0.066 |
| 只用 q、k、v、dO，全程 float64 | dQ | 2.29e-3 至 2.62e-3 | 6.06e-3 | 0.010 |
| | dK | 2.30e-3 至 2.65e-3 | 9.34e-3 | 0.015 |
| | dV | 2.22e-3 至 2.40e-3 | 8.87e-3 | 0.066 |

脚本、结果和全部启动过的代码对象在 [bwd-noncausal-gfx950.zip](bwd-noncausal-gfx950.zip)。AITER 源码放在另一路径时，编译结果的摘要不同，没有一次与本对象一致。推断 HSACO 中记录了源码路径。

两次测量的概率最大都为 0.63，没有接近 `1025 / 1024`。此前的记录只比较了 Delta，最大绝对误差 4.77e-07。上表被排除的输入没有对本对象的实测。其他官方路线的比较见 [routes.md](routes.md)。

## 主机给出的事实

grid、分块、张量布局、存储大小和整除条件由 `dispatched` 从分派得到，证书没有相应的额外前提。`dispatched` 的假设 `HostBackward` 是对 AITER `bwd.py` 所传参数的转写，与源码的对应由人工核对。

`Lk = 0` 在规格的定义域内。AITER 的 grid 取 `max(Lq, Lk)`，此时 kernel 仍会启动，证书证明 DQ 为 0。`B = 0` 或 `max(Lq, Lk) = 0` 时 grid 有一维为 0，不满足 `Dispatch.Legal`，没有机器启动。

## PTX 的两个反例

- **LSE 偏移溢出**。已采集对象只服务 2 个头且每块存储小于 2 GiB，`sound` 证明它的全部访问在界内。`H = 32768` 由 `Uncaptured` 的变体服务，这些变体是否溢出未查。
- **`Lk = 0` 的启动错误**（`BugDisproof`）。CUDA 的 `gridDim.x` 为 0。AMD 的 grid 在 `Lq > 0` 时各维为正，`sound` 覆盖该启动，结果与 PTX 不同，见差异 11。

## 验证

以下命令在 smc300x-ccs-aus-a16-31 上运行。

| 命令 | 结果 |
| --- | --- |
| `lake -d specs build AMDGPUCore AMDGPUSpecs` | 通过 |
| `lake -d proofs build AMDGPU.gfx950.AITER.bwd_kernel_fused_noncausal.gfx950_811b872114.Goal` | 通过 |
| 对上表 9 个定理运行 `#print axioms` | 只有 `propext`、`Classical.choice`、`Quot.sound` |

另对反向规格和分派逐次做 10 处错误改动，再构建 `AMDGPU.Shared.KernelRegistered`。改动涉及长度上限、存储上限、容差、概率上限、grid、`Lk > 0`、冲零模式、整除条件、主机 grid 和主机分块。10 处都使证明失败，未改动的对照通过。

## 未完成

- gfx942 `365b305c…` 没有证书。
- 差异 1 至 6 对应的代码对象和其他自动调优配置没有证书。
- 差异 1 至 15 待用户决定。
- 证书没有在设备上另行回放。
