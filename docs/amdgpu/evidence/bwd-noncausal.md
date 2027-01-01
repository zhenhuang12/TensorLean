# FA2 反向主 kernel 与 AITER `bwd_kernel_fused_noncausal`

本页对应 `proofs/FA2/flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel/` 的 8 个 `Goal.lean` 和 1 个 `BugDisproof.lean`。gfx950 已采集对象的证书已完成。9 行在两个架构上均保持 `todo`，原因见「未完成」。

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

## 实例与变体

8 个 PTX 实例的公共部分为 BF16、头维度 128、`BlockM = 64`，无 dropout、因果、窗口、ALiBi 和 softcap。

| 实例 | `even_MN` |
| --- | --- |
| `cc284c516e`、`sm90_2547bedbce`、`sm100_007c00fefd`、`sm100_f1c1de48c8` | 1 |
| `sm90_1eb1a555e6`、`sm90_4c8bf76e69`、`sm100_5be3ae0a6d`、`sm100_c537daee20` | 0，批次可以变长 |

`BackwardCoversExpected` 证明每个 PTX 启动恰属于一类：

| 类别 | 条件 | 状态 |
| --- | --- | --- |
| `Served` | 2 个头，等长且长度被 16 整除，行内连续，指针和 stride 被 16 整除，每块存储小于 2 GiB，无 `rng_state`，`NUM_XCD = 8` | gfx950 已证 |
| `Uncaptured` | 其他头数、变长、其余对齐或更大的存储等 | AITER 有对应变体，未采集 |
| `Rejected` | softcap 不为 0 | AITER 抛出异常。这 8 个实例都没有 softcap |

同一变体的其他自动调优配置是另外的代码对象，也未证明。本证书对应的配置是 `backwardCaptureConfig`。

## 主机给出的事实

grid、分块、张量布局、存储大小和整除条件由 `dispatched` 从分派得到，证书没有相应的额外前提。`dispatched` 的假设 `HostBackward` 是对 AITER `bwd.py` 所传参数的转写，与源码的对应由人工核对。

`Lk = 0` 在规格的定义域内。AITER 的 grid 取 `max(Lq, Lk)`，此时 kernel 仍会启动，证书证明 DQ 为 0。`B = 0` 或 `max(Lq, Lk) = 0` 时 grid 有一维为 0，不满足 `Dispatch.Legal`，没有机器启动。

## PTX 的两个反例

- **LSE 偏移溢出**。已采集对象只服务 2 个头且每块存储小于 2 GiB，`sound` 证明它的全部访问在界内。`H = 32768` 由 `Uncaptured` 的变体服务，这些变体是否溢出未查。
- **`Lk = 0` 的启动错误**（`BugDisproof`）。CUDA 的 `gridDim.x` 为 0。AMD 的 grid 在 `Lq > 0` 时各维为正，`sound` 覆盖该启动，因此这个缺陷在已采集对象上不存在。

## 登记建议

为该对象登记一条 `Contract`：

- `module` 为 `AMDGPU/gfx950/AITER/bwd_kernel_fused_noncausal/gfx950_811b872114/Goal.lean`
- `capture_sha256` 为 `contracts.py` 的 `capture_digest` 对采集记录算出的摘要，与上表的 hsaco 摘要不同
- `contracts.py` 要求各变体的同名声明使用同一命题。`Certified`、`BackwardServedExpected` 和 `BackwardContractExpected` 定义在主仓 `specs/AMDGPU/AITER/`，可作为命题来源
- `certified` 带 `DeviceFacts` 前提，登记的命题须写出这项前提
- softcap 的子义务用 `Skip`，依据是 AITER `interface_v2.py` 第 242 行和第 582 行的断言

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
- `Uncaptured` 的变体和其他自动调优配置没有采集，也没有证明。
- 证书没有在设备上另行回放。
