# instr-cluster

行：`cpAsyncBulkCluster`、`mapa`。

提案：gfx942 和 gfx950 都没有对应机制，由负责人决定是否跳过。经显存中转可以得到 `cpAsyncBulkCluster` 的数据结果，尚无完整定理。

## 检索

检索范围和版本如下，gfx942 与 gfx950 分别核查。

| 来源 | 版本 |
| --- | --- |
| 机器可读 ISA | `amdgpu_isa_cdna3.xml`（SHA-256 前缀 `af24feb9`）、`amdgpu_isa_cdna4.xml`（`bb2a96f3`），对照 `amdgpu_isa_cdna5.xml`（`0f2895ac`） |
| ISA 手册 | CDNA3（gfx942）、CDNA4（gfx950），见 [ISA 资料](../../isa/README.md) |
| LLVM | `AMDGPUUsage.md`、`AMDGPUDMAOperations.md`、`AMDGPUExecutionSynchronization.md` |
| AITER、composable_kernel | [instr.md 的检索版本](../instr.md#官方源码检索) |
| 捕获的 kernel | gfx942 57 个、gfx950 60 个不同的反汇编 |

检索词：`CLUSTER`、`MCAST`、`mcast-load-insts`、`cluster_load`、`shared::cluster`。

| 来源 | 结果 |
| --- | --- |
| CDNA3、CDNA4 XML 和手册 | 无匹配 |
| CDNA5 XML | `CLUSTER_LOAD_B32/B64/B128`、`CLUSTER_LOAD_ASYNC_TO_LDS_*` |
| LLVM `AMDGPUUsage.md` 的 Clusters | 只在支持 workgroup cluster 的目标上，例如 gfx1250 |
| LLVM `AMDGPUDMAOperations.md` | cluster 形式需要 `mcast-load-insts`，例如 GFX1250，且读取源为 global |
| CK `core/arch/amd_cluster_load.hpp` | 只在 `__gfx125__` 下 |
| 捕获的 kernel | `cluster_load` 为 0 |

LDS 只由本 workgroup 访问，两份 ISA 都没有访问另一 workgroup LDS 的地址形式。

## 该行给证书的保证

- `mapa` 给出 cluster 内另一 CTA 的共享地址，只是地址计算。
- `cpAsyncBulkCluster` 完成后，另一 CTA 的共享内存含有源区间的字节，该 CTA 的 mbarrier 收到到达。

## AMD 能给出的部分

写入方把数据存到显存（`CopyWordsExpected`），等待后对计数器到达（`ArriveExpected`）。读取方轮询计数器（`PollExpected`），再读到自己的 LDS（`CopyWordsExpected`）。`mapa` 的结果改为每个 workgroup 一段显存的地址，由整数行计算。

若数据本来就在 global，每个 workgroup 自行读取即可，不需要跨 workgroup 的拷贝。

## 尚缺

- 上述步骤没有合成一个定理。写入对另一 workgroup 可见需要缓存写回和失效，由 `fence` 的规则给出，这里没有陈述。
- `mapa` 没有命题。

## 重查条件

gfx942 或 gfx950 支持 workgroup cluster。
