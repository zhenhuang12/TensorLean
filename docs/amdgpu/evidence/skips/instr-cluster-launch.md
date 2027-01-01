# instr-cluster-launch

行：`clcTryCancel`、`clcIsCanceled`、`clcFirstCtaid`。

提案：gfx942 和 gfx950 没有取消启动的机制，由负责人决定是否跳过。原子计数可以给出动态分派工作的保证。

## 检索

检索范围和版本如下，gfx942 与 gfx950 分别核查。

| 来源 | 版本 |
| --- | --- |
| 机器可读 ISA | `amdgpu_isa_cdna3.xml`（SHA-256 前缀 `af24feb9`）、`amdgpu_isa_cdna4.xml`（`bb2a96f3`），对照 `amdgpu_isa_cdna5.xml`（`0f2895ac`） |
| ISA 手册 | CDNA3（gfx942）、CDNA4（gfx950），见 [ISA 资料](../../isa/README.md) |
| LLVM | `AMDGPUUsage.md`、`AMDGPUDMAOperations.md`、`AMDGPUExecutionSynchronization.md` |
| AITER、composable_kernel | [instr.md 的检索版本](../instr.md#官方源码检索) |
| 捕获的 kernel | gfx942 57 个、gfx950 60 个不同的反汇编 |

检索词：`LAUNCH`、`DISPATCH`、`CANCEL`、`MSG`、`cluster_launch`、`atomic_add`。

| 来源 | 结果 |
| --- | --- |
| CDNA3、CDNA4、CDNA5 XML | 没有取消或查询 workgroup 启动的指令。手册把 `S_SENDMSG` 写作向主机发送消息，没有列出取消启动 |
| CK `core/config.hpp:221-234` | `CK_TILE_ENABLE_CLUSTER_LAUNCH` 的设备端只在 `__gfx125__` 下为 1 |
| AITER `_triton_kernels/gemm/grouped/gmm.py` | 各 workgroup 用 `atomic_add` 领取 tile 编号，领完为止 |
| 捕获的 kernel | global 或 buffer 原子操作出现在 gfx942 的 8 个和 gfx950 的 9 个中 |

## 该行给证书的保证

每个 cluster 的坐标至多被一个应答取得，被取得的 cluster 不再启动。应答还区分“已取消”和“没有剩余”。证书由此得到每块输出恰好计算一次。

## AMD 能给出的部分

`ArriveCountExpected` 说明原子加返回加之前的值，并在一步内把计数增加。因此各次领取得到不同的编号。编号小于总数对应“已取消”，坐标由编号计算。所有 workgroup 照常启动，领不到编号的直接结束。

## 尚缺

- 没有与取消启动对应的机器状态。
- 编号的不重复由 `ClaimsExpected` 对整个执行给出，坐标由 `ClusterNumberExpected` 给出。

## 重查条件

目标或 HSA 增加取消未启动 workgroup 的接口。
