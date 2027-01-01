# instr-tensor-memory

行：`tcAlloc`、`tcDealloc`、`tcRelinquish`、`tcCommit`、`tcCp`、`tcLd`、`tcSt`、`tcWait`。`tcMma` 有对应的矩阵指令，见 [instr.md](../instr.md#矩阵)。

提案：`tcCommit`、`tcCp`、`tcLd`、`tcSt`、`tcWait` 不跳过。`tcAlloc`、`tcDealloc`、`tcRelinquish` 没有运行时的对应，由负责人决定是否跳过。

## 检索

检索范围和版本如下，gfx942 与 gfx950 分别核查。

| 来源 | 版本 |
| --- | --- |
| 机器可读 ISA | `amdgpu_isa_cdna3.xml`（SHA-256 前缀 `af24feb9`）、`amdgpu_isa_cdna4.xml`（`bb2a96f3`），对照 `amdgpu_isa_cdna5.xml`（`0f2895ac`） |
| ISA 手册 | CDNA3（gfx942）、CDNA4（gfx950），见 [ISA 资料](../../isa/README.md) |
| LLVM | `AMDGPUUsage.md`、`AMDGPUDMAOperations.md`、`AMDGPUExecutionSynchronization.md` |
| AITER、composable_kernel | [instr.md 的检索版本](../instr.md#官方源码检索) |
| 捕获的 kernel | gfx942 57 个、gfx950 60 个不同的反汇编 |

检索词：`TENSOR`、`ACCVGPR`、`AGPR`、`alloc`、`permit`、`tmem`。

| 来源 | 结果 |
| --- | --- |
| CDNA3、CDNA4 XML | 没有 tensor memory 的指令。累加器在 VGPR 或 AGPR 中，搬运用 `V_ACCVGPR_READ_B32`、`V_ACCVGPR_WRITE_B32` |
| CDNA3 手册 7.5、CDNA4 手册 7.6 | `v_mfma_*` 的结果被后续指令使用前需要的等待周期 |
| LLVM | 寄存器数由 `.amdhsa_next_free_vgpr`、`.amdhsa_accum_offset` 在编译时给定，没有运行时分配 |
| AITER、CK | 没有运行时分配累加器的代码 |
| 捕获的 kernel | `v_mfma` 出现在 gfx942 的 41 个和 gfx950 的 44 个中 |

## 该行给证书的保证

| 行 | 保证 | AMD |
| --- | --- | --- |
| `tcAlloc`、`tcDealloc`、`tcRelinquish` | 得到不与其他存活分配重叠的列区间，归还后可再用 | 寄存器编号在编译时固定。不同的块使用不同的寄存器，由程序文本直接看出 |
| `tcCp` | 缩放因子等从共享内存进入 tensor memory | `ds_read` 到 VGPR，`LoadWordsExpected` |
| `tcLd`、`tcSt` | 累加器与寄存器之间的复制 | `MovExpected`，元素位置由 `TileLayoutExpected` 给出 |
| `tcCommit` | 此前的矩阵运算完成后到达 mbarrier | 等待周期之后到达，`PaddedSpacedExpected`、`DeferredArrivalExpected` |
| `tcWait` | 读写完成 | `WarpSyncExpected` 和等待周期 |

## 尚缺

- 分配器的状态没有命题。PTX 的分配在没有空闲列时等待，静态分配没有这种情形。
- `tcCp` 各形状的 tensor memory 编号没有单独陈述。`tcLd`、`tcSt` 的整行为 `TileLoadExpected`、`TileStoreExpected`。

## 重查条件

目标增加运行时分配的矩阵存储。
