# instr-bulk-copy

行：`cpAsyncBulk`、`tmaLoad`、`tmaStore`、`fenceProxyAsync`。

提案：不跳过。没有独立的拷贝引擎，由各 lane 的读写给出相同的内存结果。

## 检索

检索范围和版本如下，gfx942 与 gfx950 分别核查。

| 来源 | 版本 |
| --- | --- |
| 机器可读 ISA | `amdgpu_isa_cdna3.xml`（SHA-256 前缀 `af24feb9`）、`amdgpu_isa_cdna4.xml`（`bb2a96f3`），对照 `amdgpu_isa_cdna5.xml`（`0f2895ac`） |
| ISA 手册 | CDNA3（gfx942）、CDNA4（gfx950），见 [ISA 资料](../../isa/README.md) |
| LLVM | `AMDGPUUsage.md`、`AMDGPUDMAOperations.md`、`AMDGPUExecutionSynchronization.md` |
| AITER、composable_kernel | [instr.md 的检索版本](../instr.md#官方源码检索) |
| 捕获的 kernel | gfx942 57 个、gfx950 60 个不同的反汇编 |

检索词：`LDS`、`TENSOR`、`DMA`、`TDM`、`COPY`、`async.to.lds`、`amd_tdm`。

| 来源 | 结果 |
| --- | --- |
| CDNA3 XML | `GLOBAL_LOAD_LDS_*`、`SCRATCH_LOAD_LDS_*`，每个 lane 1、2 或 4 字节，另有 MUBUF 的 `LDS` 位 |
| CDNA4 XML | 同上，增加 `GLOBAL_LOAD_LDS_DWORDX3`、`DWORDX4` |
| CDNA5 XML | `TENSOR_LOAD_TO_LDS`、`TENSOR_STORE_FROM_LDS`、`S_WAIT_TENSORCNT`，前两份都没有 |
| LLVM `AMDGPUDMAOperations.md` | GFX9 DMA 按 lane 从 global 读到 LDS，gfx950 另有 12、16 字节。没有张量描述，也没有从 LDS 写到 global 的形式 |
| CK `core/config.hpp:215-218` | `CK_TILE_ENABLE_TDM_FEATURE` 只在 `__gfx125__` 下为 1 |
| CK `core/arch/amd_buffer_addressing_builtins.hpp:1435-1541` | 用 `buffer_load_dword ... lds` 和 `global_load_lds_dwordx4`，以 `s_waitcnt vmcnt(n)` 等待 |
| 捕获的 kernel | 直读 LDS 的指令出现在 gfx942 的 9 个和 gfx950 的 16 个中，其余先读到 VGPR 再用 `ds_write` |

## 该行给证书的保证

- `cpAsyncBulk`：mbarrier 相位结束后，目的区间的每个字节等于源区间的字节，其他内存不变。
- `tmaLoad`：盒内每个元素为张量中的元素，张量之外为 0。`tmaStore`：盒内元素写入张量，张量之外不写。
- `fenceProxyAsync`：此前的普通访存对拷贝引擎可见。

## AMD 的做法

定理在 [Copy.lean](../../../../lean/AMDGPU/Lowering/Instr/Copy.lean)、[Transfer.lean](../../../../lean/AMDGPU/Lowering/Instr/Transfer.lean) 和 [SpacedMemory.lean](../../../../lean/AMDGPU/Lowering/Instr/SpacedMemory.lean)。

| PTX | AMD | 命题 |
| --- | --- | --- |
| `cpAsyncBulk` | 每个 lane 读、等待、写任意个字 | `CopyWordsExpected`、`CopiesSpacedExpected` |
| `tmaLoad` | 界外的 lane 不读，寄存器保持 0，再由全部 lane 写入 | `BoxWordExpected` |
| `tmaStore` | 界外的 lane 不活跃 | `CopyWordsExpected` |
| `tmaStore` 的 `.add` | 读入后做原子加 | `ReduceWordExpected` |
| 完成时更新 mbarrier | 写入完成后到达 | `DeferredArrivalExpected` |
| `fenceProxyAsync` | `s_waitcnt` | `WarpSyncExpected` |

LDS 内的布局由程序决定，PTX 的 swizzle 不需要对应。

## 尚缺

- 整段拷贝、坐标到地址的算术和界外补零由 `TensorRowExpected` 合成，按字节陈述。完成时的到达由 `TransferArriveExpected` 合成。片段列表为静态，运行时长度须有静态上界。
- `.add` 的整段命题覆盖 32 位整数（`TensorReduceExpected`）、64 位整数和 f64（`WideReduceExpected`）。8、16 位元素和 f16、bf16、f32 由 `SwapLoopExpected` 逐元素给出，尚未与整段合成。
- 多播到其他 CTA 见 [instr-cluster](instr-cluster.md)。
- 直读 LDS 的指令已有机器规则，上述命题经寄存器中转。

## 重查条件

gfx942 或 gfx950 的 kernel 使用张量搬运指令。
