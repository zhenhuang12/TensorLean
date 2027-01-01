# PTX 指令在 AMDGPU 上的对应

本表逐行对照 [coverage.tsv](../coverage.tsv) 的 99 个 `instr` 行。PTX 行为取自 [Syntax.lean](../../../lean/PtxSem/Semantics/Syntax.lean) 和 ThreadStep、WarpStep、CTAStep、GridStep、MBar、Tma、Wgmma、Tcgen05。AMD 依据为 [离线 ISA 资料](../isa/README.md) 中的 CDNA3（gfx942）与 CDNA4（gfx950）手册和 LLVM AMDGPU 文档。预期命题在 [Lowering/Instr](../../../lean/AMDGPU/Lowering/Instr) 的各 `*Spec.lean`，证明在同目录的其余模块。命题 `XYExpected` 的定理名为 `x_y_expected`。

## 状态

| 状态 | 含义 | 行数 |
| --- | --- | --- |
| 已登记 | 命题、证明和设备用例经独立复核，清单为 `pass` | 15 |
| 待用户审批 | 命题经独立复核，与 PTX 的差异见 [exact-values](../differences/exact-values.md)，清单为 `review` | 8 |
| 待复审 | 有命题、证明和设备用例，尚未复核 | 13 |
| 待登记 | 有命题和证明，复核未通过或尚未复核，或依赖[须修正的内存模型](memory-model.md) | 32 |
| 部分 | 有证明，仍缺表中所列子义务 | 8 |
| 替代 | gfx942 和 gfx950 没有对应机制，该行给证书的保证已有用其他指令实现的命题和证明，尚缺的部分列在表中，依据见 [skips](skips) | 14 |
| 无对应 | 没有对应机制，也没有给出全部保证的证明，由用户决定处理方式 | 8 |

登记内容在 [instructions.py](../../../scripts/lint/instructions.py)，清单状态以 `coverage.tsv` 为准。其余行为 `todo`，gfx950 有 77 行，gfx942 有 75 行。`ret` 只在 gfx942 登记，不计入上表。`fbin` 只在 gfx942 为 `review`，gfx950 缺 13 个新版除法序列的设备报告。

## 约定

- PTX 线程对应 wave64 的一个 lane。一个 wave 含两个 32 lane 的 PTX warp，跨 lane 命题按半个 wave 分组，成员为其中的活跃 lane。
- 64 位值占两个连续寄存器，低字在前。16 位寄存器为 VGPR 的低半部，高半部不作规定。谓词为 SGPR 对中的一位。
- `Implements`（[StraightSpec.lean](../../../lean/AMDGPU/Lowering/Instr/StraightSpec.lean)）要求操作数与结果可任意重叠，非活跃 lane 保留结果寄存器和谓词位，除临时寄存器与 `SCC` 外没有其他改动。
- 定义域取 `lean/PtxSem` 的构造子。整数类型允许 `w8` 至 `w128`，`w128` 占四个寄存器，由 `Quad*Expected` 给出。PtxSem 对没有确定位表示的浮点值另有 `laneBin`、`laneShift`、`lanePrmt`、`floatShr`、`floatBfe`、`floatCodeCmp`、`orHalves` 等规则。AMD 寄存器总是持有确定的位，命题按位陈述。
- 浮点命题给出精确结果的一次舍入，保留非正规数，不涉及 NaN 的 payload。PtxSem 按精确值计算，除 `.sat` 外的修饰符属于误差分析。所查 kernel 的 `FP32_DENORM` 为 3。
- AMD 结果按最近偶数舍入并保留非正规数。PTX 的 `.rz`、`.rm`、`.rp` 和 `.ftz` 在 PtxSem 的单步规则中被忽略，PTX 侧只使用双侧误差界，AMD 结果满足这些界。结果不大于或不小于精确值这类单侧性质不成立。
- 访存命题给出发出的操作，以及该操作完成时对任意机器状态的作用。
- `EncodableExpected` 给出编码不接受的操作数（字面常数、第二个 SGPR、奇数起始的寄存器对）移入临时 VGPR 后的同一结果，占六个临时 VGPR。
- 等待周期按 `WaitStates.lean` 的规则检查。直线序列由 `PaddedExpected`、`PaddedSpacedExpected` 插入 `s_nop`，结果不变。除法、清零和分组循环在各自命题中检查。轮询、拷贝、补零和归约序列见 [SpacedMemorySpec.lean](../../../lean/AMDGPU/Lowering/Instr/SpacedMemorySpec.lean)。连续拷贝 16 字节时，`ds_write_b128` 或 `buffer_store_dwordx4` 之后须隔一个周期才能改写其数据寄存器，不隔时检查报错。
- 这些序列说明 PTX 指令的语义可以在 AMD 指令上实现。它们不是 kernel，不计入任何 kernel 的覆盖。

## 访存与地址

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 命题 | 缺少与说明 | 硬件用例 | 状态 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `ld` | 对齐读取 8 至 128 位，窄整数按类型扩展，空间为 global、shared、param、generic | `buffer_load_*`、`global_load_*`、`ds_read_*`、`s_load_*`、`flat_load_*` | 相同 | `LocateExpected`、`LoadWordsExpected`、`LoadNarrowExpected`、`LoadParamExpected`、`LoadConvertedExpected`、`LoadNarrowConvertedExpected`、`ConvertIntegerExpected`、`LoadWordsHandedExpected`、`LoadNarrowHandedExpected`、`AcquireCodeExpected`、`Machine.SampleSharedExpected` | PTX 未定义：地址未对齐、读未写过的内存。generic 地址由 `LocateExpected` 的 `flat` 形式给出，同一条指令的 lane 不能既读 LDS 又读 global。读取其他 workgroup 写入的字节须对方先写回，本方再执行 `buffer_inv sc1` 和 `s_waitcnt` | `global_pair` `global_negative_offset` `buffer_dword` `buffer_x2` `buffer_x4` `ds_b64` `ds_b128` `s_load` `ds_read_u8/i8/u16/i16` `buffer_load_ubyte/sbyte/ushort/sshort` `flat_global` `flat_lds` | 待登记 |
| `ldv` | 一次读取 2 或 4 个元素，按整个向量对齐 | `buffer_load_dwordx2/x4`、`ds_read_b64`、`ds_read_b128` | 相同 | `LoadWordsExpected`、`LoadConvertedExpected`、`LoadNarrowConvertedExpected`、`SplitElementsExpected`、`LoadWordsHandedExpected`、`LoadNarrowHandedExpected`、`AcquireCodeExpected` | PTX 未定义：未按整个向量对齐。generic 地址同 `ld`。其他 workgroup 写入的字节同 `ld` | 同 `ld`，另加 `v_bfe_u32` `v_bfe_i32` | 待登记 |
| `st` | 对齐写入寄存器低位，写 `.param` 为 UB | `buffer_store_*`、`global_store_*`、`ds_write_*` | 相同 | `LocateExpected`、`StoreWordsExpected`、`StoreNarrowExpected`、`StoreConvertedExpected`、`StoreWordsForAllExpected`、`StoreNarrowForAllExpected`、`ReleaseCodeExpected`、`Machine.OneGroupExpected`、`Machine.SampleSharedExpected` | 命题要求各 lane 写入的字节不重叠。generic 地址同 `ld`。只有一个 workgroup 写的字节，派发留下的就是最后写入的值。其他 workgroup 读取前须执行 `buffer_wbl2 sc1` 和 `s_waitcnt` | `buffer_dword` `buffer_x2` `buffer_x4` `ds_b64` `ds_b128` `ds_write_b8` `ds_write_b16` `global_store_byte` `global_store_short` `global_pair` | 待登记 |
| `stv` | 一次写入 2 或 4 个元素 | `buffer_store_dwordx4`、`ds_write_b64`、`ds_write_b128` | 相同 | `JoinElementsExpected`、`StoreConvertedExpected`、`StoreWordsExpected`、`StoreWordsForAllExpected`、`StoreNarrowForAllExpected`、`ReleaseCodeExpected` | 命题要求各 lane 写入的字节不重叠。generic 地址同 `ld`。跨 workgroup 的读取同 `st` | 同 `st`，另加 `v_lshl_or_b32` | 待登记 |
| `stBulk` | 把一段共享内存清零，大小为 8 的倍数 | `ds_write_b64/b128` 写零的循环 | 相同 | `StoreBulkExpected` | 长度寄存器先按 `w8`、`w16` 或 `w32` 取低位，高位可为任意值。PTX 未定义：长度不是 8 的倍数或超过 16777216 | `st_bulk_8` `st_bulk_16` `st_bulk_32`，低位以外填随机值 | 待登记 |
| `cvtaToGlobal` | generic 地址转 global，值不变 | 逐字 `v_mov_b32`。LLVM 规定 global 地址用作 flat 地址时值相同 | 相同 | `MovExpected` | 无 | `s_vmov` | 已登记 |
| `cvtaParam` | 参数地址，值不变 | 同上，kernarg 位于 global 地址空间 | 相同 | `MovExpected` | 无 | `s_vmov` | 已登记 |
| `cvtaShared` | 共享地址加窗口基址 | 高字取 `src_shared_base`，低字为 LDS 偏移 | 相同，操作数 235 | `CvtaSharedExpected` | 命题包含经 `flat` 地址访问所得位置，与 PTX 的 `L.sharedWindow + z` 对应 | `flat_lds` `src_shared_base` | 已登记 |
| `cvtaToShared` | 窗口内的 generic 地址减基址，窗口外为 UB | 低字复制，高字写 0。LLVM 规定 LDS 窗口为 2^32 字节并按 2^32 对齐 | 相同 | `CvtaToSharedExpected` | PTX 未定义：地址在窗口外 | `flat_lds` | 已登记 |
| `atom` | 单步读改写，返回旧值。含 add、inc、dec、min、max、and、or、xor、exch、cas | `ds_add_u32`、`ds_add_f32`、`buffer_atomic_*`、`global_atomic_*`。官方例子为 `gemm_a16w16_atomic.py` 与 `mqa_topk_bf16` | opcode 相同 | `AtomValueExpected`、`AtomRowExpected`、`WideAtomRowExpected`、`WideAtomValueExpected`、`SharedFloatAtomExpected`、`SwapLoopExpected`、`SwapShortExpected`、`SwapHalfSumExpected`、`SwapSumExpected` | 32 位与 64 位整数和 f64 用原子指令。8、16 位整数和 f16、bf16、f32 的 `add` 用 `cmpswap` 循环，各 lane 恰好修改一次。`.b128` 的 `exch`、`cas` 没有 128 位原子指令，见 [差异材料](skips/instr-decisions.md)。PTX 未定义：未对齐 | `atomic_cases` 全部，`wave_swap_global_*` `wave_swap_lds_*` | 部分 |

## 寄存器移动

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 命题 | 缺少与说明 | 硬件用例 | 状态 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `mov` | 复制任意类别的寄存器、常量或符号地址 | 逐字 `v_mov_b32`。谓词用 `s_and_b64`、`s_andn2_b64`、`s_or_b64`，只改活跃 lane 的位 | 相同 | `MovExpected`、`PredicateExpected`、`PredicateConstantExpected` | 无 | `s_vmov` `v_mov_literal` `s_and_b64` `s_andn2_b64` `s_or_b64` | 待登记 |
| `movSReg` | 读取线程、CTA、网格和 cluster 编号 | 启动时的 VGPR0 打包 work-item ID、workgroup ID SGPR、kernarg 隐式参数。lane 编号用 `v_mbcnt_lo/hi_u32_b32` | ABI 相同，cluster 编号仅 gfx1250 | `SpecialRegisterExpected`、`LoadParamExpected`、`ExtentRegisterExpected`、`ClusterRegisterExpected`、`ClusterRankExpected`、`ClusterCountExpected` | `%ntid`、`%nctaid` 取自隐式参数，`ExtentRegisterExpected` 与 dispatch 的取值相连，前提为没有 kernel 写 kernarg 段。14 个 cluster 寄存器由程序给出的分组和 `%ctaid`、`%nctaid` 计算，前提为分组各维大于 0，乘积小于 2^32 | `v_mbcnt` `v_and_b32` `v_bfe_u32` `v_lshrrev_b32` `wave_extent` `wave_cluster_*`，报告的 `launch` 一节 | 待复审 |
| `movSReg64` | 64 位网格标识。其他特殊寄存器作为来源时为错误 | HSA dispatch ID，由 `enable_sgpr_dispatch_id` 提供 | 相同 | `GridNumberExpected` | 命题证明每个活跃 lane 读到本次 dispatch 的 ID，且除 `%gridid` 外的来源都没有代码。[PtxLaunch.lean](../../../tests/amdgpu/PtxLaunch.lean) 证明拒绝的来源与 PTX 语义相同。单步命题不涉及其他启动的 ID。dispatch ID 是 HSA 队列内的包序号，不同队列的 ID 可以相同，要求各次启动不同的证明须另给这一前提 | `dispatch_id`，同一队列的 6 次启动，每个 lane 读到的编号与主机端的包序号比较 | 已登记 |
| `selp` | 按谓词取 `a` 或 `b` | `v_cndmask_b32`，64 位用两条 | 相同 | `SelectExpected`、`SelpExpected`、`SelpWideExpected`、`QuadSelectExpected` | `w8` 与 `w16` 同为寄存器低位的复制 | `v_cmp_gt_i32` `v_cmp_eq_u32`（结果由 `v_cndmask_b32` 取出）`value_quad_selp` | 待登记 |
| `pack` | 两个半部合成一个寄存器 | `b32` 用 `v_and`、`v_lshlrev`、`v_or`，更宽用 `v_mov_b32` | 相同 | `PackExpected`、`MovExpected` | 无 | `v_and_b32` `v_lshlrev_b32` `v_or_b32` | 待登记 |
| `unpack` | 拆出两个半部，可丢弃一个 | `b32` 用 `v_and`、`v_lshrrev`，更宽用 `v_mov_b32` | 相同 | `UnpackExpected`、`MovExpected` | 无 | `v_and_b32` `v_lshrrev_b32` | 待登记 |
| `brev` | 32 或 64 位按位倒序 | `v_bfrev_b32`，64 位再交换两字 | 相同 | `BrevExpected`、`BrevWideExpected`、`NarrowCodeExpected`、`NarrowValueExpected`、`QuadReverseExpected` | PTX 类型 `b32`、`b64` 和 `w128` 有整行命题。解析器对本行只接受 32 与 64 位，8 与 16 位没有整行命题 | `v_bfrev` `value_quad_brev` | 待登记 |

## 整数

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 命题 | 缺少与说明 | 硬件用例 | 状态 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `ibin` | add、sub、mul.lo、mul.hi、div、rem、min、max、max.relu、and、or、xor，宽度 8 至 128，回绕。除零与 `MIN / -1` 为 UB | `v_add_u32`、`v_sub_u32`、`v_mul_lo_u32`、`v_mul_hi_*`、`v_min_*`、`v_max_*`、`v_and`、`v_or`、`v_xor`。除法无单条指令，LLVM 展开为浮点倒数加校正 | 相同 | `BinaryExpected`、`DivideExpected`、`NarrowCodeExpected`、`NarrowValueExpected`、`NarrowBinaryExpected`、`QuadPlainExpected`、`QuadSignFreeExpected`、`QuadChoiceExpected`、`QuadHighExpected` | 8 与 16 位的十种运算由 `NarrowBinaryExpected` 给出整段序列，含 `mul.hi`。PTX 对除数为零和 `MIN / -1` 未定义。AMD 命题按位陈述。PtxSem 对没有编码的精确浮点数另有规则，[PtxBits.lean](../../../tests/amdgpu/PtxBits.lean) 的 `ibin_codes` 对全部整数类型证明：AMD 的编码与精确数有相同的符号和指数字段、尾数不为 0 时，PTX 整步的结果就是对编码做同一整数运算的结果，`ibin_agrees` 把它接到左列 16、32、64 位的命题。其余编码见 [exact-values](../differences/exact-values.md) | `v_add_u32` `v_sub_u32` `v_mul_lo_u32` `v_mul_hi_*` `v_min_*` `v_max_*` `v_and_b32` `v_or_b32` `v_xor_b32` `v_addc_co_u32` `v_subb_co_u32` `value_quad_add` `value_quad_sub` `value_quad_mullo` `value_quad_mulhi_*` `value_quad_min_*` `value_quad_max_*` `value_quad_maxrelu_*` `value_narrow_*` `divide_*` | 待登记 |
| `iun` | neg、abs、not，`abs` 的最小值为自身 | `v_sub_u32` 从 0 减，`v_max_i32` 与其相反数，`v_not_b32` | 相同 | `UnaryExpected`、`NarrowCodeExpected`、`NarrowValueExpected`、`QuadUnaryExpected` | PTX 类型 `w8` 至 `w128` 均有命题 | `v_not_b32` `v_sub_u32` `v_max_i32` `v_subb_co_u32`。窄类型另加 `v_bfe_u32` `v_bfe_i32` `value_quad_neg` `value_quad_abs_*` | 已登记 |
| `shl` | 位移量不小于宽度时为 0 | `v_lshlrev_b32` 只用低 5 位，`v_lshlrev_b64` 只用低 6 位，需比较并选择 | 相同 | `ShiftLeftExpected`、`NarrowCodeExpected`、`NarrowValueExpected`、`QuadShiftExpected` | PtxSem 对无位表示的浮点值另有规则，AMD 命题按位陈述 | `v_lshlrev_b32` `v_lshlrev_b64` `v_lshlrev_b64_small` `v_cmp_lt_u32`。窄类型另加 `v_bfe_u32` `v_bfe_i32` `value_quad_shl` | 待登记 |
| `shr` | 逻辑右移超宽为 0，算术右移超宽为符号 | `v_lshrrev_b32`、`v_ashrrev_i32`、`v_lshrrev_b64`、`v_ashrrev_i64`，算术移位先用 `v_min_u32` 限制位移量 | 相同 | `ShiftRightExpected`、`NarrowCodeExpected`、`NarrowValueExpected`、`QuadShiftExpected` | AMD 命题按位陈述。PtxSem 对没有编码的精确浮点数另有规则，[PtxBits.lean](../../../tests/amdgpu/PtxBits.lean) 的 `shr_codes` 对全部整数类型证明：AMD 的编码与精确数有相同的符号和指数字段、尾数不为 0 时，PTX 整步的结果就是对编码做同一整数运算的结果，`shr_agrees` 把它接到左列 16、32、64 位的命题。其余编码见 [exact-values](../differences/exact-values.md) | `v_lshrrev_b32` `v_ashrrev_i32` `v_lshrrev_b64` `v_ashrrev_i64` `v_min_u32`。窄类型另加 `v_bfe_u32` `v_bfe_i32` `value_quad_shr_*` | 待登记 |
| `bfe` | 位置与长度各取低 8 位，字段在顶部截断 | `v_bfe_u32`、`v_bfe_i32`。位置与长度只取低 5 位，长度 32 得 0 | 相同 | `FieldExtractExpected`、`NarrowCodeExpected`、`NarrowValueExpected`、`QuadFieldExpected` | AMD 命题按位陈述。PtxSem 对没有编码的精确浮点数另有规则，[PtxBits.lean](../../../tests/amdgpu/PtxBits.lean) 的 `bfe_codes` 对全部整数类型证明：AMD 的编码与精确数有相同的符号和指数字段、尾数不为 0 时，PTX 整步的结果就是对编码做同一整数运算的结果，`bfe_agrees` 把它接到左列 16、32、64 位的命题。其余编码见 [exact-values](../differences/exact-values.md) | `v_lshrrev_b64` `v_ashrrev_i64` `v_lshlrev_b64` `v_min_u32` `v_sub_u32`。窄类型另加 `v_bfe_u32` `v_bfe_i32` `value_quad_bfe_*` | 待登记 |
| `bfi` | 把字段插入 `b` | 全 1 逻辑右移得到掩码，左移到位，再用 `v_bfi_b32` 选择。单条 `v_bfm_b32` 只取长度的低 5 位 | 相同 | `FieldInsertExpected`、`NarrowCodeExpected`、`NarrowValueExpected`、`QuadFieldExpected` | PTX 类型 `b32`、`b64` 和 `w128` 有整行命题。解析器对本行只接受 32 与 64 位，8 与 16 位没有整行命题 | `v_bfi_b32` `v_lshrrev_b32` `v_lshlrev_b32` `v_lshrrev_b64` `v_lshlrev_b64`。窄类型另加 `v_bfe_u32` `v_bfe_i32` `value_quad_bfi` | 待登记 |
| `popc` | 置位数 | `v_bcnt_u32_b32`，64 位累加两次 | 相同 | `PopulationExpected`、`NarrowCodeExpected`、`NarrowValueExpected`、`QuadCountExpected` | PTX 类型 `w8` 至 `w128` 均有命题 | `v_bcnt_u32_b32`。窄类型另加 `v_bfe_u32` `v_bfe_i32`。`value_quad_popc` | 已登记 |
| `clz` | 前导零数，输入 0 得宽度 | `v_ffbh_u32` 对 0 返回 -1，再与 32 取无符号最小 | 相同 | `CountZerosExpected`、`NarrowCodeExpected`、`NarrowValueExpected`、`QuadCountExpected` | PTX 类型 `b32`、`b64` 和 `w128` 有整行命题。解析器对本行只接受 32 与 64 位，8 与 16 位没有整行命题 | `v_ffbh_u32` `v_ffbh_u32_small` `v_min_u32`。窄类型另加 `v_bfe_u32` `v_bfe_i32` `value_quad_clz` | 待登记 |
| `bfind` | 最高非符号位，无则 -1 | `v_ffbh_u32`、`v_ffbh_i32` 即 `.shiftamt` 形式，另一形式用 31 减 | 相同 | `FindBitExpected`、`NarrowCodeExpected`、`NarrowValueExpected`、`QuadCountExpected` | PTX 类型 `b32`、`b64` 和 `w128` 有整行命题。解析器对本行只接受 32 与 64 位，8 与 16 位没有整行命题 | `v_ffbh_u32` `v_ashrrev_i32` `v_xor_b32`。窄类型另加 `v_bfe_u32` `v_bfe_i32` `value_quad_bfind_*` `value_quad_shiftamt_*` | 待登记 |
| `mulWide` | 完整乘积，宽度加倍 | `v_mul_lo_u32` 与 `v_mul_hi_*`，或 `v_mad_u64_u32`、`v_mad_i64_i32` | 相同 | `MulWideExpected`、`NarrowCodeExpected`、`NarrowProductExpected`、`QuadSignFreeExpected` | `w128` 的结果寄存器仍为 128 位，取乘积低位。PtxSem 对 `w64` 报错 | `v_mul_lo_u32` `v_mul_hi_u32` `v_mul_hi_i32`。窄类型另加 `v_bfe_u32` `v_bfe_i32` `value_quad_mullo` | 待登记 |
| `madLo` | `a * b + c` 回绕 | `v_mul_lo_u32` 加 `v_add_u32` | 相同 | `MadLowExpected`、`NarrowCodeExpected`、`NarrowValueExpected`、`QuadMadExpected` | PTX 类型 `w8` 至 `w128` 均有命题 | `v_mul_lo_u32` `v_mul_hi_u32` `v_add3_u32` `v_addc_co_u32`。窄类型另加 `v_bfe_u32` `v_bfe_i32` `value_quad_mad` | 已登记 |
| `madWide` | 完整乘积加宽 `c` | 证明的序列用 `v_mul_lo_u32`、`v_mul_hi_*` 和进位加。`v_mad_u64_u32`、`v_mad_i64_i32` 也可一条完成 | 相同 | `MadWideExpected`、`NarrowCodeExpected`、`NarrowProductExpected`、`QuadMadExpected` | `w128` 取低 128 位。PtxSem 对 `w64` 报错 | `v_mul_lo_u32` `v_mul_hi_*` `v_addc_co_u32`。窄类型另加 `v_bfe_u32` `v_bfe_i32` `value_quad_mad` | 待登记 |
| `addc` | 带进位或借位的加减 | `v_add_co_u32`、`v_addc_co_u32`、`v_sub_co_u32`、`v_subb_co_u32`，标志位于 SGPR 对 | 相同 | `AddCarryExpected`、`NarrowCodeExpected`、`NarrowValueExpected`、`QuadCarryExpected` | PTX 类型 `b32`、`b64` 和 `w128` 有整行命题。解析器对本行只接受 32 与 64 位，8 与 16 位没有整行命题 | `v_add_co_u32_exec` `v_addc_co_u32` `v_subb_co_u32`。窄类型另加 `v_bfe_u32` `v_bfe_i32` `value_quad_carry_*` | 待登记 |
| `lop3` | 三输入真值表 | 七条 `v_bfi_b32` 按三个输入逐级选择。gfx950 也可用 `v_bitop3_b32` | 证明的序列相同。`v_bitop3_b32` 仅 gfx950 | `TableExpected` | 无 | `v_bfi_b32` | 已登记 |
| `prmt` | 从 `b:a` 选字节，选择子第 3 位复制该字节的符号 | `v_perm_b32`。选择子 8 至 11 只复制第 1、3、5、7 字节的符号，且高字在第一操作数 | 相同 | `PermuteBytesExpected` | PtxSem 对无位表示的浮点值另有规则，AMD 命题按位陈述 | `v_perm_b32` `v_perm_b32_codes` | 待登记 |
| `addx2` | 两个 16 位半部各自回绕加减 | `v_pk_add_u16`、`v_pk_sub_u16` | 相同 | `HalfSumsExpected` | 无 | `v_pk_add_u16` `v_pk_sub_u16` | 已登记 |
| `shf` | 漏斗移位，分 wrap 与 clamp | `v_alignbit_b32`，左移改用相反的位移量 | 相同 | `FunnelShiftExpected` | 无 | `v_alignbit_b32` `v_alignbit_b32_small` | 已登记 |

## 比较与谓词

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 命题 | 缺少与说明 | 硬件用例 | 状态 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `setp` | 有符号与无符号整数比较 | `v_cmp_{lt,eq,le,gt,ne,ge}_{i32,u32}` | 相同 | `SetPredicateExpected`、`NarrowCodeExpected`、`NarrowValueExpected`、`QuadPredicateExpected` | AMD 命题按位陈述。PtxSem 对没有编码的精确浮点数另有规则，[PtxBits.lean](../../../tests/amdgpu/PtxBits.lean) 的 `setp_codes` 对全部整数类型证明：AMD 的编码与精确数有相同的符号和指数字段、尾数不为 0 时，PTX 整步的结果就是对编码做同一整数运算的结果，`setp_agrees` 把它接到左列 16、32、64 位的命题。其余编码见 [exact-values](../differences/exact-values.md) | `v_cmp_*_i32` `v_cmp_*_u32` `s_and_b64` `s_or_b64` `s_xor_b64` `s_andn2_b64`。窄类型另加 `v_bfe_u32` `v_bfe_i32` `value_quad_setp_*` | 待登记 |
| `fsetp` | 有序与无序浮点比较，可输出相反谓词，打包类型分别比较 | `v_cmp_{lt,eq,...}_f32`、`v_cmp_n*_f32`、`v_cmp_o_f32`、`v_cmp_u_f32` | 相同 | `FloatPredicateExpected`、`CompareHalfExpected`、`HalfPredicateExpected`、`DoublePredicateExpected`、`PairPredicateExpected`、`ExactValueExpected` | 七种类型均有命题。`.ftz` 不影响 PtxSem 的结果。[PtxFloat.lean](../../../tests/amdgpu/PtxFloat.lean) 的 `setp_step` 和 `setp_bits` 证明相同的寄存器位给出相同的谓词，含 NaN 操作数。`setp_registers` 给出谓词寄存器的对应：省略 `q` 时只写 `p`，两者同名时保留 `q` 的结果，与 PTX 的写入顺序相同。格式不能表示的结果与 PTX 不同，见 [exact-values](../differences/exact-values.md) | `v_cmp_gt_f32` `v_cmp_eq_f32` `v_cmp_o_f32` `v_cmp_u_f32` `v_cvt_f32_f16` `value_setp_*` | 待用户审批 |
| `pbin` | 谓词 and、or、xor | `s_and_b64`、`s_or_b64`、`s_xor_b64` | 相同 | `PredicateExpected` | 无 | `s_and_b64` `s_or_b64` `s_xor_b64` `s_andn2_b64` | 已登记 |
| `pnot` | 谓词取反 | 由 `s_xor_b64` 对全体活跃 lane 取反，再合并到结果 | 相同 | `PredicateExpected` | 无 | `s_xor_b64` `s_andn2_b64` | 已登记 |

## 浮点

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 命题 | 缺少与说明 | 硬件用例 | 状态 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `fbin` | add、sub、mul、div、min、max、min.xorsign.abs，类型含 f16、bf16、f64 和打包形式 | `v_add_f32`、`v_mul_f32`、`v_sub_f32`、`v_min_f32`、`v_max_f32`、`v_add_f64`、`v_mul_f64`。f16、bf16、f32 和 f64 的除法用 `divideExact`：倒数初值由整数运算、`v_add_f64` 和 `v_fma_f64` 求得，再由 `v_fma_f64` 求商和精确余数并舍入一次。`v_div_scale/fmas/fixup` 只用于另外的组件命题 | gfx950 另有 bf16 转换指令，两者都没有 bf16 加法 | `FloatBinaryExpected`、`FloatSaturateExpected`、`FloatClampExpected`、`ElementArithmeticExpected`（f64）、`PairArithmeticExpected`、`OnceRowExpected`、`PackedOnceExpected`、`PairDivideExpected`、`ExactQuotientExpected`、`ExactDivideExpected`、`HalfExtremeExpected`、`DoubleExtremeExpected`、`PairOpExpected`、`PairExtremeExpected`（f32x2 的 min、max、min.xorsign.abs）、`SmallerMagnitudeExpected`、`SmallerHalfExpected`、`SmallerDoubleExpected`、`IdealWordExpected`、`IdealDoubleExpected`、`IdealPairExpected`、`IdealShortExpected`、`IdealPackedExpected`、`RoundedHeldExpected`、`ExactValueExpected` | 各类型的 add、sub、mul、div 都等于精确结果的一次舍入，含非正规结果。add、sub、mul 可带 `.sat`，先钳制再舍入。f16、bf16 及 f32 的 `div` 经 f64 求和，用余项确定精确值在哪一侧，再以奇舍入收窄。`div` 的倒数初值由 `v_add_f64`、`v_fma_f64` 求得（`reciprocalStart`），不用 `v_rcp_f64`，因此没有设备精度的前提。[PtxFloat.lean](../../../tests/amdgpu/PtxFloat.lean) 的 `bin_step` 给出 PTX 语义的结果，`division_place`、`once_word_result`、`double_extreme_result`、`half_extreme_result`、`smaller_result` 和 `Ideal*Expected` 证明 AMD 的结果是它的一次舍入，可表示时相等。解析器不接受 `div`、`min`、`max` 的 `.sat`。NaN 和除以零在 PTX 中未定义。格式不能表示的结果与 PTX 不同，见 [exact-values](../differences/exact-values.md) | `v_add_f32` `v_sub_f32` `v_mul_f32` `v_min_f32` `v_max_f32` `v_add_f32_e64_clamp` `v_mul_f32_e64_clamp` `v_min_f32_e64_clamp` `v_max_f32_e64_clamp` `value_{add,sub,mul,div,min,max,minabs}_*` | 待用户审批 |
| `ffma` | 单次舍入的 `a * b + c` | `v_fma_f32`、`v_pk_fma_f32`、`v_fma_f64`。f16、bf16 用 `v_fma_f64` 与奇舍入 | 相同 | `FloatFmaExpected`、`FloatSaturateExpected`、`FloatClampExpected`、`ElementArithmeticExpected`（f64）、`PairArithmeticExpected`、`OnceRowExpected`、`PackedOnceExpected`、`IdealWordExpected`（f32）、`IdealDoubleExpected`（f64）、`IdealPairExpected`（f32x2）、`IdealShortExpected`（f16、bf16）、`IdealPackedExpected`（f16x2、bf16x2）、`RoundedHeldExpected`、`ExactValueExpected` | `Ideal*` 命题说明寄存器结果是数轴上精确结果的一次舍入，`.sat` 先钳制精确结果。精确结果可表示时两者相等。操作数为 NaN、0 乘无穷、异号无穷相加时没有精确结果，普通形式得到 NaN，`.sat` 不作结论。[PtxFloat.lean](../../../tests/amdgpu/PtxFloat.lean) 的 `fma_step`、`operand_bits` 证明该精确结果就是 PTX 语义的结果，没有精确结果时 PTX 语义报错。命题针对一条指令，多步累计的舍入误差属于误差分析。格式不能表示的结果与 PTX 不同，见 [exact-values](../differences/exact-values.md) | `v_fma_f32` `v_fma_f32_normal` `value_fma_*` | 待用户审批 |
| `ffmaMix` | `a`、`b` 为 f16 或 bf16，`c` 为 f32 | f16 和 bf16 先转换再 `v_fma_f32` | bf16 转 f32 在 gfx950 有 `v_cvt_f32_bf16`，gfx942 用左移 16 位 | `FloatFmaMixExpected`、`FmaHalfExpected`、`FloatClampExpected`、`FloatSaturateExpected`、`IdealMixedExpected`、`RoundedHeldExpected`、`ExactValueExpected` | 解析器只接受 f32 结果，单次舍入。`IdealMixedExpected` 与 `PtxFloat.lean` 的 `mixed_step` 把结果与 PTX 语义的精确结果相连。`MixedFmaExpected` 的 16 位结果经过多次舍入，只有 PtxSem 的构造子可达，没有登记。PTX 解析器接受的形式为乘数同为 f16 或 bf16、加数和结果为 f32，可带 `.sat`。序列为转换后接 `v_fma_f32`，没有使用 `v_mad_mix_f32`。格式不能表示的结果与 PTX 不同，见 [exact-values](../differences/exact-values.md) | `v_lshlrev_b32` `v_cvt_f32_f16` `v_fma_f32` | 待用户审批 |
| `fun1` | neg、abs、ex2、lg2、rcp、sqrt、rsqrt、tanh | 符号位运算，`v_exp_f32`、`v_log_f32`、`v_rcp_f32`、`v_sqrt_f32`、`v_rsq_f32`。tanh 无指令，由数学库展开 | opcode 相同 | `FloatSignExpected`、`FloatApproxExpected`、`HalfSignExpected`、`DoubleSignExpected`、`UnaryElementExpected`、`PackedUnaryExpected`、`PairOpExpected`、`MathElementExpected`、`PackedMathExpected`、`PairMathExpected`、`MathNearExpected`、`DoubleRootExpected`、`ReciprocalDoubleExpected` | `MathNearExpected` 给出 `exp`、`log2`、`log`、`sqrt`、`rsqrt`、`tanh` 在 f32、f16、bf16 及打包形式上的误差，含非正规数、零和无穷，`exp` 限操作数不大于 88。前提为 `Approximate`、`ApproximateRoot`。缺 f64 的 `ex2`、`lg2`、`tanh`、`exp`、`log`。f64 的 `sqrt`、`rsqrt` 只有 2^29 ULP 的界 | `v_exp_f32` `v_log_f32` `v_rcp_f32` `v_and_b32` `v_xor_b32` `v_sqrt_f32` `v_rsq_f32` `value_unary_*` `value_math_*` `value_root_*` `value_reciprocal_*` | 部分 |
| `fmax3` | 三者最大值 | `v_max3_f32`，`.NaN` 形式用 `v_maximum3_f32` | `v_maximum3_f32` 仅 gfx950 | `FloatMax3Expected`、`DoubleMax3Expected`、`HalfMax3Expected`、`PairMax3Expected`、`ExactValueExpected` | 七种类型均有命题，操作数与结果可重叠。PTX 解析器只接受 f32。PtxSem 对 NaN 操作数未定义，命题不限制其结果，`v_maximum3_f32` 没有命题。格式不能表示的结果与 PTX 不同，见 [exact-values](../differences/exact-values.md) | `v_max3_f32` `value_max3_*` | 待用户审批 |
| `cvt` | 整数、浮点互转，四种整数舍入，饱和，窄类型扩展 | `v_cvt_*`、`v_rndne_f32`、`v_trunc_f32`、`v_floor_f32`、`v_ceil_f32`、SDWA 或 `v_bfe_*` | bf16 与 f32 互转仅 gfx950 有专用指令 | `ConvertIntegerExpected`、`FloatIntegralExpected`、`FloatToIntegerExpected`、`IntegerToFloatExpected`、`FloatWidenBf16Expected`、`RoundBf16Expected`、`WidenHalfExpected`、`NarrowHalfExpected`、`FloatClampExpected`、`UnaryElementExpected`、`PackedUnaryExpected`、`ToIntegerExpected`、`ConvertByteExpected`、`DoubleConvertExpected`、`ConvertFloatExpected`、`ConvertToDoubleExpected`、`FromDoubleExpected`、`FromShortExpected`、`FromWideExpected`、`DoubleToShortExpected`、`ElementToWideExpected`、`DoubleIntegralExpected`、`DoubleToWordExpected`、`DoubleToPairExpected`、`WordToDoubleExpected`、`PairToDoubleExpected`、`NarrowOnceExpected`、`ConvertSatExpected`、`FromQuadExpected`、`ToQuadExpected`、`ConvertCellExpected`、`ExactValueExpected` | 左列命题都只舍入一次，含 `w128` 整数。32 位整数转 bf16 用 `FromShortExpected`。`FromIntegerExpected` 先经 binary32，限于 f32 和 f16，不作为本行依据：对 bf16 它会舍入两次，例如 `0x80800001` 得 `0x80000000`，一次舍入为 `0x81000000`。128 位整数转浮点先移到最高位并保留粘滞位，浮点转 128 位整数在 binary64 中逐字取商和余数，两者都精确。PtxSem 对整数间 `.sat` 和到打包类型的转换报错。[PtxFloat.lean](../../../tests/amdgpu/PtxFloat.lean) 的 `convert_float_step`、`convert_integer_step`、`from_integer_step`、`integer_step` 给出 PTX 语义的精确结果，`convert_float_result`、`convert_integer_result`、`convert_word_result`、`convert_short_result`、`from_integer_result`、`from_number_result` 证明寄存器为该结果的一次舍入，整数结果相等。整数之间的转换由 `ConvertCellExpected` 用一次执行给出，覆盖 8 至 128 位的全部组合和更宽的寄存器。`convert_cell_step`、`convert_cell_bits`、`convert_keeps_number`、`convert_keeps_low`、`convert_refused` 证明它与 PTX 语义相同，含拒绝的组合。`cell_*` 序列尚未在设备上运行。格式不能表示的结果与 PTX 不同，见 [exact-values](../differences/exact-values.md) | `v_bfe_i32` `v_and_b32` `v_ashrrev_i32` `v_add3_u32` `v_cmp_u_f32` `v_cvt_i32_f32` `v_cvt_u32_f32` `v_cvt_f32_i32` `v_cvt_f32_u32` `v_rndne_f32` `v_trunc_f32` `v_floor_f32` `v_ceil_f32` `v_cvt_f16_f32` `v_cvt_f32_f16` `value_unary_{copy,rni,rzi,rmi,rpi}_*` `value_integer_*` `value_byte_*` `value_once_*` `value_integral_*` `value_sat_*` | 待登记 |
| `cvtPack` | 两个 f32 转为打包 f16 或 bf16，`a` 在高半部 | gfx950 用 `v_cvt_pk_f16_f32`、`v_cvt_pk_bf16_f32`。AMD 的第一操作数在低半部，需交换 | gfx942 没有这两条转换指令。bf16 用整数舍入，与 gfx950 结果相同。f16 用两次 `v_cvt_f16_f32` 加打包 | `FloatPackBf16Expected`（gfx950）、`RoundBf16Expected`、`PackHalfExpected`（两个目标）、`PackWordsExpected`（f32x2）、`ExactValueExpected` | f16x2、bf16x2、f32x2 均有命题。NaN 映射到 NaN，不规定位。[PtxFloat.lean](../../../tests/amdgpu/PtxFloat.lean) 的 `pack_step`、`pack_half_result`、`pack_bf16_result` 证明两个半部是 PTX 精确结果的一次舍入。格式不能表示的结果与 PTX 不同，见 [exact-values](../differences/exact-values.md) | `v_cvt_pk_bf16`（gfx950） `v_add3_u32` `v_lshrrev_b32` `v_lshl_or_b32` `v_cmp_u_f32` `v_cvt_f16_f32` | 待用户审批 |
| `cvtFromF8x2` | 两个 fp8 转 f16 | `v_cvt_f32_fp8`、`v_cvt_f32_bf8`、`v_cvt_pk_f32_*`，再转 f16 | 编码不同。gfx942 为 FNUZ，gfx950 为 OCP。gfx950 另有 `v_cvt_scalef32_f16_*` | `UnpackBytesExpected`（e4m3）、`UnpackShortFloatsExpected`（e5m2）、`UnpackOcpExpected`、`ExactValueExpected` | 两个目标都从 PTX 的 OCP 编码得到 f16。gfx942 的指令解码 FNUZ，因此改为把字段移入 f16 编码再乘 256。e5m2 用整数移位。[PtxFloat.lean](../../../tests/amdgpu/PtxFloat.lean) 的 `byte_bits` 和 `unpack_step` 证明每个字节在 PTX 语义中是同一个数，NaN 在 PTX 语义中为错误。格式不能表示的结果与 PTX 不同，见 [exact-values](../differences/exact-values.md) | `fp8_hardware.py` `value_unpackbytes` `value_unpackbytes_e5m2` `value_ocpunpack*` | 待用户审批 |
| `cvtToF8x2` | 两个 f32 转 fp8，饱和到最大有限值，`a` 在高字节 | `v_cvt_pk_fp8_f32`、`v_cvt_pk_bf8_f32`，饱和由模式位或前置 clamp 控制 | 同上，且饱和行为需按架构核对 | `PackBytesExpected`（e4m3）、`PackOcpExpected`、`ExactValueExpected` | 两个目标都得到 PTX 的 OCP 编码，饱和到最大有限值。gfx942 先把操作数减半，再用 FNUZ 指令，两种格式的指数偏置相差 1。[PtxFloat.lean](../../../tests/amdgpu/PtxFloat.lean) 的 `saturate_step`、`saturate_result` 证明每个字节是钳制后的 PTX 结果的一次舍入。寄存器的高 16 位不变。gfx942 的零不带符号。格式不能表示的结果与 PTX 不同，见 [exact-values](../differences/exact-values.md) | `fp8_hardware.py` `value_packbytes` `value_ocppack*` | 待用户审批 |

## 跨 lane 与同步

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 命题 | 缺少与说明 | 硬件用例 | 状态 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `bar` | 16 个命名 barrier，可只到达，可指定线程数，已退出的 warp 不计入 | 整个 workgroup 用 `s_barrier`，之前用 `s_waitcnt`。LLVM 文档说明 GFX6 至 GFX11 只有一个 barrier 对象，到达与等待不可分开。官方 OPUS 流水线按 wave 编号多执行一次 `s_barrier` 来错开两组 wave | 相同。命名 barrier 自 gfx1250 起 | `BarRowExpected`、`BarRowEndsExpected`、`NamedBarrierExpected`、`NamedArrivalsExpected`、`RoundTotalExpected`、`HistoryExpected`、`CountTotalExpected`、`CountRowExpected`、`CountRunEndsExpected`、`WarpBarrierExpected`、`BarrierLevelsExpected`、`NumberedRunExpected`、`SharedWaveExpected`、`NumberedRunEndsExpected`、`FoundLaterExpected`、`OneWriterExpected`、`BarrierHandOffExpected` | 不带编号的形式由 `BarRowExpected` 给出整行，含已退出的 wave。带线程数的编号形式用 LDS 中的到达计数，`CountRowExpected` 是整行，到达次数由运行导出（`CountTotalExpected`），各轮线程数不同时每个（编号，线程数）对用一个字（`HistoryExpected`）。不带线程数的编号形式每个 warp 用一个字，`NumberedRunExpected` 对整个执行给出 PTX 的 barrier 状态序列：只在 warp 执行到达代码时到达，只在执行退出代码时退出，每轮结束时所有 warp 都已到达或退出，所在轮次结束后才离开，公平执行下轮次结束后一定离开。多个编号可同时使用，其他内存不受限制。`SharedWaveExpected` 是一个 wave 含两个 warp 的情形。`BarrierHandOffExpected` 说明轮次结束后，同组的载入读到各 warp 到达前写入 LDS 和 global 的字节。三个 `Ends` 命题和 `OneWriterExpected` 给出满足前提的执行，前三个都会结束。被整行命题包含的 `BarrierExpected`、`CountBarrierExpected`、`RoundArriveExpected`、`RoundBaseExpected`、`RoundWaitExpected`、`ArriveCodeExpected`、`WaitCodeExpected`、`LeaveCodeExpected`、`NumberedBarrierExpected`、`FairReachesExpected`、`FairLoopExpected` 不再登记。差异见 [barrier-shared-wave](../differences/barrier-shared-wave.md)、[barrier-late-wait](../differences/barrier-late-wait.md) | 报告的 `waves.barrier`（`isa_waves.py`），`counted_rounds` `numbered_rounds` `numbered_repeats` `numbered_shared_wave` `numbered_mutants`。后三项缺 gfx950 | 待复审 |
| `warpSync` | 掩码内未退出的 lane 会合，此前的访存对成员可见 | lane 共用一个 PC，再加 `s_waitcnt vmcnt(0) lgkmcnt(0)` | 相同 | `WarpSyncExpected`、`RendezvousExpected`、`VerdictExpected`、`GroupMembersExpected`、`SitesExpected`、`DivergeExpected` | `RendezvousExpected` 由各 lane 的等待、忙碌和退出状态导出成员，未到齐或掩码非法时不放行，具体程序的见证和设备用例尚缺。 命题 `SitesExpected` 覆盖在不同指令处等待的 lane，前提是 wave 已把它们带到汇合处（`DivergeExpected`）。若某 lane 要等另一 lane 在本次汇合之后才到达，须在那里再汇合一次。PTX 未定义：执行指令的 lane 不在自己的 mask 中。`warpSync` 没有操作数和结果，到达汇合处并完成等待即为该行 | `wave_warp_sync` | 待复审 |
| `shfl` | idx、bfly、up、down 四种模式，范围检查谓词，越界时取自身 | 证明的序列用 `v_readlane_b32` 逐个读取 64 个 lane，适用任意下标。固定模式的官方 kernel 用 DPP、`v_permlane32_swap_b32` 或 `ds_bpermute_b32` | `v_permlane16/32_swap_b32` 仅 gfx950 | `ShuffleRowExpected`、`ShuffleGroupsExpected`、`GroupLoopExpected`、`SiteShuffleExpected` | 命题 `SitesExpected` 覆盖在不同指令处等待的 lane，前提是 wave 已把它们带到汇合处（`DivergeExpected`）。若某 lane 要等另一 lane 在本次汇合之后才到达，须在那里再汇合一次。PTX 未定义：执行指令的 lane 不在自己的 mask 中，源 lane 不参与 | `shfl_*` `site_shfl_*` | 待登记 |
| `elect` | 在掩码内选一个 lane，各 lane 得到其编号 | 取本 warp 的 `EXEC` 字，`v_bfrev_b32` 后 `v_ffbh_u32` 得最低活跃 lane，再与 `v_mbcnt` 比较 | 相同 | `ElectRowExpected`、`ElectGroupsExpected`、`GroupLoopExpected`、`SiteElectExpected` | 命题 `SitesExpected` 覆盖在不同指令处等待的 lane，前提是 wave 已把它们带到汇合处（`DivergeExpected`）。若某 lane 要等另一 lane 在本次汇合之后才到达，须在那里再汇合一次。PTX 未定义：执行指令的 lane 不在自己的 mask 中 | `elect` `site_elect` | 待登记 |
| `vote` | 成员谓词的全部、任一、一致 | 取本 warp 的谓词字和 `EXEC` 字，用 `v_cmp_eq_u32`、`v_cmp_ne_u32` 比较 | 相同 | `VoteRowExpected`、`VoteGroupsExpected`、`GroupLoopExpected`、`SiteVoteExpected` | 命题 `SitesExpected` 覆盖在不同指令处等待的 lane，前提是 wave 已把它们带到汇合处（`DivergeExpected`）。若某 lane 要等另一 lane 在本次汇合之后才到达，须在那里再汇合一次。PTX 未定义：执行指令的 lane 不在自己的 mask 中 | `vote_*` `site_vote_*` | 待登记 |
| `ballot` | 每个成员一位，不参与者为 0 | `s_and_b64` 与 `EXEC`，再按 lane 所在的半个 wave 选低字或高字 | 相同 | `BallotRowExpected`、`BallotGroupsExpected`、`GroupLoopExpected`、`SiteBallotExpected` | 命题 `SitesExpected` 覆盖在不同指令处等待的 lane，前提是 wave 已把它们带到汇合处（`DivergeExpected`）。若某 lane 要等另一 lane 在本次汇合之后才到达，须在那里再汇合一次。PTX 未定义：执行指令的 lane 不在自己的 mask 中 | `ballot` `site_ballot` | 待登记 |
| `redux` | 成员的 add、min、max、and、or、xor，f32 的 min、max | 证明的序列用 `v_writelane_b32` 填单位元，再用 `v_readlane_b32` 逐个合并。官方 kernel 用 DPP 归约 | 跨行交换仅 gfx950 有 | `ReduceRowsExpected`、`ReduceFloatRowsExpected`、`ReduceGroupsExpected`、`GroupLoopExpected`、`ReduceFloatGroupsExpected`、`SiteReduceExpected`、`SiteReduceFloatExpected`、`ReduxEverywhereExpected`、`ReduxFloatEverywhereExpected`、`ExactValueExpected` | `ReduxExpected` 和 `ReduxFloatExpected` 覆盖整行，从等待开始，经 `RendezvousExpected` 的门，到各处取得结果。PTX 放行所有等待的 lane 时才执行归约，否则 wave 转到 `hold`，操作数不变，编译器决定 `hold` 处的代码。一组含 NaN 时其他组的结果仍成立。前提是寄存器反映各 lane 的状态（`Shows`），操作数不在门写入的寄存器中。命题 `SitesExpected` 覆盖在不同指令处等待的 lane，前提是 wave 已把它们带到汇合处（`DivergeExpected`）。若某 lane 要等另一 lane 在本次汇合之后才到达，须在那里再汇合一次。PTX 未定义：执行指令的 lane 不在自己的 mask 中，f32 操作数为 NaN。[PtxFloat.lean](../../../tests/amdgpu/PtxFloat.lean) 的 `group_verdict`、`wave_group` 证明门的判定就是 PTX `group` 的 `.sync` 分支，含错误和等待，`redux_integer_agrees`、`redux_float_agrees` 证明参加的 lane 和结果与 PTX 相同。`redux_step`、`redux_result`、`redux_refused` 证明 f32 的结果与 PTX 语义相等，且只有成员含 NaN 时 PTX 语义为错误。格式不能表示的结果与 PTX 不同，见 [exact-values](../differences/exact-values.md) | `redux_*` `site_redux_*` | 待登记 |
| `trap` | kernel 中止 | `s_trap 2`，需 trap handler | 相同，SOPP 18 | `TrapExpected`、`GuardedTrapExpected` | 带守卫的形式与循环合成一个命题 | `guarded_trap`，触发的一例在单独进程中运行 | 已登记 |
| `noEffect` | nanosleep、membar、prefetch、griddepcontrol 等，对模型状态无影响 | `s_nop`、`s_sleep` 或省略。membar 用 `s_waitcnt` 加缓存写回与失效 | 作用域位的编码需按架构核对 | `NoEffectExpected`、`WarpSyncExpected` | `membar` 的缓存写回与失效。PtxSem 中这些指令不改变状态 | 缺 | 部分 |
| `bra` | 跳到目标，可带守卫 | `s_branch`。守卫一致时用 `s_cbranch_*`，不一致时改写 `EXEC` | 相同 | `BranchExpected`、`GuardedBranchExpected`、`GuardLanesExpected`、`DivergeExpected`、`LoopExpected`、`WalkReachableExpected`、`GuardedLoopExpected` | 带守卫的跳转与循环合成一个命题 | `guarded_loop` `s_cbranch_*` | 已登记 |
| `ret` | 线程退出，可带守卫 | 全部 lane 退出用 `s_endpgm`，部分退出用 `EXEC` 屏蔽到末尾 | 相同 | `ReturnExpected`、`GuardLanesExpected`、`EndLanesExpected`、`ReturnRowExpected`、`ReturnOnSideExpected` | 尚有任一存活 lane 时走顺序后继。两侧按 `ReturnOnSideExpected` 的规定布置时，首侧全部退出后恢复另一侧。存活掩码为空时跳至 `s_endpgm`，在途操作排空后结束。顺序后继须由调用方保证能处理其余存活 lane | `end_lanes` `end_side` `end_side_mutant` `s_and_b64` `s_andn2_b64` | gfx942 已登记，gfx950 缺当前序列的设备复测 |

## 异步拷贝

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 命题 | 缺少与说明 | 硬件用例 | 状态 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `cpAsync` | 异步拷贝 4、8、16 字节到共享内存，`srcSize` 之后补零 | `buffer_load_dword ... lds`，或 `buffer_load` 加 `ds_write` | LDS 直读每次最多 4 字节，gfx950 另有 12 和 16 字节 | `CopyWordsExpected`、`FillByteExpected`、`AsyncCopyExpected`、`AsyncCopyTurnsExpected`、`PerformsLeavesExpected`、`StoreWordsForAllExpected`、`StoreNarrowForAllExpected`、`ReleaseCodeExpected`、`AcquireCodeExpected` | 拷贝与补零为同一命题。`AsyncCopyTurnsExpected` 让 lane 依次执行，允许目标重叠。序列经寄存器中转。PTX 未定义：大小不是 4、8、16，未对齐，`srcSize` 大于大小。全局内存一侧的写回和失效同 `st`、`ld` | `cp_async_4` `cp_async_8` `cp_async_16` `buffer_lds_*` | 待登记 |
| `cpAsyncCommit` | 把未提交的拷贝归为一组 | 无指令。编译器记录每组的访存条数 | 相同 | `GroupedCompleteExpected`、`GroupWaitExpected` | 不发指令。`Grouped` 记录各组在两个计数器中的操作 | `group_wait` | 待复审 |
| `cpAsyncWait` | 等到只剩最近 `n` 组 | `s_waitcnt vmcnt(count) lgkmcnt(0)` | 相同 | `GroupWaitExpected`、`GroupWaitEncodingExpected`、`SharedAfterWaitExpected` | `count` 不超过最近 `n` 组的 global 访存数，也不超过 62（`GroupWaitEncodingExpected`，63 时计数饱和）。经 flat 地址的拷贝要求 `count = 0`。LGKM 不按序完成，`lgkmcnt(0)` 也等待较新的组，PTX 允许。其他 wave 在随后的 barrier 之后读到新值见 `SharedAfterWaitExpected` | `group_wait`。只等 `vmcnt(0)` 时 gfx942 有 409600 个、gfx950 有 819200 个 lane 读到旧字节 `group_wait_2` | 待复审 |
| `cpAsyncWaitAll` | 等全部拷贝完成 | `s_waitcnt vmcnt(0) lgkmcnt(0)` | 相同 | `GroupWaitExpected`、`SharedAfterWaitExpected` | `count = 0` 的情形，返回时该 wave 没有未完成的访存 | `group_wait` | 待复审 |
| `cpAsyncArrive` | 拷贝完成后在 mbarrier 上到达 | `.noinc` 为 `s_waitcnt`、`ds_inc_rtn_u32`、`s_waitcnt`。不带 `.noinc` 为一条 `s_waitcnt` | 相同 | `NoincArriveExpected`、`NoincArriveEndsExpected`、`AnnouncedRunExpected`、`PlannedExpected`、`PlannedRunExpected`、`AnnouncedRunEndsExpected`、`PhaseMayEndExpected` | `.noinc` 形式的等待和到达为同一命题，也覆盖带字节计数（`expect_tx`）的 mbarrier，AMD 的字为每个已宣布、未完成的拷贝多缺一次到达。PTX 的另一形式先把待到达数加 1，拷贝完成后再到达，AMD 的字不变。`AnnouncedRunExpected` 对机器的任意执行和 PTX 允许的任意其他步骤给出对应的 PTX 执行：wave 离开等待的那一步里，线程发出该指令并到达，此时拷贝已全部完成，每一步的相位都相同。它单独列出两种例外：待到达数已达 2^20 - 1 时 PTX 未定义，以及相位已不缺到达和字节的状态。后者在每个拷贝都先 `expect_tx`、后完成的程序中不出现（`PlannedRunExpected`）。其他线程在该步之前凑够到达时，PTX 的相位同样结束（`PhaseMayEndExpected`）。两个 `Ends` 命题给出满足前提并会结束的执行。差异见 [expect-after-copy](../differences/expect-after-copy.md) | `wave_mbarrier_arrive` `rounds` `announced` | 待复审 |
| `bulkReduce` | 共享内存逐元素归约到 global | `ds_read` 后 `buffer_atomic_*` 或 `global_atomic_*` | 相同 | `ReduceWordExpected`、`TensorReduceExpected`、`WideReduceExpected`、`SwapLoopExpected` | 32 位整数、64 位整数和 f64 的整段归约各为一个命题。8、16 位整数和 f16、bf16、f32 有逐元素的循环命题，尚未与整段合成。长度以静态的 `Transfer.pieces` 给出，运行时长度须用静态上界加 `Axis.size` 界限 | `wave_reduce_*` `wave_swap_global_*` | 部分 |
| `bulkStore` | 共享内存异步拷贝到 global | `ds_read` 后 `buffer_store_*`。没有 LDS 到 global 的直写 | 相同 | `CopyWordsExpected`、`TensorRowExpected` | 整段拷贝为同一命题。片段列表为静态，运行时长度由 `Axis.size` 限定，须有静态上界 | `wave_bulk_store` | 部分 |
| `bulkCommit` | 把未提交的 bulk 操作归为一组 | 同 `cpAsyncCommit` | 相同 | `GroupedCompleteExpected`、`GroupWaitExpected` | 不发指令。`Grouped` 记录各组在两个计数器中的操作 | `group_wait` | 待复审 |
| `bulkWait` | 等到只剩最近 `n` 组 | `s_waitcnt vmcnt(count) lgkmcnt(0)` | 相同 | `GroupWaitExpected`、`GroupWaitEncodingExpected`、`SharedAfterWaitExpected` | `count` 不超过最近 `n` 组的 global 访存数，也不超过 62（`GroupWaitEncodingExpected`，63 时计数饱和）。经 flat 地址的拷贝要求 `count = 0`。LGKM 不按序完成，`lgkmcnt(0)` 也等待较新的组，PTX 允许。其他 wave 在随后的 barrier 之后读到新值见 `SharedAfterWaitExpected` | `group_wait`。只等 `vmcnt(0)` 时 gfx942 有 409600 个、gfx950 有 819200 个 lane 读到旧字节 | 待复审 |

## 跨 workgroup 同步

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 命题 | 缺少与说明 | 硬件用例 | 状态 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `clusterArrive` | 到达 cluster barrier | 每个 warp 所在的 wave 执行 `s_waitcnt`，再由一个 lane 对显存计数器做 `global_atomic_add` 加 1 | 两个目标相同 | `ArrivalExpected`、`ClusterSyncExpected`、`ArriveExpected`、`RoundsExpected` | `ClusterSyncExpected` 针对机器的任意执行，计数器等于实际到达次数，不再作为前提。内存交接部分（`.release`）在设备上不成立：缺少 `buffer_wbl2 sc1` 时，其他 workgroup 会读到旧值，见 [内存模型假设 3](memory-model.md#信任假设)。机器模型没有描述多个 L2，须先修正模型，再证明带 `buffer_wbl2` 的序列。到达不等待同组的其他 warp。计数器须在启动前清零，分组由程序给出。命题没有覆盖某个 warp 已退出而其余 warp 继续使用 barrier 的程序，PTX 把已退出的 warp 视为到达 | `cluster_sync_writeback`，16 个 workgroup 各 2 个 wave，24 轮，计数越过 2^32，含 `buffer_wbl2` 和 `buffer_inv`。`poll` | 部分 |
| `clusterWait` | 等待 cluster barrier | 一个 lane 以加 0 的 `global_atomic_add` 轮询计数器。之后可能由其他 workgroup 写过的字也用加 0 的原子操作读取 | 两个目标相同 | `ClusterSyncExpected`、`PollExpected`、`PollSpacedExpected`、`RoundsExpected` | 离开轮询时各成员都已到达本轮。此后读到各成员到达前写入的值（`.acquire`）这一部分只在模型中成立，设备上的反例同 `clusterArrive`。公平执行下各成员都发出到达后必定离开。普通读取可能返回缓存中的旧值，机器模型没有 `buffer_inv`，因此读取用原子操作。已退出的 warp 同 `clusterArrive` | `cluster_sync_writeback` `poll` | 部分 |

## 矩阵

AMD 的矩阵单元按 wave64 组织，由 `v_mfma_*` 从 VGPR 读取，累加器在 VGPR 或 AGPR。

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 命题 | 缺少与说明 | 硬件用例 | 状态 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `ldmatrix` | 每 lane 一个行地址，读 8x8 的 b16 矩阵并分发，可转置 | `ds_read_b64` 与 `ds_read_b128` 逐 lane 读取，转置用 `ds_read_b64_tr_b16` | 转置读取仅 gfx950 | `MatrixLayoutExpected`、`MatrixLoadExpected`、`ShuffleRowExpected`、`LoadMatrixRowExpected` | 含 `.trans`，整行为同一命题 | `ds_b64` `ds_b128` `ds_read_b64_tr_b16`（gfx950）。`wave_ldmatrix_*` | 待登记 |
| `stmatrix` | 逆操作 | `ds_write_b64`、`ds_write_b128`、`ds_write_b16` 逐 lane 写入 | 相同 | `MatrixLayoutExpected`、`ShuffleRowExpected`、`StoreMatrixRowExpected` | 含 `.trans`，整行为同一命题 | `ds_b64` `ds_b128`。`wave_stmatrix_*` | 待登记 |
| `mmaSync` | 16x8 乘加，f16、bf16、tf32，累加器 f32 或 f16 | `v_mfma_f32_16x16x16_*`、`v_mfma_f32_32x32x8_*`，gfx950 另有 `v_mfma_f32_32x32x16_bf16` | tf32 对应的 `xf32` 仅 CDNA3 手册有。gfx950 用 f32 MFMA | `WarpMmaLayoutExpected`、`WarpMmaResultExpected`、`WarpProductExpected`、`WarpProductHalfExpected` | 三种形状，f32 与 f16 累加器均有整行命题，f16 累加器精确展宽，结果再舍入一次。单条指令的精度由 `AlignedMatrix` 给出 | `wave_mma_*` | 待登记 |
| `wgmma` | 64xN 乘加，操作数在共享内存或寄存器，异步 | 先用 `ds_read` 系列逐元素读到 VGPR，或从寄存器收集，再转换格式并执行 `v_mfma_*_16x16x*`，含 `v_mfma_i32_16x16x32_i8` | gfx942 的 fp8 编码不同，因此两个目标都把 fp8 精确转为 f16。无符号字节拆成三个有符号字节的和 | `GroupProductExpected`、`GroupValueExpected`、`FactorCodeExpected`、`ExactValueExpected` | 整行为一个命题：全部形状和元素类型、四种 swizzle 与 K-major、MN-major 布局、A 在寄存器、`negA`、`negB`、`scale-d`。一个 wave 计算自己两个 warp 的 32 行。因子在指令处读取，PTX 允许在指令与等待之间的任何时刻读取。整数结果按模 2^32 相等。浮点结果与精确和的距离在矩阵单元的误差界内（`AlignedMatrix`），前提是因子为有限数且不溢出。[PtxGroupProduct.lean](../../../tests/amdgpu/PtxGroupProduct.lean) 的 `performed_integer`、`performed_float`、`integer_result`、`exact_result` 把它们与 `performWgmma` 的结果对应。PTX 未定义：各 lane 或各 warp 的描述符、`scale-d` 不同。PtxSem 对非零的 base offset 没有结果。格式不能表示的结果与 PTX 不同，见 [exact-values](../differences/exact-values.md) | `wave_wgmma_*` `matrix_cases` | 待复审 |
| `wgmmaFence` | 建立寄存器访问次序 | 硬件互锁与编译器插入的 `s_nop` | 等待周期表需按架构核对 | `MatrixOrderExpected`、`PaddedSpacedExpected` | 不发指令。矩阵指令在发出的那一步读写寄存器，不进入任何计数器，因此对任意 `n` 都成立。所需间隔由 `WaitStates.lean` 检查 | `copy_after_mfma` `v_mfma_16x16x16_overlap_*` | 待复审 |
| `wgmmaCommit` | 归组 | MFMA 为顺序发出，不需要归组 | 相同 | `MatrixOrderExpected`、`PaddedSpacedExpected` | 不发指令。矩阵指令在发出的那一步读写寄存器，不进入任何计数器，因此对任意 `n` 都成立。所需间隔由 `WaitStates.lean` 检查 | `copy_after_mfma` `v_mfma_16x16x16_overlap_*` | 待复审 |
| `wgmmaWait` | 等待组完成 | 同 `wgmmaFence` | 同上 | `MatrixOrderExpected`、`PaddedSpacedExpected` | 不发指令。矩阵指令在发出的那一步读写寄存器，不进入任何计数器，因此对任意 `n` 都成立。所需间隔由 `WaitStates.lean` 检查 | `copy_after_mfma` `v_mfma_16x16x16_overlap_*` | 待复审 |
| `tcMma` | 结果写入 tensor memory，含块缩放 | gfx950 用 `v_mfma_scale_f32_16x16x128_f8f6f4` 与 `32x32x64` 形式，累加器在 VGPR 或 AGPR | gfx942 没有块缩放和 fp4、fp6 | `TiledProductExpected`、`TileLayoutExpected`、`FactorLoadExpected` | 块缩放、fp4、累加器在 tensor memory 中的编号。gfx942 没有块缩放 | `matrix_cases` | 部分 |

## 没有同名机制的行

逐行的 PTX 可观测行为、AMD 命题和 ISA 章节见 [差异材料](skips/instr-decisions.md)。检索依据见 [instr-mbarrier](skips/instr-mbarrier.md)、[instr-bulk-copy](skips/instr-bulk-copy.md)、[instr-tensor-memory](skips/instr-tensor-memory.md)、[instr-cluster](skips/instr-cluster.md)、[instr-cluster-launch](skips/instr-cluster-launch.md)。

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 命题 | 缺少与说明 | 硬件用例 | 状态 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `mbarInit` | 在共享内存建立计数对象 | 不需要对象，`s_barrier` 由硬件初始化 | 相同 | `PhaseWordExpected`、`InitRowExpected` | 没有同名对象，LDS 中的一个字代替。初始值为 0 | `wave_mbarrier_init` | 替代 |
| `mbarArrive` | 计数减少，可能完成一个相位 | `s_barrier` 同时到达并等待 | 相同 | `PhaseWordExpected`、`PhaseArriveExpected`、`ArriveRowExpected` | 期望数不超过 2^20 - 1，与 PTX 相同。返回的旧相位只给出奇偶 | `wave_mbarrier_arrive` `rounds` | 替代 |
| `mbarExpectTx` | 登记待到达的字节数 | 由发起 wave 的 `vmcnt` 计数代替 | 相同 | `DeferredArrivalExpected`、`TransferArriveExpected` | 没有拷贝引擎。发起拷贝的 wave 在写入完成后到达。`TransferArriveExpected` 把拷贝、到达和 PTX 的字节计数合成一个命题 | `wave_bulk_load` `rounds` | 替代 |
| `mbarInval` | 结束对象 | 不需要 | 相同 | `PhaseWordExpected` | 无需指令，该字可作他用 | 无 | 替代 |
| `mbarTryWaitParity` | 测试相位是否完成 | `s_waitcnt` 后 `s_barrier`，没有测试形式 | 相同 | `PhaseTestExpected`、`TestRowExpected` | 奇偶由读到的字与期望数比较得到 | `wave_mbarrier_test` `rounds` | 替代 |
| `cpAsyncBulk` | 由 DMA 拷贝一段到共享内存并完成 tx | 各 lane 的 `buffer_load ... lds` 或先读后写，见 `cpAsync` | 见 `cpAsync` | `CopyWordsExpected`、`CopiesSpacedExpected`、`DeferredArrivalExpected`、`TensorRowExpected`、`TransferArriveExpected` | 拷贝与完成时的到达为同一命题。片段列表为静态，长度须有静态上界 | `wave_bulk_load` | 替代 |
| `tmaLoad` | 按张量描述读取一块，越界补零，可多播 | 各 lane 计算地址后 `buffer_load`，raw buffer 越界读得 0 | 相同 | `BoxWordExpected`、`TransfersSpacedExpected`、`DeferredArrivalExpected`、`TensorRowExpected`、`AxisInsideExpected`、`GatherExpected`、`TransferArriveExpected` | 坐标到地址的算术、界外补零、拷贝和完成时的到达为同一命题，按字节陈述。各 lane 依次执行。多播到其他 CTA 没有对应 | `wave_tensor_load` | 替代 |
| `tmaStore` | 按张量描述写一块，越界丢弃 | 各 lane 计算地址后 `buffer_store`，raw buffer 越界写丢弃 | 相同 | `CopyWordsExpected`、`ReduceWordExpected`、`TensorRowExpected`、`TensorReduceExpected`、`AxisInsideExpected`、`WideReduceExpected`、`SwapLoopExpected` | `.add` 的整段命题覆盖 32 位、64 位整数和 f64。短类型和其余浮点类型有逐元素的循环命题，尚未与整段合成 | `wave_tensor_store` `wave_reduce_*` `wave_swap_global_*` | 替代 |
| `fenceProxyAsync` | 普通访存与异步代理的次序 | 没有独立代理，`s_waitcnt` 即可 | 相同 | `WarpSyncExpected` | 没有独立的代理，`s_waitcnt` 等待完成 | `wave_warp_sync` | 替代 |
| `cpAsyncBulkCluster` | 拷贝到 cluster 内其他 CTA 的共享内存 | 无。LDS 只在本 workgroup 内可见 | 相同 | `CopyWordsExpected`、`ArriveExpected`、`PollExpected` | 另一 workgroup 的 LDS 不可寻址。经显存中转的三步未合成一个定理 | 无 | 无对应 |
| `mapa` | cluster 内其他 CTA 的共享地址 | 无 | 相同 | 无 | 没有指向另一 workgroup 的 LDS 地址 | 无 | 无对应 |
| `clcTryCancel` | 取消尚未启动的 cluster 并取得其编号 | `_triton_kernels/gemm/grouped/gmm.py` 用 `atomic_add` 领取 tile 编号，效果相近但不取消启动 | 相同 | `ArriveCountExpected`、`ClaimsExpected` | 不能取消尚未启动的 workgroup。计数器发出的编号各恰好一次 | 无 | 无对应 |
| `clcIsCanceled` | 应答是否取消了 cluster | 比较领取到的编号与总数 | 相同 | `ArriveCountExpected`、`ClaimsExpected` | 同 `clcTryCancel`，编号小于总数即为领到 | 无 | 无对应 |
| `clcFirstCtaid` | 被取消 cluster 的首个 CTA 坐标 | 由领取到的编号计算 | 相同 | `ArriveCountExpected`、`ClusterNumberExpected` | 同 `clcTryCancel`，编号与坐标一一对应 | 无 | 无对应 |
| `tcAlloc` | 分配 tensor memory 列 | 无 tensor memory，AGPR 由编译器静态分配 | 相同 | 无 | 寄存器在编译时分配，没有运行时的分配状态 | 无 | 无对应 |
| `tcDealloc` | 释放列 | 同上 | 相同 | 无 | 寄存器在编译时分配，没有运行时的分配状态 | 无 | 无对应 |
| `tcRelinquish` | 放弃分配许可 | 同上 | 相同 | 无 | 寄存器在编译时分配，没有运行时的分配状态 | 无 | 无对应 |
| `tcCommit` | 此前的矩阵运算完成后到达 mbarrier | 无异步矩阵单元，`s_barrier` | 相同 | `PaddedSpacedExpected`、`DeferredArrivalExpected`、`ArriveRowExpected`、`MatrixOrderExpected` | 矩阵结果的等待周期之后到达 | `wave_mbarrier_arrive` `copy_after_mfma` | 替代 |
| `tcCp` | 共享内存拷贝到 tensor memory | `ds_read` 到 VGPR，缩放系数同此 | 相同 | `LoadWordsExpected` | 缩放因子和 A 的描述读入寄存器 | `buffer_x4` | 替代 |
| `tcLd` | tensor memory 读到寄存器 | `v_accvgpr_read_b32` | 相同 | `MovExpected`、`TileLayoutExpected`、`TileLoadExpected`、`TileHolderExpected` | 各 lane 按 PTX 的编号取得元素，整行为同一命题 | `v_accvgpr` `wave_tile_load` | 替代 |
| `tcSt` | 寄存器写到 tensor memory | `v_accvgpr_write_b32` | 相同 | `MovExpected`、`TileLayoutExpected`、`TileStoreExpected`、`TileHolderExpected` | 同 `tcLd` | `v_accvgpr` `wave_tile_store` | 替代 |
| `tcWait` | 等待读写完成 | 不需要 | 相同 | `WarpSyncExpected`、`PaddedSpacedExpected`、`MatrixOrderExpected` | 无 | `copy_after_mfma` | 替代 |

## 待用户确认的设备证据

`fbin` 和 `wgmma` 的 gfx950 设备用例**待用户确认**，确认前不作为这两行的设备依据。仓库中的 `isa-gfx950.json` 和 `rows-gfx950.json` 保留该次运行之前的版本，所以已登记的行不引用它。该次运行的报告在提交 `85c1cf33` 中。

| 行 | 用例 | 来源 | 时间 |
| --- | --- | --- | --- |
| `fbin` | `v_*_f32_e64_clamp` 等指令用例，`value_{add,sub,mul,div,min,max,minabs}_*` | 集群任务 `crusoe-safe:1798802344338`，报告只在提交 `85c1cf33` 中 | 2027-01-01 UTC，11:40 和 11:49 启动 |
| `wgmma` | `wave_wgmma_*` | 同上 | 同上 |

该次运行的报告也含其他行的 gfx950 用例，这些用例同样没有使用。两行的 gfx942 用例在本机运行，不受影响。

## 与 PTX 命题的差异

下表列出 AMD 命题比 PTX 规则多出的前提、缩小的输入或改变的结果。每一项都待用户决定，本文不作判断。本表由各命题的现有前提整理，其余行没有为此重新逐条核对。

| 行 | 差异 | 范围 |
| --- | --- | --- |
| `fun1`、`cvt` 中的近似函数 | 前提 `Approximate`、`ApproximateRoot` | `v_exp_f32`、`v_log_f32`、`v_rcp_f32`、`v_sqrt_f32`、`v_rsq_f32` 误差 1 ULP。f64 的 `rcp`、`sqrt`、`rsqrt` 对非正规操作数没有误差界。f64 的 `ex2`、`lg2`、`tanh` 没有命题 |
| 浮点行的 `.rz`、`.rm`、`.rp`、`.ftz` | AMD 结果为最近舍入并保留非正规数 | 双侧误差界成立，单侧性质不成立。PtxSem 的单步规则忽略这些修饰符 |
| `ffmaMix` 的 16 位结果 | 多次舍入 | 只有 PtxSem 的构造子可达，解析器拒绝 |
| `movSReg` 的 cluster 寄存器 | 分组由程序给出，前提 `ClusterSize`，且 `%ctaid` 的 SGPR 仍保有启动值 | 分组某维为 0 或乘积达到 2^32 时没有命题 |
| `movSReg` 的 `%ntid`、`%nctaid` | 前提为没有 kernel 写 kernarg 段 | 全部取值 |
| `bar` 带线程数的形式 | 一次到达由一个活跃 lane 执行。每个（编号，线程数）对占一个 LDS 字，初值为 0，程序不作他用。周期 `2^m * count` 大于 `count`，不超过 2^32 | 见 [barrier-shared-wave](../differences/barrier-shared-wave.md) |
| `bar.sync` 带线程数的进展 | 本轮结束后，仍在等待的 wave 不落后一个周期。落后整个周期时，该字又回到本轮的取值，wave 继续等待。安全性没有这个前提 | 见 [barrier-late-wait](../differences/barrier-late-wait.md) |
| `bar` 全部编号形式的 warp 数 | 一个 workgroup 至多 16 个 wave，即 1024 个 work-item（MI300 和 MI350 手册第 4.3 节）。17 至 32 个 warp 的 CTA 一个 wave 放两个 warp，先后到达，再一起等待 | 同一 wave 的一个 warp 等待时，另一个须先继续的程序，见 [barrier-shared-wave](../differences/barrier-shared-wave.md) |
| `bar` 不带线程数的编号形式 | 由一个活跃 lane 执行，进入时没有未完成的访存。每个编号的每个 warp 占一个 LDS 字，启动时为 0，只由到达和退出代码改写。warp 退出前对每个编号执行退出代码，其与 `s_endpgm` 之间只能有其他编号或其他 warp 的退出代码。这些是对程序的要求（`NumberedRun`），编译时须逐个程序证明 | 全部编号 |
| `cpAsyncArrive` 不带 `.noinc` 的形式 | 发出该指令时相位仍缺到达或缺字节 | 见 [expect-after-copy](../differences/expect-after-copy.md) |
| `clusterArrive`、`clusterWait` | 计数器启动前为 0，cluster 不超过 2^30 个 warp，每个 warp 占一个 wave。其他 workgroup 写过的字用加 0 的原子操作读取 | 内存交接在设备上不成立，须加 `buffer_wbl2` 和 `buffer_inv` 并修正机器模型。没有覆盖某个 warp 已退出、其余 warp 继续使用 barrier 的程序 |
| `mmaSync`、`wgmma`、`tcMma` | 前提 `AlignedMatrix` | 矩阵单元的舍入方式由设备测量得到，手册没有写明 |
| `atom` 的 `.b128` | 没有命题 | `exch`、`cas` |
| 14 个「替代」行 | 用其他指令实现，没有同名机制 | 逐行范围见 [差异材料](skips/instr-decisions.md) |
| 8 个「无对应」行 | 没有给出全部保证的命题 | 同上 |

## 执行的范围

涉及整段执行的命题用 `Machine.Trace`（`AmongSpec.lean`）或 `Pipeline.Execution`：每一步是机器的一步，或保持不变。会结束的执行停在末态，有限前缀停在截断处。`Machine.Fair` 要求能一直前进的 wave 和访存最终前进，所以公平的执行是无限公平执行，或停在无法再前进的状态。

此前这些命题要求每一步都是机器的一步。机器没有空步，会终止的程序没有无限执行，命题对它们是空真。受影响的命题如下。表中的命题都没有单独登记，但已登记的 `FwdPipe2DExpected`、`MqaPipeModelExpected`、`Mqa2LoopModelExpected`（`scripts/lint/lean_rows.py`）经 `TilesPass` 用到同一前提：其中公平执行必定结束和执行对应模型这两条，对会终止的程序曾是空真。

| 文件 | 命题 |
| --- | --- |
| `Lowering/Instr` | `AnnouncedRunExpected`、`ClusterSyncExpected`、`CountBarrierExpected`、`CountRowExpected`、`CountTotalExpected`、`FairLoopExpected`、`FairReachesExpected`、`PollExpected`、`RoundWaitExpected` |
| `Reconstruct` 中的指令行 | `ArriveCodeExpected`、`LeaveCodeExpected`、`WaitCodeExpected`、`NumberedBarrierExpected`、`NumberedRunExpected`、`AllocExpected`、`CollectExpected`、`EarlyExpected`、`PairedExpected`、`RemoteCopyExpected`、`TryCancelExpected`、`MulticastExpected` |
| `Reconstruct` 中的流水线 | `FollowsExpected`、`RemoteExpected`、`HandOffExpected`、`StepRulesExpected`、`ExecutionsExpected` 整条，以及 `EndsExpected`、`StreamsEndExpected`、`RingLoopExpected`、`RoutineEndsExpected`、`MixedEndsExpected`、`SectionsEndExpected`、`SectionsSampleExpected` 中关于公平执行的部分 |

`Machine.Correct.terminates`、`BwdPreprocessGoal`、`DqConvertGoal`、`Causal`、`Histories` 中的同类前提只涉及前 `steps` 步，不受影响。

## 官方源码检索

检索对象为 [ROCm/aiter bd6c17e](https://github.com/ROCm/aiter/tree/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df) 的 `aiter/`、`csrc/`、`op_tests/`，三份 gfx950 FA2 反汇编，以及 AITER 固定的两个 composable_kernel 提交。

| AITER | composable_kernel | 用途 |
| --- | --- | --- |
| 581579ab | [96afae1d](https://github.com/ROCm/composable_kernel/tree/96afae1d54fc79c26857de7e1683b0dde1ff3c6f) | gfx950 |
| e7d2453f | [af9e1d1f](https://github.com/ROCm/composable_kernel/tree/af9e1d1f1ae347c22feeb08fd2d42645075e0c5d) | gfx942 |

CK 检索范围为 `include/` 和 `example/ck_tile/`。下列路径除 `dispatcher/` 外以 `include/ck_tile/` 为根，行号取自 gfx950 的提交。

| 机制 | 相关行 | 证据 |
| --- | --- | --- |
| workgroup barrier | `bar`、mbarrier 各行 | `core/arch/arch.hpp` 的 `s_waitcnt_barrier` 在 gfx12 以外为 `s_waitcnt` 加 `__builtin_amdgcn_s_barrier()`。分离的 `s_barrier_signal`、`s_barrier_wait` 只在 `__gfx12__` 下。`gws`、`named_barrier`、`ds_ordered` 在两个提交中均无匹配 |
| 从 global 直读 LDS | `cpAsync`、`cpAsyncBulk` | `core/arch/amd_buffer_addressing_builtins.hpp:1435-1541` 使用 `buffer_load_dword ... lds`，`dwordx3/x4` 仅 gfx950，另有 `global_load_lds_dwordx4`。源码注释称后者未写入 CDNA3 手册，但 LLVM 支持。等待用 `s_waitcnt vmcnt(n)` |
| 张量 DMA | `tmaLoad`、`tmaStore` | `amd_tdm_load/store` 需要 `CK_TILE_ENABLE_TDM_FEATURE`，`core/config.hpp:215-218` 只在 `__gfx125__` 下定义。`dispatcher/include/ck_tile/dispatcher/kernel_key.hpp:54-55` 注明 CompTDMV1、V2 仅用于 gfx1250 |
| LDS 中的计数 barrier | mbarrier 各行 | `core/arch/barrier.hpp` 的 `LdsAtomicBarrier` 含待到达计数、相位和初始计数，依据 gfx1250 资料编写，只有 `gemm_pipeline_ag_bg_cr_comp_tdm_v2.hpp` 使用 |
| cluster | `mapa`、`cpAsyncBulkCluster`、`clc*` | `core/arch/amd_cluster_load.hpp` 的 `cluster_load*` 只在 `__gfx125__` 下 |
| 跨 workgroup 信号 | `clusterArrive`、`clusterWait` | gfx942 与 gfx950 的 StreamK 在 `ops/common/streamk_common.hpp` 用 `s_store_dword glc` 写显存标志，用 `s_load_dword glc` 轮询，按次序交接部分结果 |
| 跨 workgroup 计数 barrier | `clusterArrive`、`clusterWait` | `core/arch/workgroup_barrier.hpp` 对显存计数器做 `atomicAdd` 并轮询，文件没有目标限定，在两个提交中相同。`moe_sorting_kernel.hpp:2126-2204` 的 `MoeSortingMultiPhaseKernel_P01` 用 `inc` 到达，用 `wait_lt(wg_count)` 等全部 workgroup。`universal_gemm_kernel.hpp` 用 `wait_eq_wave` 等输入块就绪。把它对应到 PTX cluster barrier 是推断 |
| 转置读取 | `ldmatrix` | `__builtin_amdgcn_ds_read_tr16_b64_v4f16/v4bf16`，仅 gfx950 |
| 矩阵乘 | `mmaSync`、`wgmma`、`tcMma` | 两个目标都用 `amdgcn_mfma_*`，gfx950 另有 `mfma_scale_f32_16x16x128/32x32x64_f8f6f4` |
| lane 间移动 | `shfl`、`ballot` | `moe_sorting_kernel.hpp` 用 `ds_bpermute`。`ballot`、`mbcnt` 无匹配 |

gfx942、gfx950 手册的指令索引中没有 mbarrier、TMA、cluster 和 tensor memory 的对应指令。`DS_GWS_BARRIER` 只见于 CDNA3 手册，两份 AITER 和两份 CK 都没有使用。AITER 的 `opus.hpp` 用 `__gfx1250__` 或 `__gfx1250_strict__` 限定 cluster 编号和命名 barrier 的设备端代码。多架构文件 `moe_fused_route_quant_scatter.py` 和 `radix_topk_one_block.py` 导入了 gfx1250 的 tensor 搬运封装，它们在 gfx942、gfx950 上是否进入这些分支没有追踪。

## 硬件对照

用例名取自 [isa_hardware.py](../../../tests/amdgpu/isa_hardware.py)，在 gfx950 有 771 个，在 gfx942 有 730 个。报告另含由 `isa_launch.py` 得到的 `dispatch_id`，合同可以引用它。报告为 [isa-gfx950.json](shared/isa-gfx950.json) 和 [isa-gfx942.json](shared/isa-gfx942.json)，`test_isa_hardware.py` 检查报告与当前用例一致。只用于 gfx950 的用例在代码中标为 `only="gfx950"`。

各行曾列出的用例对应如下。

| 内容 | 用例 |
| --- | --- |
| `v_cmp_*` 对不活跃 lane 清零 | `v_cmp_inactive_*` |
| `src_shared_base` | `src_shared_base` |
| `s_cbranch_*` | `s_cbranch_*` |
| work-item 编号、workgroup 编号和入口 MODE | 报告的 `launch` 一节，`isa_launch.py` |
| MUBUF 直读 LDS | `buffer_lds_*` |
| 多 wave 的 `s_barrier`，含先退出的 wave | 报告的 `waves.barrier`，`isa_waves.py` |
| 到达和轮询计数器，界限为寄存器和字面常数 | 报告的 `waves.counter`、`waves.poll` |
| `ballot`、`vote`、`elect`、`redux`、`shfl` | `ballot_*`、`vote_*`、`elect_*`、`redux_*`、`butterfly_*` |
| `brev.b64`、`cvtPack` 的整数舍入 | `brev_b64`、`round_bf16_integer` |
| 8 至 128 位除法 | `divide_*`，同时与整数除法直接比较 |
| `ds_inc_u32` 到达 | `ds_inc_arrivals_*` |
| 按 `EXEC` 分组的循环 | `group_loop_*` |
| 其余 lane 写零的拷贝 | `copy_or_zero_dword`、`copy_or_zero_byte` |
| 展宽后的 8 位运算 | `narrow_arithmetic_u8`、`narrow_arithmetic_i8` |
| `v_cvt_f16_f32` 边界，`v_cvt_f32_f16` 全部编码 | `v_cvt_f16_f32_near`、`v_cvt_f32_f16_codes_*` |
| 两次 `ds_write_b128` 之间改写数据 | `ds_write_b128_rewritten_0`、`ds_write_b128_rewritten_1` |

### 解码器拒绝的 16 位形式

`test_no_bit_is_ignored` 逐位翻转每个形式，并与两个 LLVM 对照。下列编码由解码器拒绝并报告位置，测试没有为它们设免检项。

| 编码 | 依据 |
| --- | --- |
| VOP3 形式的 `v_add_f16`、`v_sub_f16`、`v_subrev_f16`、`v_mul_f16`、`v_max_f16`、`v_min_f16` 带 `op_sel`（位 11 至 14） | 两份手册的 VOP3A 字段表把 OPSEL 定义为 16 位数据的半部选择，没有列出适用的操作码。这些操作码在 VOP3A 与 VOP3B 指令一节的条目没有提到 OPSEL，`V_FMA_F16` 的条目写明了结果写入哪一半。两个 LLVM 都不反汇编前者。已证序列没有用到这种形式 |
| `v_add_u16`、`v_sub_u16`、`v_lshlrev_b16`、`v_lshrrev_b16`（VOP2 与 VOP3）和 `v_bitop3_b16` 的操作数为浮点内联常量（编码 240 至 248） | 手册 6.2 节的操作数表为每个常量列出三种精度，没有说明 16 位整数操作数取哪一种。[LLVM 操作数文档](../isa/README.md) `AMDGPUOperandSyntax.md` 写明浮点内联常量不能用于 16 位整数操作数。LLVM 19 拒绝反汇编，LLVM 23 接受 |

### 整行序列

[isa_rows.py](../../../tests/amdgpu/isa_rows.py) 运行 `RowsText.lean` 从命题所述的项打印出的序列。[isa_row_values.py](../../../tests/amdgpu/isa_row_values.py) 和 [isa_row_memory.py](../../../tests/amdgpu/isa_row_memory.py) 用 Python 整数和分数独立计算 PTX 结果。报告为 [rows-gfx942.json](shared/rows-gfx942.json) 和 [rows-gfx950.json](shared/rows-gfx950.json)，各 1010 例，必过用例全部通过。另有一条序列与模型不符，见下文。gfx942 在 a16-40 的 GPU 7 上运行，gfx950 在 autopilot-crsuse2-m2m-v3-106 上运行。

| 用例 | 内容 |
| --- | --- |
| `vote_*` `ballot` `elect` `redux_*` `shfl_*` | 同一指令处有多个 mask |
| `site_*` | 同一 mask 的 lane 在两个指令处等待 |
| `guarded_loop` `guarded_trap` | 各 lane 在不同轮次离开循环，以及有守卫的 `s_trap` |
| `st_bulk_*` `cp_async_*` | 大小寄存器高位为随机值的清零，目标重叠且带 `srcSize` 的拷贝 |
| `group_wait` | 拷入 LDS，等待，过 barrier，由另一 wave 读取 |
| `arrive` `poll` | 16 个 workgroup 的多轮计数，越过 2^32 |
| `cluster_sync_writeback` | 每个 wave 单独到达和轮询，写普通字，以原子加 0 读取其他成员的字。到达前有 `buffer_wbl2 sc1`，离开轮询后有 `buffer_inv sc1`。这两条指令由测试加入，不在命题的序列中 |
| `end_lanes` | 各 lane 在不同轮次退出，最后一个退出时 wave 结束。序列已随 `ret` 的修正改变，gfx950 须重跑 |
| `end_side` | 先执行的一侧全部退出，另一侧随后写出结果。`end_side_mutant` 用空的 `EXEC` 判断结束，另一侧的写入缺失，gfx950 尚未运行 |
| `announced` | 拷贝到 LDS 后不带 `.noinc` 的到达，由另一 wave 读取 |
| `group_wait_2` | 四次读取后执行 `vmcnt(2)`，前两次的结果已到 |
| `rounds` | 4 个 wave 用 LDS 中的一个字到达并测试奇偶，64 轮 |
| `counted_rounds` | `CountBarrierExpected` 的完整序列。两个带线程数的 barrier，各由两个 wave 使用，到达计数每 4 轮回绕，64 轮 |
| `numbered_rounds` | `NumberedRunExpected` 的完整序列。4 个 wave 用不带线程数的 `barrier.sync`，分别在 64、40、24、56 轮后退出，其余继续。各字从 0 或 `0xffffffe0` 开始，后者在 16 轮后回绕。每轮由一个 wave 晚到数千周期，该 wave 逐轮更换 |
| `numbered_repeats` | 每轮有一个 warp 在 `barrier.sync` 之前先到达两次而不等待，另一个 warp 在此之后才到达 |
| `numbered_shared_wave` | `SharedWaveExpected` 的序列。2 个 wave 各承担 2 个 warp，先后到达，再等待一次，分别在 64、40 轮后退出，每轮有一个 wave 晚到 |
| `numbered_mutants` | 反例：分别去掉对某一个 warp 的等待，以及每次到达都加 2。五种改动都须读到旧值，否则用例失败 |
| `value_*` | 128 位整数、f64、16 位浮点、f32x2、转换、除法、数学函数、FP8 |
| `wave_*` | 整段拷贝、归约、`cmpswap` 循环、`ldmatrix`、`stmatrix`、`mmaSync`、累加器读写、mbarrier、`bar.warp.sync`、隐式参数 |

用例的汇编与编译器生成的代码相接处也须满足等待周期，编译器不检查内联汇编的内容。`counted_rounds` 的初稿以 `v_readfirstlane_b32` 开头，紧跟编译器写同一 VGPR 的指令，在 gfx942 上读到旧值，wave 因此不再退出等待。加一个等待周期后通过。`WaitStates.lean` 已有这条规则，证明的序列不受影响。

### 设备与模型不符的序列

`ClusterSyncExpected` 所述的序列没有 `buffer_wbl2` 和 `buffer_inv`。两个目标都读到旧值，100 次启动中的次数为 16401（gfx942）和 18653（gfx950），记录在报告的 `old_reads_without_writeback`，不计入 `failures`。每次运行共 76800 次读取。gfx942 上另做了变体对照，每种运行两次。

| 变体 | 读到旧值的次数 |
| --- | --- |
| 命题所述的序列 | 16352、16635 |
| 到达前加 `buffer_wbl2 sc1` | 0、0 |
| 只在轮询后加 `buffer_inv sc1` | 10165、10403 |
| 两条都加，原子读取 | 0、0 |
| 两条都加，普通读取 | 0、0 |
| 只加 `buffer_wbl2 sc1`，普通读取 | 0、0 |
| 普通写入改为 `global_atomic_swap` | 0、0 |
| 去掉先前的普通读取 | 14580、14807 |
| 去掉先前的普通读取，加 `buffer_wbl2 sc1` | 0、0 |

尚无整行设备序列的有用 `s_store_dword`、`s_load_dword` 交接的标志。

### 变异检验

| 对象 | 主机 | 结果 |
| --- | --- | --- |
| 设备整行序列 | a16-40，gfx942，GPU 7 | 150 个变异中检出 129 个，其中 3 个因访存越界中止。未检出的 21 个多为等价改动或输入未覆盖的改动 |
| 命题第一批 | a16-31 | 55 个变异全部使原证明失败，其中 4 个的失败为超时。11 个对照通过 |
| 命题第二批 | a16-31 | 54 个有效变异中 52 个使原证明失败，其中 3 个的首个错误为超时。8 个对照通过。存活的 2 个是多余前提，已删去 |

`SharedPoll`、`TransferArrive`、`PairMath` 和泛化后的 `Poll` 尚未做变异检验。
