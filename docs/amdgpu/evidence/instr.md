# PTX 指令在 AMDGPU 上的对应

本表逐行对照 [coverage.tsv](../coverage.tsv) 的 99 个 `instr` 行。PTX 行为取自 [Syntax.lean](../../../lean/PtxSem/Semantics/Syntax.lean) 和 ThreadStep、WarpStep、CTAStep、GridStep、MBar、Tma、Wgmma、Tcgen05。AMD 依据为 [离线 ISA 资料](../isa/README.md) 中的 CDNA3（gfx942）与 CDNA4（gfx950）手册和 LLVM AMDGPU 文档。证明在 [Lowering/Instr](../../../lean/AMDGPU/Lowering/Instr)，预期命题在各 `*Spec.lean`。

## 状态

| 状态 | 含义 | 行数 |
| --- | --- | --- |
| 可登记 | 该构造子的全部类型和边界情况都经 `Instr.effect` 证明 | 7 |
| 部分 | 有经 `Instr.effect` 或机器步进的证明，仍缺列出的子义务 | 28 |
| 取值 | 只证明了 `Ops.lean` 中单 lane 函数的取值，未接入解码器 | 13 |
| 未证 | 有对应的指令或做法，尚无证明 | 27 |
| 无对应 | gfx942 和 gfx950 上未找到对应机制，行保持 `todo` | 24 |

「可登记」由负责人复核后登记，本文件不改变清单状态。

## 约定与检索范围

- PTX 线程对应 wave64 的一个 lane，PTX 谓词对应 SGPR 对中的一位。PTX warp 有 32 个 lane，AMD wave 有 64 个。跨 lane 的命题以整个 wave 的活跃 lane 为成员。
- 守卫 `@p` 对应 `EXEC`。向量指令保留非活跃 lane 的 VGPR。向量比较把非活跃 lane 的位清零，`s_mov_b64`、`s_and_b64` 会改写全部 64 位。在分歧控制流中保留其他 lane 的谓词需要 `s_andn2_b64` 与 `s_or_b64`，这两条指令尚未建模。凡写谓词的行因此都未完成。
- 「已建模」指 `Semantics/Instr.lean` 与 `Wave.lean` 在提交 b4c4cca 的内容。标 † 的 opcode 出现在 `attn_fwd` 或 `bwd_kernel_fused_noncausal` 中，由扩展解码器的分支负责。标 ‡ 的定义在 [Ops.lean](../../../lean/AMDGPU/Lowering/Instr/Ops.lean)，等待接入。
- 官方实现检索的是 [ROCm/aiter bd6c17e](https://github.com/ROCm/aiter/tree/bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df) 的 `aiter/`、`csrc/`、`op_tests/`，以及三份 gfx950 FA2 反汇编。检索词包括 barrier、named_barrier、gws、ds_ordered、atomic、async_load、waitcnt、mfma、readlane、permlane、cluster、tensor_load、tr_b16。`3rdparty/composable_kernel` 是子模块，归档中没有内容，CK 未检索。
- 两份手册中的 opcode 编号和伪代码已逐条核对。没有做硬件对照。

## 访存与地址

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 已建模 | 缺少 | 状态 |
| --- | --- | --- | --- | --- | --- | --- |
| `ld` | 对齐读取 8 至 128 位，窄整数按类型扩展，空间为 global、shared、param、generic | `buffer_load_*`、`global_load_*`、`ds_read_*`、`s_load_*`、`flat_load_*` | 相同 | 32 位 `bufferLoad`、`dsRead32`、`sload` | 8、16 位及扩展、flat 和 global 编码、generic 分派 | 部分。`LoadGlobalExpected`、`LoadSharedExpected`、`LoadParamExpected` |
| `ldv` | 一次读取 2 或 4 个元素，按整个向量对齐 | `buffer_load_dwordx2/x4`、`ds_read_b64`、`ds_read_b128` † | 相同 | `bufferLoad` 任意字数 | 窄元素、shared 向量、向量对齐检查 | 部分。`LoadGlobalExpected` |
| `st` | 对齐写入寄存器低位，写 `.param` 为 UB | `buffer_store_*`、`global_store_*`、`ds_write_*` | 相同 | 32 位 `bufferStore` | 8、16 位、flat、单字 `ds_write_b32` † | 部分。`StoreGlobalExpected` |
| `stv` | 一次写入 2 或 4 个元素 | `buffer_store_dwordx4` †、`ds_write_b64`、`ds_write_b128` † | 相同 | `dsWrite64` | global 向量、窄元素 | 部分。`StoreSharedExpected` |
| `stBulk` | 把一段共享内存清零，大小为 8 的倍数 | `ds_write_b64/b128` 写零的循环 | 相同 | `dsWrite64` | 循环与覆盖证明。未找到官方 kernel 使用成块清零 | 未证 |
| `cvtaToGlobal` | generic 地址转 global，值不变 | 逐字 `v_mov_b32`。LLVM 规定 global 地址用作 flat 地址时值相同 | 相同 | `vop1 mov` | 无 | 可登记。`MovExpected` |
| `cvtaParam` | 参数地址，值不变 | 同上，kernarg 位于 global 地址空间 | 相同 | `vop1 mov` | 无 | 可登记。`MovExpected` |
| `cvtaShared` | 共享地址加窗口基址 | 高字取 `src_shared_base`，低字为 LDS 偏移 | 相同，操作数 235 | 无 | 操作数 235 | 未证 |
| `cvtaToShared` | 窗口内的 generic 地址减基址，窗口外为 UB | 取低字。LLVM 规定 LDS 窗口为 2^32 字节并按 2^32 对齐 | 相同 | `vop1 mov` | 无 | 可登记。`CvtaToSharedExpected` |
| `atom` | 单步读改写，返回旧值。含 add、inc、dec、min、max、and、or、xor、exch、cas | `ds_add_u32`、`ds_add_f32`、`buffer_atomic_*`、`global_atomic_*`。官方例子为 `gemm_a16w16_atomic.py` 与 `mqa_topk_bf16` | opcode 相同 | 无 | `Effect` 与 `Pending` 没有读改写操作 | 未证 |

## 寄存器移动

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 已建模 | 缺少 | 状态 |
| --- | --- | --- | --- | --- | --- | --- |
| `mov` | 复制任意类别的寄存器、常量或符号地址 | 逐字 `v_mov_b32`，谓词用 `s_mov_b64` | 相同 | 全部 | 分歧控制流中的 `mov.pred` | 部分。`MovExpected`、`MovPredExpected` |
| `movSReg` | 读取线程、CTA、网格和 cluster 编号 | 启动时的 VGPR0 打包 work-item ID、workgroup ID SGPR、kernarg 隐式参数。lane 编号用 `v_mbcnt_lo/hi_u32_b32` | ABI 相同，cluster 编号仅 gfx1250 | 无 | 启动状态到各编号的命题、`v_mbcnt`、`v_bfe_u32` ‡ | 未证 |
| `movSReg64` | 64 位网格标识，各次启动不同 | HSA dispatch ID，由 `enable_sgpr_dispatch_id` 提供 | 相同 | 无 | 启动状态。所查 kernel 未使用 | 未证 |
| `selp` | 按谓词取 `a` 或 `b` | `v_cndmask_b32`，64 位用两条 | 相同 | `vcndmask` | 无 | 可登记。`SelpExpected`、`SelpWideExpected` |
| `pack` | 两个半部合成一个寄存器 | `b32` 用 `v_and`、`v_lshlrev`、`v_or`，更宽用 `v_mov_b32` | 相同 | 全部 | 无 | 可登记。`PackExpected`、`MovExpected` |
| `unpack` | 拆出两个半部，可丢弃一个 | `b32` 用 `v_and`、`v_lshrrev`，更宽用 `v_mov_b32` | 相同 | 全部 | 无 | 可登记。`UnpackExpected`、`MovExpected` |
| `brev` | 32 或 64 位按位倒序 | `v_bfrev_b32`，64 位再交换两字 | 相同 | `vop1 bfrev` | 无 | 可登记。`BrevExpected`、`BrevWideExpected` |

## 整数

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 已建模 | 缺少 | 状态 |
| --- | --- | --- | --- | --- | --- | --- |
| `ibin` | add、sub、mul.lo、mul.hi、div、rem、min、max、max.relu、and、or、xor，宽度 16 至 64，回绕。除零与 `MIN / -1` 为 UB | `v_add_u32`、`v_sub_u32`、`v_mul_lo_u32`、`v_mul_hi_*`、`v_min_*`、`v_max_*`、`v_and`、`v_or`、`v_xor`。除法无单条指令，LLVM 展开为浮点倒数加校正 | 相同 | add、mul.lo、and、or | `v_xor` †，‡ 的 sub、mul.hi、min、max、进位加减，除法序列，64 位乘 | 部分。`AddExpected`、`MulLoExpected`、`LogicExpected`、`HalfwordExpected`、`Ops.MinMaxExpected`、`Ops.WideAddExpected` |
| `iun` | neg、abs、not，`abs` 的最小值为自身 | `v_sub_u32` 从 0 减，`v_max_i32` 与其相反数，`v_not_b32` | 相同 | 无 | ‡ 三条接入，16 与 64 位 | 取值。`Ops.SubExpected`、`Ops.NotExpected` |
| `shl` | 位移量不小于宽度时为 0 | `v_lshlrev_b32` 只用低 5 位，`v_lshlrev_b64` 只用低 6 位，需比较并选择 | 相同 | 32 位序列 | `v_lshlrev_b64` ‡ 及其选择，16 位在位移量 32 以上 | 部分。`ShlExpected`、`ShiftMasksAmount` |
| `shr` | 逻辑右移超宽为 0，算术右移超宽为符号 | `v_lshrrev_b32`、`v_ashrrev_i32`、`v_lshrrev_b64`、`v_ashrrev_i64`，算术移位先用 `v_min_u32` 限制位移量 | 相同 | 32 位逻辑移位序列 | ‡ 四条接入，16 位 | 部分。`ShrExpected`、`Ops.ShrSignedExpected`、`Ops.WideShiftExpected` |
| `bfe` | 位置与长度各取低 8 位，字段在顶部截断 | `v_bfe_u32`、`v_bfe_i32` †。位置与长度只取低 5 位，长度 32 得 0 | 相同 | 无 | 长度或位置不小于 32 的处理、有符号、64 位 | 取值。`Ops.BfeExpected`，长度小于 32 |
| `bfi` | 把字段插入 `b` | `v_bfm_b32` 生成掩码，`v_lshlrev_b32`，`v_bfi_b32` | 相同 | 无 | `v_bfi_b32` ‡、`v_bfm_b32`、掩码生成、64 位 | 取值。`Ops.BfiExpected` |
| `popc` | 置位数 | `v_bcnt_u32_b32`，64 位累加两次 | 相同 | 无 | ‡ 接入 | 取值。`Ops.PopcExpected` |
| `clz` | 前导零数，输入 0 得宽度 | `v_ffbh_u32` 对 0 返回 -1，再与 32 取无符号最小 | 相同 | 无 | ‡ 接入，64 位 | 取值。`Ops.LeadingZerosExpected` |
| `bfind` | 最高非符号位，无则 -1 | `v_ffbh_u32`、`v_ffbh_i32` 即 `.shiftamt` 形式，另一形式用 31 减 | 相同 | 无 | ‡ 接入，31 减时保留 -1，64 位 | 取值。`Ops.LeadingZerosExpected`、`Ops.LeadingSignsExpected` |
| `mulWide` | 完整乘积，宽度加倍 | `v_mul_lo_u32` 与 `v_mul_hi_*`，或 `v_mad_u64_u32` †、`v_mad_i64_i32` | 相同 | 低字 | ‡ 接入，16 位 | 取值。`Ops.WideMultiplyExpected` |
| `madLo` | `a * b + c` 回绕 | `v_mul_lo_u32` 加 `v_add_u32` | 相同 | 32 位 | 64 位 | 部分。`MadLoExpected` |
| `madWide` | 完整乘积加宽 `c` | `v_mad_i64_i32`、`v_mad_u64_u32` † | 相同 | 无 | `v_mad_i64_i32` ‡、无符号、16 位 | 取值。`Ops.WideMultiplyExpected` |
| `addc` | 带进位或借位的加减 | `v_add_co_u32`、`v_addc_co_u32`、`v_sub_co_u32`、`v_subb_co_u32`，标志位于 SGPR 对 | 相同 | 无 | ‡ 接入 | 取值。`Ops.CarryExpected` |
| `lop3` | 三输入真值表 | `v_bitop3_b32` †，真值表下标次序相同 | gfx942 没有该指令，用 and、or、xor、not 展开 | 无 | gfx950 等待接入，gfx942 需逐真值表展开 | 未证 |
| `prmt` | 从 `b:a` 选字节，选择子第 3 位复制该字节的符号 | `v_perm_b32` †。选择子 8 至 11 只复制第 1、3、5、7 字节的符号，且高字在第一操作数 | 相同 | 无 | 选择子换算，偶数字节的符号复制需额外指令 | 未证 |
| `addx2` | 两个 16 位半部各自回绕加减 | `v_pk_add_u16`、`v_pk_sub_u16` | 相同 | 无 | ‡ 接入 | 取值。`Ops.HalvesExpected` |
| `shf` | 漏斗移位，分 wrap 与 clamp | `v_alignbit_b32`，左移改用相反的位移量 | 相同 | 无 | ‡ 接入，左移量为 32 的倍数和 clamp | 取值。`Ops.FunnelExpected` |

## 比较与谓词

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 已建模 | 缺少 | 状态 |
| --- | --- | --- | --- | --- | --- | --- |
| `setp` | 有符号与无符号整数比较 | `v_cmp_{lt,eq,le,gt,ne,ge}_{i32,u32}` | 相同 | `v_cmp_gt_i32` | ‡ 其余比较，16 与 64 位，保留非活跃 lane 的谓词 | 部分。`SetpGtExpected`、`Ops.CompareExpected` |
| `fsetp` | 有序与无序浮点比较，可输出相反谓词，打包类型分别比较 | `v_cmp_{lt,eq,...}_f32`、`v_cmp_n*_f32`、`v_cmp_o_f32`、`v_cmp_u_f32` | 相同 | 无 | f32 比较 †，f16、bf16、f64 | 未证。`v_cmp_o/u_f32` 仅有定义 |
| `pbin` | 谓词 and、or、xor | `s_and_b64`、`s_or_b64` †、`s_xor_b64` | 相同 | `s_and_b64` | or、xor ‡，保留非活跃 lane | 部分。`PredAndExpected`、`Ops.NotExpected` |
| `pnot` | 谓词取反 | `s_not_b64`，或与 `EXEC` 做 `s_andn2_b64` † | 相同 | 无 | ‡ 接入，保留非活跃 lane | 取值。`Ops.NotExpected` |

## 浮点

PTX 的浮点语义以精确值陈述，舍入由误差分析处理。AMD 侧 `F32` 直接给出 binary32 结果，两者之间还需误差界。

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 已建模 | 缺少 | 状态 |
| --- | --- | --- | --- | --- | --- | --- |
| `fbin` | add、sub、mul、div、min、max、min.xorsign.abs，类型含 f16、bf16、f64 和打包形式 | `v_add_f32` †、`v_mul_f32` †、`v_sub_f32` †、`v_min_f32`、`v_max_f32` †、`v_pk_*`，除法用 `v_div_scale/fmas/fixup` † | gfx950 另有 bf16 转换指令，两者都没有 bf16 加法 | `v_pk_add_f32`、`v_pk_mul_f32` | 其余类型与运算、`.sat`、误差界 | 取值。`Ops.MinFloatExpected`。IEEE 模式下 signaling NaN 与 PTX 不同 |
| `ffma` | 单次舍入的 `a * b + c` | `v_fma_f32` †、`v_pk_fma_f32`、`v_pk_fma_f16`、`v_fma_f64` | 相同 | `v_pk_fma_f32` | 其余类型、`.sat`、误差界 | 未证 |
| `ffmaMix` | `a`、`b` 为 f16 或 bf16，`c` 为 f32 | f16 用 `v_mad_mix_f32`，手册注明按 FMA 执行。bf16 先转换再 `v_fma_f32` | bf16 转 f32 在 gfx950 有 `v_cvt_f32_bf16`，gfx942 用左移 16 位 | 无 | 全部 | 未证 |
| `fun1` | neg、abs、ex2、lg2、rcp、sqrt、rsqrt、tanh | 符号位运算，`v_exp_f32` †、`v_log_f32` †、`v_rcp_f32` †、`v_sqrt_f32`、`v_rsq_f32`。tanh 无指令，由数学库展开 | opcode 相同 | 无 | 近似函数的误差界。手册给出 `v_exp_f32` 为 1 ULP 并冲刷非正规数 | 未证 |
| `fmax3` | 三者最大值 | `v_max3_f32` †，`.NaN` 形式用 `v_maximum3_f32` | `v_maximum3_f32` 仅 gfx950 | 无 | 接入、`v_max_f32` 语义 | 未证 |
| `cvt` | 整数、浮点互转，四种整数舍入，饱和，窄类型扩展 | `v_cvt_*`、`v_rndne_f32`、`v_trunc_f32`、`v_floor_f32`、`v_ceil_f32`、SDWA 或 `v_bfe_*` | bf16 与 f32 互转仅 gfx950 有专用指令 | 无 | 全部 | 未证 |
| `cvtPack` | 两个 f32 转为打包 f16 或 bf16，`a` 在高半部 | gfx950 用 `v_cvt_pk_f16_f32`、`v_cvt_pk_bf16_f32` †。AMD 的第一操作数在低半部，需交换 | 两条指令 gfx942 都没有。f16 用两次 `v_cvt_f16_f32` 加打包，bf16 用整数舍入序列 | 无 | 全部 | 未证 |
| `cvtFromF8x2` | 两个 fp8 转 f16 | `v_cvt_f32_fp8`、`v_cvt_f32_bf8`、`v_cvt_pk_f32_*`，再转 f16 | 编码不同。gfx942 为 FNUZ，gfx950 为 OCP。gfx950 另有 `v_cvt_scalef32_f16_*` | 无 | 全部，特殊值按架构分别陈述 | 未证 |
| `cvtToF8x2` | 两个 f32 转 fp8，饱和到最大有限值，`a` 在高字节 | `v_cvt_pk_fp8_f32`、`v_cvt_pk_bf8_f32`，饱和由模式位或前置 clamp 控制 | 同上，且饱和行为需按架构核对 | 无 | 全部 | 未证 |

## 跨 lane 与同步

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 已建模 | 缺少 | 状态 |
| --- | --- | --- | --- | --- | --- | --- |
| `bar` | 16 个命名 barrier，可只到达，可指定线程数，已退出的 warp 不计入 | 整个 workgroup 用 `s_barrier`，之前用 `s_waitcnt`。LLVM 文档说明 GFX6 至 GFX11 只有一个 barrier 对象，到达与等待不可分开。官方 OPUS 流水线按 wave 编号多执行一次 `s_barrier` 来错开两组 wave | 相同。命名 barrier 自 gfx1250 起 | `s_barrier` | 分组与只到达的组合实现。模型的 `release` 要求全部 wave 到达，手册规定只等存活的 wave | 部分。`BarrierExpected` |
| `warpSync` | 掩码内未退出的 lane 会合，此前的访存对成员可见 | lane 共用一个 PC，再加 `s_waitcnt vmcnt(0) lgkmcnt(0)` | 相同 | 全部 | 成员 lane 在该处全部活跃，由程序的 `EXEC` 证明给出 | 部分。`WarpSyncExpected` |
| `shfl` | idx、bfly、up、down 四种模式，范围检查谓词，越界时取自身 | 固定模式用 DPP，跨行用 `v_permlane32_swap_b32` †。任意下标用 `v_readlane_b32` † 循环或 `ds_bpermute_b32` | `v_permlane16/32_swap_b32` 仅 gfx950 | `quad_perm`、`row_ror`、`row_half_mirror` | up、down、idx，距离 4、16、32，谓词 | 部分。`ButterflyExpected`，距离 1、2、3、7、8 |
| `elect` | 在掩码内选一个 lane，各 lane 得到其编号 | `s_ff1_i32_b64` 取 `EXEC` 最低位，再与 `v_mbcnt` 比较 | 相同 | `v_readfirstlane_b32` | `s_ff1_i32_b64`、`v_mbcnt_lo/hi` | 未证 |
| `vote` | 成员谓词的全部、任一、一致 | `s_and_b64` 与 `EXEC`，`s_cmp_eq_u32` 或 `SCC`，`s_cselect_b64` | 相同 | 全部 | 结果写入全部 64 位，需保留非活跃 lane。32 lane 分组 | 部分。`VoteExpected` |
| `ballot` | 每个成员一位，不参与者为 0 | `s_and_b64` 与 `EXEC` | 相同 | 全部 | 结果为 64 位标量。PTX 的 32 位逐线程结果需按半个 wave 选择 | 部分。`BallotExpected` |
| `redux` | 成员的 add、min、max、and、or、xor，f32 的 min、max | DPP 逐级归约，再用 `v_readlane_b32` † 或 gfx950 的 `v_permlane32_swap_b32` † 合并各行 | 跨行交换仅 gfx950 有 | 行内归约 | 四行合并、min、max、xor、部分活跃时的单位元 | 部分。`ReduceRowExpected` |
| `trap` | kernel 中止 | `s_trap 2`，需 trap handler | 相同，SOPP 18 | 无 | `Effect.fault` 已有，缺解码 | 未证 |
| `noEffect` | nanosleep、membar、prefetch、griddepcontrol 等，对模型状态无影响 | `s_nop`、`s_sleep` 或省略。membar 用 `s_waitcnt` 加缓存写回与失效 | 作用域位的编码需按架构核对 | `s_nop`、`s_waitcnt` | membar 的缓存操作 | 部分。`NoEffectExpected`、`WarpSyncExpected` |
| `bra` | 跳到目标，可带守卫 | `s_branch`。守卫一致时用 `s_cbranch_*` †，不一致时改写 `EXEC` | 相同 | `s_branch` | 条件分支与 `EXEC` 保存恢复 | 部分。`BranchExpected` |
| `ret` | 线程退出，可带守卫 | 全部 lane 退出用 `s_endpgm`，部分退出用 `EXEC` 屏蔽到末尾 | 相同 | `s_endpgm` | 部分 lane 退出 | 部分。`ReturnExpected` |

## 异步拷贝

gfx942 与 gfx950 的 MUBUF 有 `LDS` 位，可从 global 直接读入 LDS，由 `vmcnt` 计数。`csrc/include/opus/opus.hpp` 的 `_async_load` 在这两个架构上使用它，`csrc/opus_gemm/include/gfx950` 有 31 个文件调用。Triton 的 FA2 则先读入 VGPR 再写 LDS，`attn_fwd` 在 `s_barrier` 前逐个执行 `s_waitcnt vmcnt(n)`。

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 已建模 | 缺少 | 状态 |
| --- | --- | --- | --- | --- | --- | --- |
| `cpAsync` | 异步拷贝 4、8、16 字节到共享内存，`srcSize` 之后补零 | `buffer_load_dword ... lds`，或 `buffer_load` 加 `ds_write` | LDS 直读每次最多 4 字节，gfx950 另有 12 和 16 字节 | 两步形式的两条指令 | LDS 直读，补零，两步形式的组合证明 | 部分。`LoadGlobalExpected`、`StoreSharedExpected` |
| `cpAsyncCommit` | 把未提交的拷贝归为一组 | 无指令。编译器记录每组的访存条数 | 相同 | 不需要 | 组号到条数的对应 | 部分。`WaitGroupExpected` |
| `cpAsyncWait` | 等到只剩最近 `n` 组 | `s_waitcnt vmcnt(N)`，`N` 为最近 `n` 组的访存条数。vmem 按序完成 | 相同 | `waitcnt` | 组号对应。消费者在其他 wave 时还需 `s_barrier` | 部分。`WaitGroupExpected` |
| `cpAsyncWaitAll` | 等全部拷贝完成 | `s_waitcnt vmcnt(0)` | 相同 | `waitcnt` | 同上 | 部分。`WaitGroupExpected` |
| `cpAsyncArrive` | 拷贝完成后在 mbarrier 上到达 | `s_waitcnt` 后 `s_barrier` | 相同 | 两条指令 | mbarrier 相位与 barrier 轮次的对应 | 部分。`WaitGroupExpected`、`BarrierExpected` |
| `bulkReduce` | 共享内存逐元素归约到 global | `ds_read` 后 `buffer_atomic_*` 或 `global_atomic_*` | 相同 | `dsRead32` | 原子操作 | 未证 |
| `bulkStore` | 共享内存异步拷贝到 global | `ds_read` 后 `buffer_store_*`。没有 LDS 到 global 的直写 | 相同 | `dsRead32`、`bufferStore` | 组合证明 | 部分。`LoadSharedExpected`、`StoreGlobalExpected` |
| `bulkCommit` | 把未提交的 bulk 操作归为一组 | 同 `cpAsyncCommit` | 相同 | 不需要 | 同上 | 部分。`WaitGroupExpected` |
| `bulkWait` | 等到只剩最近 `n` 组 | 同 `cpAsyncWait`，写操作也计入 `vmcnt` | 相同 | `waitcnt` | 同上 | 部分。`WaitGroupExpected` |

## mbarrier、TMA 与 cluster

除 `clusterArrive` 行列出的 GWS 外，CDNA3 与 CDNA4 手册的指令索引中没有下列机制的对应指令。AITER 的 `opus.hpp` 用 `__gfx1250__` 或 `__gfx1250_strict__` 宏限定 cluster 编号，用同一组宏限定命名 barrier 和 cluster barrier 的设备端代码。FlyDSL 的 tensor 搬运封装在 `tdm_ops_gfx1250.py`。多架构文件 `moe_fused_route_quant_scatter.py` 和 `radix_topk_one_block.py` 也导入该封装，它们在 gfx942、gfx950 上是否进入这些分支尚未逐一追踪。gfx950 OPUS 文件中的 “cluster store” 指把一组 tile 写回显存，与硬件 cluster 无关。

| 行 | PTX 行为 | 官方 AMD kernel 的做法 | gfx942 与 gfx950 | 状态 |
| --- | --- | --- | --- | --- |
| `mbarInit` | 在共享内存建立计数对象 | 不需要对象，`s_barrier` 由硬件初始化 | 相同 | 无对应 |
| `mbarArrive` | 计数减少，可能完成一个相位 | `s_barrier` 同时到达并等待 | 相同 | 无对应 |
| `mbarExpectTx` | 登记待到达的字节数 | 由发起 wave 的 `vmcnt` 计数代替 | 相同 | 无对应 |
| `mbarInval` | 结束对象 | 不需要 | 相同 | 无对应 |
| `mbarTryWaitParity` | 测试相位是否完成 | `s_waitcnt` 后 `s_barrier`，没有测试形式 | 相同 | 无对应 |
| `cpAsyncBulk` | 由 DMA 拷贝一段到共享内存并完成 tx | 各 lane 的 `buffer_load ... lds` 或先读后写，见 `cpAsync` | 见 `cpAsync` | 无对应 |
| `tmaLoad` | 按张量描述读取一块，越界补零，可多播 | 各 lane 计算地址后 `buffer_load`，raw buffer 越界读得 0 | 相同 | 无对应 |
| `tmaStore` | 按张量描述写一块，越界丢弃 | 各 lane 计算地址后 `buffer_store`，raw buffer 越界写丢弃 | 相同 | 无对应 |
| `fenceProxyAsync` | 普通访存与异步代理的次序 | 没有独立代理，`s_waitcnt` 即可 | 相同 | 无对应 |
| `cpAsyncBulkCluster` | 拷贝到 cluster 内其他 CTA 的共享内存 | 无。LDS 只在本 workgroup 内可见 | 相同 | 无对应 |
| `mapa` | cluster 内其他 CTA 的共享地址 | 无 | 相同 | 无对应 |
| `clusterArrive` | 到达 cluster barrier | 无跨 workgroup barrier。`DS_GWS_BARRIER` 仅见于 CDNA3 手册，AITER 未使用 | gfx950 手册没有 GWS | 无对应 |
| `clusterWait` | 等待 cluster barrier | 同上 | 同上 | 无对应 |
| `clcTryCancel` | 取消尚未启动的 cluster 并取得其编号 | `_triton_kernels/gemm/grouped/gmm.py` 用 `atomic_add` 领取 tile 编号，效果相近但不取消启动 | 相同 | 无对应 |
| `clcIsCanceled` | 应答是否取消了 cluster | 比较领取到的编号与总数 | 相同 | 无对应 |
| `clcFirstCtaid` | 被取消 cluster 的首个 CTA 坐标 | 由领取到的编号计算 | 相同 | 无对应 |

## 矩阵

AMD 的矩阵单元按 wave64 组织，由 `v_mfma_*` 从 VGPR 读取，累加器在 VGPR 或 AGPR。没有从 LDS 或专用存储直接取操作数的形式。

| 行 | PTX 行为 | AMD 对应 | gfx942 与 gfx950 | 缺少 | 状态 |
| --- | --- | --- | --- | --- | --- |
| `ldmatrix` | 每 lane 一个行地址，读 8x8 的 b16 矩阵并分发，可转置 | `ds_read_b64` 与 `ds_read_b128` † 逐 lane 读取，转置用 `ds_read_b64_tr_b16` † | 转置读取仅 gfx950 | 接入，布局置换 | 未证 |
| `stmatrix` | 逆操作 | `ds_write_b64`、`ds_write_b128` †、`ds_write_b16` † 逐 lane 写入 | 相同 | 接入，布局置换 | 未证 |
| `mmaSync` | 16x8 乘加，f16、bf16、tf32，累加器 f32 或 f16 | `v_mfma_f32_16x16x16_*`、`v_mfma_f32_32x32x8_*`，gfx950 另有 `v_mfma_f32_32x32x16_bf16` † | tf32 对应的 `xf32` 仅 CDNA3 手册有。gfx950 用 f32 MFMA | 接入，lane 到元素的映射，误差界 | 未证 |
| `wgmma` | 64xN 乘加，操作数在共享内存或寄存器，异步 | 先 `ds_read` 到 VGPR，再 `v_mfma_*`，含 fp8 与 `v_mfma_i32_*` | fp8 编码不同，见 `cvtFromF8x2` | 同上，并需按 64 行拼接 | 未证 |
| `wgmmaFence` | 建立寄存器访问次序 | 硬件互锁与编译器插入的 `s_nop` | 等待周期表需按架构核对 | MFMA 的等待规则 | 未证 |
| `wgmmaCommit` | 归组 | MFMA 为顺序发出，不需要归组 | 相同 | 见 `wgmmaFence` | 未证 |
| `wgmmaWait` | 等待组完成 | 同 `wgmmaFence` | 同上 | 同上 | 未证 |
| `tcMma` | 结果写入 tensor memory，含块缩放 | gfx950 用 `v_mfma_scale_f32_16x16x128_f8f6f4` 与 `32x32x64` 形式，累加器在 VGPR 或 AGPR | gfx942 没有块缩放和 fp4、fp6 | 接入，布局，缩放语义 | 未证 |
| `tcAlloc` | 分配 tensor memory 列 | 无 tensor memory，AGPR 由编译器静态分配 | 相同 | 无可陈述的动态分配 | 无对应 |
| `tcDealloc` | 释放列 | 同上 | 相同 | 同上 | 无对应 |
| `tcRelinquish` | 放弃分配许可 | 同上 | 相同 | 同上 | 无对应 |
| `tcCommit` | 此前的矩阵运算完成后到达 mbarrier | 无异步矩阵单元，`s_barrier` | 相同 | 同 `mbarArrive` | 无对应 |
| `tcCp` | 共享内存拷贝到 tensor memory | `ds_read` 到 VGPR，缩放系数同此 | 相同 | 无目标存储 | 无对应 |
| `tcLd` | tensor memory 读到寄存器 | `v_accvgpr_read_b32` † | 相同 | 无目标存储 | 无对应 |
| `tcSt` | 寄存器写到 tensor memory | `v_accvgpr_write_b32` † | 相同 | 无目标存储 | 无对应 |
| `tcWait` | 等待读写完成 | 不需要 | 相同 | 无目标存储 | 无对应 |

## 待接入的 opcode

下列 opcode 不在两个待扩展的 kernel 中，编号在两份手册中相同，单 lane 语义见 `Ops.lean`。

| 编码与章节 | opcode |
| --- | --- |
| SOP2 12.1 | `s_xor_b64` 17 |
| SOP1 12.3 | `s_not_b64` 5 |
| VOP2 12.7 | `v_min_f32` 10、`v_min_i32` 12、`v_max_i32` 13、`v_min_u32` 14、`v_max_u32` 15、`v_ashrrev_i32` 17、`v_add_co_u32` 25、`v_sub_co_u32` 26、`v_addc_co_u32` 28、`v_subb_co_u32` 29、`v_sub_u32` 53 |
| VOP1 12.8 | `v_not_b32` 43、`v_ffbh_u32` 45、`v_ffbh_i32` 47 |
| VOPC 12.9 | `v_cmp_o_f32` 71、`v_cmp_u_f32` 72、`v_cmp_{lt,eq,le,gt,ne,ge}_i32` 193 至 198、`v_cmp_{lt,eq,le,gt,ne,ge}_u32` 201 至 206 |
| VOP3P 12.10 | `v_pk_add_u16` 10、`v_pk_sub_u16` 11 |
| VOP3 12.11 | `v_bfe_u32` 456、`v_bfi_b32` 458、`v_alignbit_b32` 462、`v_mad_i64_i32` 489、`v_mul_hi_u32` 646、`v_mul_hi_i32` 647、`v_bcnt_u32_b32` 651、`v_lshlrev_b64` 655、`v_lshrrev_b64` 656、`v_ashrrev_i64` 657 |

还需要但尚未定义语义的有 `s_trap` 18、`s_ff1_i32_b64` 17、`v_mbcnt_lo/hi_u32_b32` 652 与 653、`v_bfm_b32` 659、操作数 `src_shared_base` 235、MUBUF 的 `LDS` 位、各类原子操作、`flat` 与 `global` 编码。
