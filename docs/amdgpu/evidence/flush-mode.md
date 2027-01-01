# `FLOAT_DENORM_MODE_32 = 0` 下的指令语义

CK 与 AITER 汇编 kernel 的描述符把 binary32 设为非规格化数清零。本页记录该模式对每类指令的影响、手册依据和设备记录，对应 [DecodeMode.lean](../../../lean/AMDGPU/Frontend/DecodeMode.lean) 的 `flushed`。

章节号取自 CDNA3 和 CDNA4 ISA 手册，两者不同时分别写出。设备记录在 [isa-gfx942.json](shared/isa-gfx942.json) 和 [isa-gfx950.json](shared/isa-gfx950.json)，用例名以 `_flush` 结尾。

## 官方对象中的模式

127 份不重复文件的描述符，舍入均为最近偶数，binary16 和 binary64 均保留非规格化数，`FP16_OVFL` 均为 0。

| `MODE` 初值 | denorm32 | DX10_CLAMP、IEEE | 来源 | gfx950 kernel 数 | gfx942 kernel 数 |
| --- | ---: | ---: | --- | ---: | ---: |
| `0x3c0` | 0 | 1、1 | CK | 327 | 327 |
| `0x0c0` | 0 | 0、0 | AITER 汇编 | 12 | 10 |
| `0x3f0` | 3 | 1、1 | AITER Triton | 37 | 35 |

`IEEE` 或 `DX10_CLAMP` 为 0 时，解码器拒绝结果依赖它们的 min、max、max3 和 clamp，错误给出字的位置。

## 总则

6.4 节：`FP_DENORM` 为 0 时 “Flush input and output denorms”，低两位管 binary32，高两位管 binary64 和 binary16。第 12 章开头：“Rounding and Denormal modes apply to all floating-point operations unless otherwise specified”。

## 逐条核对

| 指令 | 模型 | 手册 | 设备用例 |
| --- | --- | --- | --- |
| `v_add`、`v_sub`、`v_subrev`、`v_mul`、`v_ldexp`、`v_fma`、`v_fmac`、`v_fmamk` `_f32`，`v_pk_add`、`v_pk_mul`、`v_pk_fma` `_f32` | 操作数和结果清零 | 总则 | 两架构通过 |
| `v_floor`、`v_ceil`、`v_trunc`、`v_rndne` `_f32` | 操作数清零 | 总则 | 两架构通过 |
| `v_max`、`v_min`、`v_max3` `_f32` | 返回清零后的操作数 | 总则。返回值是否清零未单独写明 | 两架构通过 |
| `v_cmp_*_f32` | 比较前清零 | 总则 | 两架构通过 |
| `v_div_scale`、`v_div_fmas`、`v_div_fixup` `_f32` | 普通操作数同总则，非规格化操作数或结果由 `Device.divFlushed` 给出，不作断言 | 总则，步骤细节未写 | 普通操作数通过 |
| `v_cvt_f32_f64`、`v_cvt_f64_f32` | binary32 一侧清零 | 总则 | 两架构通过 |
| `v_cvt_pk_bf16_f32`（gfx950） | 操作数清零后舍入 | 未写明，见下 | gfx950 通过 |
| `v_cvt_f16_f32`、`v_cvt_f32_f16` | 与 denorm32 无关 | 清零由 binary64、binary16 一侧的模式决定。前者的 binary32 操作数未写明 | 两架构通过 |
| `v_cvt_i32_f32`、`v_cvt_u32_f32`、`v_cvt_f32_i32`、`v_cvt_f32_u32` | 与模式无关 | 未单独写明。非规格化数截断后为 0，两种读法结果相同 | 两架构通过 |
| `v_exp`、`v_log`、`v_rcp`、`v_rsq`、`v_sqrt` `_f32` | 任何模式都清零 | 条目写明 “denormals are flushed” | 两架构通过 |
| `v_mfma_f32_*_f32` | 因子清零，加数和结果保留 | 7.3（CDNA4 7.4）节写明 | 因子没有非规格化数 |
| `v_mfma_f32_*` 的 F16、BF16、FP8 | 与模式无关 | 同上节：忽略 `MODE.denorm` | 两架构通过 |
| `global_atomic_add_f32` | 保留 | 9.2.2 节的表写明清零，与两台设备不符 | 两架构均保留 |
| `v_add_f32_dpp`、`v_subrev_f32_dpp` | DPP 选出的操作数、另一操作数和结果清零。无有效来源的 lane 在 bound control 为 0 时保持原值，为 1 时以零参与运算 | 总则和 DPP 一节 | gfx942 的 `v_add_dpp_flush`、`v_*_dpp_keep_flush` 通过，gfx950 待跑 |
| `v_fma_mix_f32` | binary32 操作数和结果清零，binary16 操作数保留 | 总则。binary16 由其自身的模式位决定 | gfx942 的 `v_fma_mix_f32_flush` 通过，gfx950 待跑 |
| LDS 浮点加、带 scale 的 FP8 转换、`v_cvt_f32_bf16` | 拒绝，给出位置 | LDS 加和 FP8 转换写明按 `MODE`。`v_cvt_f32_bf16` 未写明 | 无 |
| 结果或操作数为浮点的 SDWA（舍入、`v_cvt_f32_bf16`、`v_cvt_pk_bf16_f32`、浮点比较） | 拒绝，给出位置 | 总则，没有设备记录 | 无 |
| binary16 和 binary64 运算、`v_cmp_*_u16`、BF16 的原子加 | 与 denorm32 无关 | 6.4 节，9.2.2 节的表把 `PK_ADD_BF16` 归入 binary16 一侧 | 保留模式下通过 |

[ModeSpec.lean](../../../lean/AMDGPU/Frontend/ModeSpec.lean) 的 `flushRule` 独立写出本表，`dependsOnIeee` 和 `overflowRule` 写出 `IEEE`、`DX10_CLAMP` 为 0 和 `FP16_OVFL` 为 1 时的规则，`indexRule` 写出 `GPR_IDX_EN` 为 1 时的规则。四者逐一列出 `Instr` 的每个构造子，新增构造子时须补充规则才能编译。`in_mode_expected` 证明解码器对任意模式和任意指令给出的结果与它们相同，没有规则的模式一律拒绝。

官方对象不含 `v_mad_f32`，两份 ISA 也没有这条 VOP3 指令。整数的 `v_mad_*` 与模式无关。

binary32 矩阵积在该模式下是单独的 `MatrixFormat.f32Flush`。`matrixDot` 写出手册的数值，`AlignedMatrix` 和 Numerics 的误差界不包含它，因为还没有非规格化因子的实测。

### `v_cvt_pk_bf16_f32`

CDNA4 条目只给出舍入到最近偶数的伪代码，没有写清零。按总则应清零，按 7.4 节 “All instructions that take floats whose size is less than 32-bits (F16, BF16, …) ignore MODE.denorm” 则可读成不清零，但该节只讲矩阵指令。gfx950 的 `v_cvt_pk_bf16_flush` 用 `s_setreg_imm32_b32` 切换模式，512 个 lane 中的非规格化操作数全部变为同号零。模型采用这个结果。

`dq_convert` 因此对非规格化输入给出零，[DqConvertCompose.lean](../../../specs/AMDGPU/AITER/DqConvertCompose.lean) 的绝对误差项从 `2^-134` 改为 `2^-126`。

## 需要的设备用例

现有 `_flush` 用例都在运行中切换 `MODE`，`isa_launch.py` 只用 `0x3f0` 启动。以下用例应由描述符直接以 `0x3c0` 和 `0x0c0` 启动，gfx942 和 gfx950 各一次。

1. `isa_launch.py`：两种描述符启动后 `MODE` 的值分别为 `0x3c0` 和 `0x0c0`。
2. `v_cvt_pk_bf16_f32`（仅 gfx950）：两个操作数取正负非规格化数、最大非规格化数、最小规格化数。
3. `v_mfma_f32_16x16x4_f32` 和 `32x32x2_f32`：非规格化因子乘大数，非规格化加数，以及非规格化结果。预期因子清零，加数和结果保留。
4. `v_max`、`v_min`、`v_max3` `_f32`：两个操作数都是非规格化数，区分返回原值与返回零。
5. `v_cvt_f16_f32`：非规格化操作数，预期同号零。
6. `v_mul_f32`、`v_fma_f32`：舍入后恰为 `2^-126` 的结果，即 `Device.tiny`。
7. `v_div_scale`、`v_div_fmas`、`v_div_fixup` `_f32`：非规格化操作数和结果，即 `Device.divFlushed`。
8. `ds_add_f32`、`ds_add_rtn_f32`：非规格化操作数和结果。目前解码器拒绝。
9. gfx950 的带 scale FP8 转换：非规格化 binary32 操作数。目前解码器拒绝。
10. `0x0c0` 下的 `v_max`、`v_min` `_f32`：signaling NaN 操作数。目前解码器拒绝。
