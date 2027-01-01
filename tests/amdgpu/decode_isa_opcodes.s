// Opcodes the decoder supports beyond the captured kernels. Input of test_decode_isa.py.
s_trap 2
s_waitcnt 0
s_waitcnt expcnt(0)
s_waitcnt vmcnt(1) expcnt(3)
s_waitcnt vmcnt(0) lgkmcnt(0) expcnt(6)
s_not_b64 s[2:3], vcc
s_not_b64 s[2:3], -1
s_ff1_i32_b64 s4, exec
s_ff1_i32_b64 s4, 0
s_xor_b64 s[2:3], s[4:5], -1
v_not_b32 v1, v2
v_not_b32 v1, s2
v_not_b32 v1, 0x12345678
v_not_b32_e64 v1, v2
v_mov_b32_e64 v1, s2
v_ffbh_u32 v1, v2
v_ffbh_i32 v1, v2
v_ffbh_i32_e64 v1, -1
v_min_f32 v1, v2, v3
v_min_f32 v1, -v2, s3
v_max_f32 v1, v2, s3
v_min_i32 v1, v2, v3
v_max_i32 v1, 64, v3
v_min_u32 v1, v2, s3
v_max_u32 v1, v2, v3
v_ashrrev_i32 v1, 31, v3
v_ashrrev_i32 v1, v2, s3
v_sub_u32 v1, 0, v3
v_sub_u32 v1, v3, s3
v_lshlrev_b32 v1, v3, 1
v_add_co_u32 v1, vcc, v2, v3
v_add_co_u32 v1, s[4:5], v2, s6
v_sub_co_u32 v1, vcc, 0x12345, v3
v_sub_co_u32 v1, s[4:5], v2, v3
v_addc_co_u32 v1, vcc, 0, v3, vcc
v_addc_co_u32 v1, s[4:5], v2, 0, s[6:7]
v_subb_co_u32 v1, vcc, v2, v3, vcc
v_subb_co_u32 v1, s[4:5], v2, v3, vcc
v_cmp_u_f32 vcc, v1, v2
v_cmp_u_f32 s[4:5], v1, s2
v_cmp_lt_i32 vcc, v1, v2
v_cmp_eq_i32 vcc, v1, v2
v_cmp_le_i32 vcc, v1, v2
v_cmp_ne_i32 s[4:5], v1, v2
v_cmp_ge_i32 vcc, 5, v2
v_cmp_lt_u32 vcc, v1, v2
v_cmp_eq_u32 vcc, v1, v2
v_cmp_le_u32 vcc, v1, v2
v_cmp_gt_u32 s[4:5], v1, v2
v_cmp_ne_u32 vcc, 0x80, v2
v_cmp_ge_u32 vcc, v1, v2
v_pk_add_u16 v1, v2, v3
v_pk_add_u16 v1, s2, v3
v_pk_sub_u16 v1, v2, v3
v_bfe_u32 v1, v2, 8, 5
v_bfi_b32 v1, v2, v3, v4
v_bfi_b32 v1, s2, v3, v4
v_alignbit_b32 v1, v2, v3, v4
v_alignbit_b32 v1, v2, v3, 7
v_mad_i64_i32 v[2:3], s[4:5], v4, v5, v[6:7]
v_mad_i64_i32 v[2:3], vcc, v4, 3, v[6:7]
v_mul_hi_u32 v1, v2, v3
v_mul_hi_i32 v1, v2, s3
v_bcnt_u32_b32 v1, v2, 0
v_mbcnt_lo_u32_b32 v1, -1, 0
v_mbcnt_hi_u32_b32 v1, exec_hi, v1
v_bfm_b32 v1, 5, v2
v_lshlrev_b64 v[2:3], 3, v[4:5]
v_lshlrev_b64 v[2:3], v1, s[4:5]
v_lshrrev_b64 v[2:3], v1, v[4:5]
v_ashrrev_i64 v[2:3], s1, v[4:5]
v_ashrrev_i64 v[2:3], v1, -1
s_mov_b64 s[2:3], src_shared_base
global_load_dword v6, v[2:3], off offset:-16
global_load_dword v6, v4, s[2:3] offset:20
flat_load_dword v6, v[2:3] offset:4095
buffer_load_dword v6, v2, s[4:7], 0 offen offset:4
global_load_dwordx2 v[6:7], v[2:3], off offset:-16
global_load_dwordx2 v[6:7], v4, s[2:3] offset:20
flat_load_dwordx2 v[6:7], v[2:3] offset:4095
buffer_load_dwordx2 v[6:7], v2, s[4:7], 0 offen offset:4
global_load_dwordx3 v[6:8], v[2:3], off offset:-16
global_load_dwordx3 v[6:8], v4, s[2:3] offset:20
flat_load_dwordx3 v[6:8], v[2:3] offset:4095
buffer_load_dwordx3 v[6:8], v2, s[4:7], 0 offen offset:4
global_load_dwordx4 v[6:9], v[2:3], off offset:-16
global_load_dwordx4 v[6:9], v4, s[2:3] offset:20
flat_load_dwordx4 v[6:9], v[2:3] offset:4095
buffer_load_dwordx4 v[6:9], v2, s[4:7], 0 offen offset:4
global_load_ubyte v6, v[2:3], off offset:-16
global_load_ubyte v6, v4, s[2:3] offset:20
flat_load_ubyte v6, v[2:3] offset:4095
buffer_load_ubyte v6, v2, s[4:7], 0 offen offset:4
global_load_sbyte v6, v[2:3], off offset:-16
global_load_sbyte v6, v4, s[2:3] offset:20
flat_load_sbyte v6, v[2:3] offset:4095
buffer_load_sbyte v6, v2, s[4:7], 0 offen offset:4
global_load_ushort v6, v[2:3], off offset:-16
global_load_ushort v6, v4, s[2:3] offset:20
flat_load_ushort v6, v[2:3] offset:4095
buffer_load_ushort v6, v2, s[4:7], 0 offen offset:4
global_load_sshort v6, v[2:3], off offset:-16
global_load_sshort v6, v4, s[2:3] offset:20
flat_load_sshort v6, v[2:3] offset:4095
buffer_load_sshort v6, v2, s[4:7], 0 offen offset:4
global_load_ubyte_d16 v6, v[2:3], off offset:-16
global_load_ubyte_d16 v6, v4, s[2:3] offset:20
flat_load_ubyte_d16 v6, v[2:3] offset:4095
buffer_load_ubyte_d16 v6, v2, s[4:7], 0 offen offset:4
global_load_ubyte_d16_hi v6, v[2:3], off offset:-16
global_load_ubyte_d16_hi v6, v4, s[2:3] offset:20
flat_load_ubyte_d16_hi v6, v[2:3] offset:4095
buffer_load_ubyte_d16_hi v6, v2, s[4:7], 0 offen offset:4
global_load_sbyte_d16 v6, v[2:3], off offset:-16
global_load_sbyte_d16 v6, v4, s[2:3] offset:20
flat_load_sbyte_d16 v6, v[2:3] offset:4095
buffer_load_sbyte_d16 v6, v2, s[4:7], 0 offen offset:4
global_load_sbyte_d16_hi v6, v[2:3], off offset:-16
global_load_sbyte_d16_hi v6, v4, s[2:3] offset:20
flat_load_sbyte_d16_hi v6, v[2:3] offset:4095
buffer_load_sbyte_d16_hi v6, v2, s[4:7], 0 offen offset:4
global_load_short_d16 v6, v[2:3], off offset:-16
global_load_short_d16 v6, v4, s[2:3] offset:20
flat_load_short_d16 v6, v[2:3] offset:4095
buffer_load_short_d16 v6, v2, s[4:7], 0 offen offset:4
global_load_short_d16_hi v6, v[2:3], off offset:-16
global_load_short_d16_hi v6, v4, s[2:3] offset:20
flat_load_short_d16_hi v6, v[2:3] offset:4095
buffer_load_short_d16_hi v6, v2, s[4:7], 0 offen offset:4
global_store_dword v[2:3], v6, off offset:4095
global_store_dword v4, v6, s[2:3]
flat_store_dword v[2:3], v6
buffer_store_dword v6, v2, s[4:7], 0 offen
global_store_dwordx2 v[2:3], v[6:7], off offset:4095
global_store_dwordx2 v4, v[6:7], s[2:3]
flat_store_dwordx2 v[2:3], v[6:7]
buffer_store_dwordx2 v[6:7], v2, s[4:7], 0 offen
global_store_dwordx3 v[2:3], v[6:8], off offset:4095
global_store_dwordx3 v4, v[6:8], s[2:3]
flat_store_dwordx3 v[2:3], v[6:8]
buffer_store_dwordx3 v[6:8], v2, s[4:7], 0 offen
global_store_dwordx4 v[2:3], v[6:9], off offset:4095
global_store_dwordx4 v4, v[6:9], s[2:3]
flat_store_dwordx4 v[2:3], v[6:9]
buffer_store_dwordx4 v[6:9], v2, s[4:7], 0 offen
global_store_byte v[2:3], v6, off offset:4095
global_store_byte v4, v6, s[2:3]
flat_store_byte v[2:3], v6
buffer_store_byte v6, v2, s[4:7], 0 offen
global_store_byte_d16_hi v[2:3], v6, off offset:4095
global_store_byte_d16_hi v4, v6, s[2:3]
flat_store_byte_d16_hi v[2:3], v6
buffer_store_byte_d16_hi v6, v2, s[4:7], 0 offen
global_store_short v[2:3], v6, off offset:4095
global_store_short v4, v6, s[2:3]
flat_store_short v[2:3], v6
buffer_store_short v6, v2, s[4:7], 0 offen
global_store_short_d16_hi v[2:3], v6, off offset:4095
global_store_short_d16_hi v4, v6, s[2:3]
flat_store_short_d16_hi v[2:3], v6
buffer_store_short_d16_hi v6, v2, s[4:7], 0 offen
global_atomic_swap v[2:3], v6, off
global_atomic_swap v1, v[2:3], v6, off sc0
global_atomic_swap v1, v4, v6, s[2:3] offset:8 sc0
flat_atomic_swap v[2:3], v6
flat_atomic_swap v1, v[2:3], v6 sc0
buffer_atomic_swap v6, v2, s[4:7], 0 offen
buffer_atomic_swap v6, v2, s[4:7], 0 offen sc0
global_atomic_cmpswap v[2:3], v[6:7], off
global_atomic_cmpswap v1, v[2:3], v[6:7], off sc0
global_atomic_cmpswap v1, v4, v[6:7], s[2:3] offset:8 sc0
flat_atomic_cmpswap v[2:3], v[6:7]
flat_atomic_cmpswap v1, v[2:3], v[6:7] sc0
buffer_atomic_cmpswap v[6:7], v2, s[4:7], 0 offen
buffer_atomic_cmpswap v[6:7], v2, s[4:7], 0 offen sc0
global_atomic_add v[2:3], v6, off
global_atomic_add v1, v[2:3], v6, off sc0
global_atomic_add v1, v4, v6, s[2:3] offset:8 sc0
flat_atomic_add v[2:3], v6
flat_atomic_add v1, v[2:3], v6 sc0
buffer_atomic_add v6, v2, s[4:7], 0 offen
buffer_atomic_add v6, v2, s[4:7], 0 offen sc0
global_atomic_sub v[2:3], v6, off
global_atomic_sub v1, v[2:3], v6, off sc0
global_atomic_sub v1, v4, v6, s[2:3] offset:8 sc0
flat_atomic_sub v[2:3], v6
flat_atomic_sub v1, v[2:3], v6 sc0
buffer_atomic_sub v6, v2, s[4:7], 0 offen
buffer_atomic_sub v6, v2, s[4:7], 0 offen sc0
global_atomic_smin v[2:3], v6, off
global_atomic_smin v1, v[2:3], v6, off sc0
global_atomic_smin v1, v4, v6, s[2:3] offset:8 sc0
flat_atomic_smin v[2:3], v6
flat_atomic_smin v1, v[2:3], v6 sc0
buffer_atomic_smin v6, v2, s[4:7], 0 offen
buffer_atomic_smin v6, v2, s[4:7], 0 offen sc0
global_atomic_umin v[2:3], v6, off
global_atomic_umin v1, v[2:3], v6, off sc0
global_atomic_umin v1, v4, v6, s[2:3] offset:8 sc0
flat_atomic_umin v[2:3], v6
flat_atomic_umin v1, v[2:3], v6 sc0
buffer_atomic_umin v6, v2, s[4:7], 0 offen
buffer_atomic_umin v6, v2, s[4:7], 0 offen sc0
global_atomic_smax v[2:3], v6, off
global_atomic_smax v1, v[2:3], v6, off sc0
global_atomic_smax v1, v4, v6, s[2:3] offset:8 sc0
flat_atomic_smax v[2:3], v6
flat_atomic_smax v1, v[2:3], v6 sc0
buffer_atomic_smax v6, v2, s[4:7], 0 offen
buffer_atomic_smax v6, v2, s[4:7], 0 offen sc0
global_atomic_umax v[2:3], v6, off
global_atomic_umax v1, v[2:3], v6, off sc0
global_atomic_umax v1, v4, v6, s[2:3] offset:8 sc0
flat_atomic_umax v[2:3], v6
flat_atomic_umax v1, v[2:3], v6 sc0
buffer_atomic_umax v6, v2, s[4:7], 0 offen
buffer_atomic_umax v6, v2, s[4:7], 0 offen sc0
global_atomic_and v[2:3], v6, off
global_atomic_and v1, v[2:3], v6, off sc0
global_atomic_and v1, v4, v6, s[2:3] offset:8 sc0
flat_atomic_and v[2:3], v6
flat_atomic_and v1, v[2:3], v6 sc0
buffer_atomic_and v6, v2, s[4:7], 0 offen
buffer_atomic_and v6, v2, s[4:7], 0 offen sc0
global_atomic_or v[2:3], v6, off
global_atomic_or v1, v[2:3], v6, off sc0
global_atomic_or v1, v4, v6, s[2:3] offset:8 sc0
flat_atomic_or v[2:3], v6
flat_atomic_or v1, v[2:3], v6 sc0
buffer_atomic_or v6, v2, s[4:7], 0 offen
buffer_atomic_or v6, v2, s[4:7], 0 offen sc0
global_atomic_xor v[2:3], v6, off
global_atomic_xor v1, v[2:3], v6, off sc0
global_atomic_xor v1, v4, v6, s[2:3] offset:8 sc0
flat_atomic_xor v[2:3], v6
flat_atomic_xor v1, v[2:3], v6 sc0
buffer_atomic_xor v6, v2, s[4:7], 0 offen
buffer_atomic_xor v6, v2, s[4:7], 0 offen sc0
global_atomic_inc v[2:3], v6, off
global_atomic_inc v1, v[2:3], v6, off sc0
global_atomic_inc v1, v4, v6, s[2:3] offset:8 sc0
flat_atomic_inc v[2:3], v6
flat_atomic_inc v1, v[2:3], v6 sc0
buffer_atomic_inc v6, v2, s[4:7], 0 offen
buffer_atomic_inc v6, v2, s[4:7], 0 offen sc0
global_atomic_dec v[2:3], v6, off
global_atomic_dec v1, v[2:3], v6, off sc0
global_atomic_dec v1, v4, v6, s[2:3] offset:8 sc0
flat_atomic_dec v[2:3], v6
flat_atomic_dec v1, v[2:3], v6 sc0
buffer_atomic_dec v6, v2, s[4:7], 0 offen
buffer_atomic_dec v6, v2, s[4:7], 0 offen sc0
global_atomic_add_f32 v[2:3], v6, off
flat_atomic_add_f32 v[2:3], v6
buffer_atomic_add_f32 v6, v2, s[4:7], 0 offen
global_store_dword v[2:3], a5, off
ds_read_u8 v1, v2 offset:6
ds_read_i8 v1, v2 offset:6
ds_read_u16 v1, v2 offset:6
ds_read_i16 v1, v2 offset:6
ds_read_u8_d16 v1, v2 offset:6
ds_read_u8_d16_hi v1, v2 offset:6
ds_read_i8_d16 v1, v2 offset:6
ds_read_i8_d16_hi v1, v2 offset:6
ds_read_u16_d16 v1, v2 offset:6
ds_read_u16_d16_hi v1, v2 offset:6
ds_write_b8 v1, v2 offset:6
ds_write_b16 v1, v2 offset:6
ds_write_b8_d16_hi v1, v2 offset:6
ds_write_b16_d16_hi v1, v2 offset:6
ds_add_u32 v1, v2
ds_add_rtn_u32 v3, v1, v2 offset:8
ds_sub_u32 v1, v2
ds_sub_rtn_u32 v3, v1, v2 offset:8
ds_rsub_u32 v1, v2
ds_rsub_rtn_u32 v3, v1, v2 offset:8
ds_inc_u32 v1, v2
ds_inc_rtn_u32 v3, v1, v2 offset:8
ds_dec_u32 v1, v2
ds_dec_rtn_u32 v3, v1, v2 offset:8
ds_min_i32 v1, v2
ds_min_rtn_i32 v3, v1, v2 offset:8
ds_max_i32 v1, v2
ds_max_rtn_i32 v3, v1, v2 offset:8
ds_min_u32 v1, v2
ds_min_rtn_u32 v3, v1, v2 offset:8
ds_max_u32 v1, v2
ds_max_rtn_u32 v3, v1, v2 offset:8
ds_and_b32 v1, v2
ds_and_rtn_b32 v3, v1, v2 offset:8
ds_or_b32 v1, v2
ds_or_rtn_b32 v3, v1, v2 offset:8
ds_xor_b32 v1, v2
ds_xor_rtn_b32 v3, v1, v2 offset:8
ds_add_f32 v1, v2
ds_add_rtn_f32 v3, v1, v2 offset:8
ds_cmpst_b32 v1, v2, v3
ds_cmpst_rtn_b32 v4, v1, v2, v3
ds_wrxchg_rtn_b32 v3, v1, v2
ds_read2_b32 v[2:3], v1 offset1:1
ds_read2st64_b32 v[2:3], v1 offset1:1
ds_write2st64_b32 v1, v2, v3 offset1:1
ds_write2_b64 v1, v[2:3], v[4:5] offset1:1
scratch_load_dwordx3 v[2:4], off, off offset:16
scratch_load_dwordx4 v[2:5], off, off
scratch_store_dwordx3 off, v[2:4], off
scratch_store_dwordx4 off, v[2:5], off offset:8
v_cvt_f32_i32 v1, v2
v_cvt_f32_i32 v1, -7
v_cvt_f32_u32 v1, s2
v_cvt_f32_u32_e64 v1, v2
v_cvt_u32_f32 v1, v2
v_cvt_u32_f32_e64 v1, -v2
v_cvt_i32_f32 v1, v2
v_cvt_i32_f32_e64 v1, -s2
v_cvt_f16_f32 v1, v2
v_cvt_f16_f32_e64 v1, -v2
v_cvt_f32_f16 v1, v2
v_floor_f32 v1, v2
v_floor_f32_e64 v1, -v2
v_ceil_f32 v1, v2
v_trunc_f32 v1, 0x40490fdb
v_rndne_f32 v1, v2
v_rndne_f32_e64 v1, -v2
v_sqrt_f32 v1, v2
v_sqrt_f32_e64 v1, s2
v_rsq_f32 v1, v2
v_rsq_f32_e64 v1, v2
v_add_f32_e64 v1, v2, v3 clamp
v_mul_f32_e64 v1, -v2, s3 clamp
v_max_f32_e64 v1, v2, 0 clamp
v_min_f32_e64 v1, v2, 1.0 clamp
v_fma_f32 v1, v2, -v3, v4 clamp
v_max3_f32 v1, v2, v3, v4 clamp
v_mfma_f32_16x16x4_f32 v[8:11], v2, v4, v[8:11]
v_mfma_f32_16x16x4_f32 v[8:11], v2, a4, 1.0
v_mfma_f32_32x32x2_f32 v[16:31], v2, v4, v[16:31]
v_mfma_f32_32x32x2_f32 a[16:31], v2, v4, a[32:47]
v_mfma_f32_32x32x8_f16 v[16:31], v[2:3], v[4:5], 0
v_mfma_f32_16x16x16_f16 v[8:11], v[2:3], v[4:5], v[12:15]
v_mfma_f32_16x16x32_bf8_bf8 v[8:11], v[2:3], v[4:5], v[12:15]
v_mfma_f32_16x16x32_bf8_fp8 v[8:11], v[2:3], v[4:5], v[8:11]
v_mfma_f32_16x16x32_fp8_bf8 v[8:11], a[2:3], v[4:5], 0
v_mfma_f32_16x16x32_fp8_fp8 v[8:11], v[2:3], v[4:5], -4.0
v_mfma_f32_32x32x16_bf8_bf8 v[16:31], v[2:3], v[4:5], v[16:31]
v_mfma_f32_32x32x16_bf8_fp8 v[16:31], v[2:3], v[4:5], v[32:47]
v_mfma_f32_32x32x16_fp8_bf8 v[16:31], v[2:3], v[4:5], 0
v_mfma_f32_32x32x16_fp8_fp8 a[16:31], v[2:3], a[4:5], a[16:31]
v_mfma_i32_32x32x16_i8 v[16:31], v[2:3], v[4:5], v[32:47]
v_mfma_i32_32x32x16_i8 a[16:31], v[2:3], a[4:5], a[16:31]
v_mfma_i32_16x16x32_i8 v[8:11], v[2:3], v[4:5], v[8:11]
v_mfma_i32_16x16x32_i8 v[8:11], a[2:3], v[4:5], -4
s_cmp_eq_i32 s1, 3
s_cmp_lg_i32 s1, m0
s_cmp_le_u32 s1, 0x12345
s_cmpk_eq_i32 s1, 0xfff0
s_cmpk_lg_i32 s1, 0xfff0
s_cmpk_ge_i32 s1, 0xfff0
s_cmpk_le_i32 s1, 0xfff0
s_cmpk_eq_u32 s1, 0xfff0
s_cmpk_lg_u32 s1, 0xfff0
s_cmpk_ge_u32 s1, 0xfff0
s_cmpk_le_u32 s1, 0xfff0
s_or_saveexec_b64 s[2:3], vcc
s_mov_b64 s[2:3], 0x12345
s_waitcnt vmcnt(3) lgkmcnt(2)
v_mov_b64 v[2:3], -3
v_cmp_ge_u64 s[2:3], v[4:5], s[6:7]
v_cmp_ne_i64 s[2:3], v[4:5], 3
v_cmp_nge_f32 s[2:3], |v1|, -|v2|
v_cmp_nlg_f32 vcc, v1, v2
v_cmp_nle_f32 vcc, v1, v2
v_mad_i64_i32 v[2:3], s[2:3], v4, v5, -7
v_mul_i32_i24 v1, v2, v3
v_lshlrev_b16 v1, 3, v2
v_add_u16 v1, v2, v3
v_sub_u16 v1, s2, v3
v_sub_u32_e64 v1, v2, v3 clamp
v_min3_i32 v1, v2, v3, v4
v_med3_i32 v1, v2, s3, v4
v_mad_u32_u24 v1, v2, v3, 4
v_subrev_f32 v1, v2, v3
v_subrev_u32 v1, v2, v3
v_subrev_co_u32 v1, vcc, v2, v3
v_subbrev_co_u32 v1, vcc, v2, v3, vcc
v_accvgpr_mov_b32 a1, a2
v_pk_add_f32 v[2:3], v[4:5], 1.0 op_sel_hi:[1,0]
v_add_u32_sdwa v1, v2, sext(v3) dst_sel:WORD_1 dst_unused:UNUSED_PAD src0_sel:BYTE_3 src1_sel:WORD_0
v_subrev_u32_sdwa v1, v2, s3 dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:BYTE_1 src1_sel:DWORD
v_cndmask_b32_sdwa v1, v2, v3, vcc dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:DWORD src1_sel:WORD_1
v_mov_b32_dpp v1, v2 row_shr:3 row_mask:0xa bank_mask:0xf bound_ctrl:1
v_add_f32_dpp v1, v2, v3 row_bcast:31 row_mask:0xf bank_mask:0xf bound_ctrl:1
v_mov_b32_dpp v1, v2 row_bcast:15 row_mask:0xf bank_mask:0xf bound_ctrl:1
v_rcp_iflag_f32 v1, v2
s_setreg_imm32_b32 hwreg(HW_REG_MODE, 4, 2), 3
s_setreg_imm32_b32 hwreg(HW_REG_MODE, 23, 1), 1
buffer_load_dword v3, s[4:7], 0 offen lds
buffer_load_dwordx4 v[8:11], v3, s[4:7], s9 offen offset:256
buffer_store_dwordx4 v[8:11], v3, s[4:7], s9 offen
buffer_load_dwordx4 v[8:11], v3, s[4:7], 0 offen sc0 nt sc1
flat_load_dword v3, v[4:5] sc0 sc1
global_store_dword v[4:5], v3, off nt
buffer_inv sc1
buffer_wbl2 sc1
global_atomic_pk_add_bf16 v[4:5], v3, off offset:4
v_add_f64 v[4:5], v[6:7], -v[8:9]
v_mul_f64 v[4:5], v[6:7], 1.0
v_fma_f64 v[4:5], -v[6:7], v[8:9], v[10:11]
v_fmac_f64_e32 v[4:5], v[6:7], v[8:9]
v_rcp_f64_e32 v[4:5], v[6:7]
v_cvt_f32_f64_e32 v4, v[6:7]
v_cvt_f64_f32_e32 v[4:5], v6
v_div_scale_f64 v[4:5], vcc, 1.0, v[6:7], 1.0
v_div_fmas_f64 v[4:5], v[6:7], v[8:9], v[10:11]
v_div_fixup_f64 v[4:5], v[6:7], v[8:9], 1.0
v_cmp_lt_f64_e32 vcc, 0, v[4:5]
v_cvt_pk_fp8_f32 v3, v4, v5
v_cvt_pk_fp8_f32 v3, v4, v5 op_sel:[0,0,1]
v_cvt_pk_f32_fp8_e32 v[4:5], v6
v_cvt_pk_f32_fp8_sdwa v[4:5], v6 src0_sel:WORD_1
buffer_load_dwordx4 v[8:11], v3, s[4:7], 64 offen offset:16
buffer_store_dwordx4 v[8:11], v3, s[4:7], 32 offen
buffer_load_ushort v8, v3, s[4:7], s9 offen
buffer_atomic_add v8, v3, s[4:7], 4 offen
global_atomic_add_x2 v[2:3], v[6:7], off
global_atomic_add_x2 v[4:5], v[2:3], v[6:7], off offset:8 sc0
global_atomic_add_x2 v[6:7], v[10:11], off offset:8 sc1
global_atomic_cmpswap_x2 v[2:3], v[6:9], off
global_atomic_cmpswap_x2 v[0:1], v3, v[4:7], s[4:5] offset:24 sc0 sc1
flat_atomic_add_x2 v[4:5], v[2:3], v[6:7] sc0
flat_atomic_cmpswap_x2 v[2:3], v[6:9]
global_atomic_swap_x2 v[4:5], v[2:3], v[6:7], off offset:8 sc0
global_atomic_sub_x2 v[4:5], v[2:3], v[6:7], off offset:8 sc0
global_atomic_smin_x2 v[4:5], v[2:3], v[6:7], off offset:8 sc0
global_atomic_umin_x2 v[4:5], v[2:3], v[6:7], off offset:8 sc0
global_atomic_smax_x2 v[4:5], v[2:3], v[6:7], off offset:8 sc0
global_atomic_umax_x2 v[4:5], v[2:3], v[6:7], off offset:8 sc0
global_atomic_and_x2 v[4:5], v[2:3], v[6:7], off offset:8 sc0
global_atomic_or_x2 v[4:5], v[2:3], v[6:7], off offset:8 sc0
global_atomic_xor_x2 v[4:5], v[2:3], v[6:7], off offset:8 sc0
global_atomic_inc_x2 v[4:5], v[2:3], v[6:7], off offset:8 sc0
global_atomic_dec_x2 v[4:5], v[2:3], v[6:7], off offset:8 sc0
global_atomic_add_f64 v[4:5], v[2:3], v[6:7], off offset:8 sc0
flat_atomic_swap_x2 v[2:3], v[6:7]
flat_atomic_sub_x2 v[2:3], v[6:7]
flat_atomic_smin_x2 v[2:3], v[6:7]
flat_atomic_umin_x2 v[2:3], v[6:7]
flat_atomic_smax_x2 v[2:3], v[6:7]
flat_atomic_umax_x2 v[2:3], v[6:7]
flat_atomic_and_x2 v[2:3], v[6:7]
flat_atomic_or_x2 v[2:3], v[6:7]
flat_atomic_xor_x2 v[2:3], v[6:7]
flat_atomic_inc_x2 v[2:3], v[6:7]
flat_atomic_dec_x2 v[2:3], v[6:7]
flat_atomic_add_f64 v[2:3], v[6:7]
global_atomic_add v1, v[2:3], v6, off sc0 sc1
buffer_atomic_add v6, v2, s[4:7], 0 offen sc1
v_cmp_f_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_eq_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_le_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_gt_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_lg_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_ge_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_o_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_u_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_nge_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_nlg_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_ngt_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_nle_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_neq_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_nlt_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_tru_f64_e32 vcc, v[2:3], v[4:5]
v_cmp_neq_f64_e64 s[4:5], -v[2:3], s[6:7]
v_cmp_lt_f64_e64 s[4:5], v[2:3], -v[4:5]
v_cmp_ge_f64_e64 vcc, 1.0, v[4:5]
v_min_f64 v[4:5], v[6:7], -v[8:9]
v_max_f64 v[4:5], v[6:7], 0
v_ldexp_f64 v[4:5], -v[6:7], v8
v_ldexp_f64 v[4:5], v[6:7], 32
v_ldexp_f64 v[4:5], v[6:7], s8
v_sqrt_f64_e32 v[4:5], v[6:7]
v_rsq_f64_e64 v[4:5], -v[6:7]
v_rcp_f64_e64 v[4:5], -v[6:7]
v_trunc_f64_e32 v[4:5], v[6:7]
v_ceil_f64_e32 v[4:5], v[6:7]
v_rndne_f64_e32 v[4:5], v[6:7]
v_floor_f64_e64 v[4:5], -v[6:7]
v_cvt_i32_f64_e32 v4, v[6:7]
v_cvt_u32_f64_e64 v4, -v[6:7]
v_cvt_f64_i32_e32 v[4:5], v6
v_cvt_f64_i32_e64 v[4:5], s6
v_cvt_f64_u32_e32 v[4:5], 17
v_cvt_f64_u32_e32 v[4:5], 0x12345678
v_add_f16_e32 v4, 1.0, v6
v_add_f16_e32 v4, 0x1234, v6
v_add_f16_e64 v4, -v5, v6
v_sub_f16_e32 v4, v5, v6
v_sub_f16_e64 v4, v5, -v6
v_subrev_f16_e32 v4, v5, v6
v_mul_f16_e32 v4, s5, v6
v_max_f16_e32 v4, v5, v6
v_min_f16_e64 v4, -4.0, v6
v_fma_f16 v4, v5, -v6, v7
v_fma_f16 v4, v5, v6, 1.0
v_pk_fma_f16 v4, v5, v6, v7
v_pk_fma_f16 v4, v5, v6, v7 op_sel:[1,0,0] op_sel_hi:[0,1,0] neg_lo:[0,0,1] neg_hi:[1,0,0]
v_pk_add_f16 v4, v5, v6 neg_lo:[0,1] neg_hi:[0,1]
v_pk_mul_f16 v4, v5, s6
v_pk_min_f16 v4, v5, v6
v_pk_max_f16 v4, v5, v6 op_sel:[1,0] op_sel_hi:[0,1]
v_cvt_pk_bf8_f32 v4, v5, v6
global_atomic_add_x2 v[4:5], v[6:7], off offset:8 sc1
buffer_load_dword v3, s[4:7], s9 offen lds
v_add_i32 v1, v3, s3
v_sub_i32 v1, s3, v3
v_nop
s_setprio 1
s_icache_inv
s_mov_b64 s[4:5], 0x80000000
s_bitset1_b32 s2, 14
s_bitset1_b32 s2, s3
s_set_gpr_idx_on s9, gpr_idx(SRC0)
s_set_gpr_idx_off
s_load_dword s8, s[4:5], s9
s_load_dwordx2 s[8:9], s[4:5], m0
s_load_dword s8, s[4:5], s9 offset:0x20
v_mul_lo_u16_e32 v1, v2, v3
v_mul_lo_u16_e64 v1, s2, v3
v_mul_lo_u16_sdwa v2, v2, v3 dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:WORD_1 src1_sel:DWORD
v_cmp_lt_u16_e32 vcc, s3, v2
v_cmp_eq_u16_e32 vcc, v3, v2
v_cmp_le_u16_e64 s[4:5], v3, s2
v_cmp_gt_u16_e64 s[4:5], 6, v2
v_cmp_ne_u16_e32 vcc, 0, v2
v_cmp_ge_u16_e32 vcc, 0x1234, v2
v_cmp_lt_u16_sdwa s[8:9], s33, v136 src0_sel:DWORD src1_sel:BYTE_3
v_cmp_gt_u16_sdwa vcc, v10, v6 src0_sel:BYTE_0 src1_sel:WORD_1
v_cvt_f32_f16_sdwa v1, v2 dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:WORD_1
v_cvt_f32_u32_sdwa v1, v2 dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:WORD_0
v_cvt_f32_u32_sdwa v1, s2 dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:BYTE_2
v_mov_b32_dpp v1, v2 quad_perm:[2,3,0,1] row_mask:0xf bank_mask:0xf
v_mov_b32_dpp v1, v2 row_mirror row_mask:0xf bank_mask:0xf
v_mov_b32_dpp v1, v2 row_bcast:15 row_mask:0xf bank_mask:0xf
v_add_f32_dpp v1, v2, v3 row_ror:4 row_mask:0xf bank_mask:0xf
v_subrev_f32_dpp v1, v2, v3 quad_perm:[1,1,1,1] row_mask:0xf bank_mask:0xf
v_pack_b32_f16 v1, v2, v3
v_pack_b32_f16 v1, s2, 0
v_sad_u16 v1, v2, s3, 0
v_cndmask_b32_e64 v1, v2, -v3, s[4:5]
v_cndmask_b32_e64 v1, |v2|, -|v3|, vcc
v_fma_mix_f32 v1, v2, v3, v4 op_sel:[1,1,0] op_sel_hi:[1,1,0]
v_fma_mix_f32 v1, -v2, s3, 1.0 op_sel_hi:[1,0,0]
buffer_load_dword v8, v3, s[4:7], 0 idxen
buffer_store_dwordx4 v[8:11], v3, s[4:7], 0 idxen sc0
ds_permute_b32 v1, v2, v3 offset:4
