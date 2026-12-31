// Opcodes the decoder supports beyond the captured kernels. Input of test_decode_isa.py.
s_trap 2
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
