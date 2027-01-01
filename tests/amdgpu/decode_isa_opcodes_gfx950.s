// The same for opcodes that only gfx950 has.
v_mfma_f32_16x16x32_bf16 v[8:11], v[0:3], v[4:7], v[12:15]
v_mfma_f32_16x16x32_f16 v[8:11], v[0:3], a[4:7], 0
v_mfma_f32_32x32x16_f16 v[16:31], v[0:3], v[4:7], v[16:31]
v_mfma_i32_16x16x64_i8 v[8:11], v[0:3], a[4:7], v[12:15]
v_mfma_i32_32x32x32_i8 v[16:31], v[0:3], v[4:7], 0
v_maximum3_f32 v1, v2, 0, v3
v_bitop3_b16 v1, v2, v3, v4 bitop3:0x28
v_permlane16_swap_b32 v1, v2
buffer_load_dwordx4 v3, s[4:7], 0 offen lds
buffer_atomic_pk_add_bf16 v3, v4, s[4:7], 0 offen offset:4
v_cvt_scalef32_pk_fp8_f32 v3, v4, v5, 1.0
v_cvt_scalef32_pk_fp8_f32 v3, v4, v5, v6 op_sel:[0,0,0,1]
v_cvt_scalef32_pk_f32_fp8 v[4:5], v6, 1.0
v_cvt_scalef32_pk_f32_fp8 v[4:5], v6, v7 op_sel:[1,0,0]
ds_read_b64_tr_b8 v[4:5], v6 offset:8
v_mfma_f32_32x32x64_f8f6f4 v[16:31], v[40:47], v[48:55], 0
v_mfma_f32_16x16x128_f8f6f4 a[16:19], v[40:47], a[48:55], a[16:19] cbsz:1
v_mfma_f32_16x16x128_f8f6f4 v[16:19], v[40:47], v[48:55], v[20:23] blgp:1
v_mfma_scale_f32_16x16x128_f8f6f4 v[32:35], a[120:127], a[24:31], v[32:35], v175, v173 op_sel:[1,1,0] op_sel_hi:[1,0,0]
v_mfma_scale_f32_32x32x64_f8f6f4 a[0:15], v[24:31], a[16:23], 0, v51, v52 cbsz:1 blgp:1
buffer_atomic_pk_add_bf16 v3, v4, s[4:7], 4 offen
v_mfma_f32_32x32x64_f8f6f4 v[0:15], v[16:23], v[0:7], 0
buffer_load_dwordx4 v3, s[4:7], s9 offen lds
v_cvt_pk_f16_f32 v1, v2, s3
v_cvt_f32_bf16_e32 v1, v2
v_cvt_f32_bf16_e64 v1, s2
