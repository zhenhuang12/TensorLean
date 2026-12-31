// The same for opcodes that only gfx950 has.
v_mfma_f32_16x16x32_bf16 v[8:11], v[0:3], v[4:7], v[12:15]
v_mfma_f32_16x16x32_f16 v[8:11], v[0:3], a[4:7], 0
v_mfma_f32_32x32x16_f16 v[16:31], v[0:3], v[4:7], v[16:31]
v_maximum3_f32 v1, v2, 0, v3
v_bitop3_b16 v1, v2, v3, v4 bitop3:0x28
v_permlane16_swap_b32 v1, v2
buffer_load_dwordx4 v3, s[4:7], 0 offen lds
buffer_atomic_pk_add_bf16 v3, v4, s[4:7], 0 offen offset:4
