// The same for opcodes that only gfx950 has.
v_mfma_f32_16x16x32_bf16 v[8:11], v[0:3], v[4:7], v[12:15]
v_mfma_f32_16x16x32_f16 v[8:11], v[0:3], a[4:7], 0
v_mfma_f32_32x32x16_f16 v[16:31], v[0:3], v[4:7], v[16:31]
