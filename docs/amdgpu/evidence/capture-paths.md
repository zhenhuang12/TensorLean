# 官方 kernel 采集结果

对应 [分派对照](dispatch-map.md) 中的“已采集”。所有 kernel 都从公开 API 启动，源码和代码对象未改动。这些结果说明实际分派和固定输入下的数值行为，清单格仍为 `todo`。

| 目标 | 设备 | 镜像 | AITER | 说明 |
| --- | --- | --- | --- | --- |
| gfx950 | MI355X，SaFE `crusoe-hyperloom-dev` | `v1.0.0-rocm10-mi35x` | `581579ab`，干净 worktree | 镜像摘要见 [fa2-delta.md](fa2-delta.md) |
| gfx942 | MI300X，GPU 7 | `9ff1dae50b3f` | `e7d2453f`，干净 worktree | `--network none` 容器 |

`ck-*` 用例使用 Dao-AILab/flash-attention `928cdea0aaa96ea99a366109cc64d4207a69b84d` 和 CK 子模块 `6ea412f8eb7ee27cc0c976d6952a6d4d3e725901`，在同一镜像内以 `OPT_DIM=128 GPU_ARCHS=<gfx>` 编译，其余选项为默认值。

## 工具

- [capture_paths.py](../../../tools/amdgpu/capture_paths.py) 采集 Triton 启动，每例调用两次，记录第二次。FA2 定长与变长用例还核对 `mha.py` 公开函数启动相同的 kernel 且输出逐位相同。
- [capture_native.py](../../../tools/amdgpu/capture_native.py) 采集手写 ASM、HIP 和 CK 启动。每例使用独立进程，由 HIP 运行时导出代码对象并记录启动日志，进程退出后解析两次标记之间的部分。ASM 的 HSACO 与 AITER 仓库中提交的 `.co` 文件摘要相同，对应路径写在 `repository_object`。

两者都记录 HSACO、反汇编、元数据、网格、启动参数、源码核实方式和输出摘要，并与独立的 float64 PyTorch 参考比较。Triton 用例另存 TTIR 或 TTGIR。随机种子为 913。

```bash
python3 tools/amdgpu/capture_paths.py --target gfx950 --output <目录>
python3 tools/amdgpu/capture_native.py --target gfx950 --output <目录>
python3 tools/amdgpu/capture_native.py --target gfx950 --output <目录> --case ck-splitkv
python3 tools/amdgpu/capture_paths.py --check <目录>/<用例>
```

`capture_native.py` 需要在 AITER worktree 中提供 CK 子模块，采集时链接到镜像自带的副本。完整文件在本机 `/tmp/tlw/capture-out/<目标>/<用例>/`，每例有 `SHA256SUMS`，目标目录另有总表。它们没有提交到仓库，长期保存位置待定。

## 结果

误差为相对 Frobenius 误差。带 `…` 的符号省略了调优参数后缀，全名见 `capture.json`。

### gfx950

| 用例 | 启动的 kernel 与 HSACO 前 12 位 | 相对误差 |
| --- | --- | --- |
| `asm-bwd` | `fmha_fwd_hd128_bf16` `f82d0f58029a`<br>`fmha_bwd_hd128_odo_bf16` `9309b9646b05`<br>`fmha_bwd_hd128_bf16_a16_psskddv` `56fd78b2380c`<br>`fmha_bwd_hd128_dq_shuffle` `f1493028714d` | O 2.1e-03，LSE 4.8e-08，dQ 2.4e-03，dK 2.4e-03，dV 2.3e-03 |
| `asm-bwd-causal` | `fmha_fwd_hd128_bf16_causal` `2800ae3552b7`<br>`fmha_bwd_hd128_odo_bf16` `9309b9646b05`<br>`fmha_bwd_hd128_bf16_causal_br_a16_psskddv` `df0c12ca950b`<br>`fmha_bwd_hd128_dq_shuffle` `f1493028714d` | O 1.9e-03，LSE 4.8e-08，dQ 2.5e-03，dK 2.4e-03，dV 2.3e-03 |
| `asm-bwd-unequal` | `fmha_fwd_hd128_bf16` `f82d0f58029a`<br>`fmha_bwd_hd128_odo_bf16` `9309b9646b05`<br>`fmha_bwd_hd128_bf16_a32_psskddv` `272de21c098a`<br>`fmha_bwd_hd128_dq_convert_bf16` `39fec8ed6052` | O 2.2e-03，LSE 4.6e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `asm-fwd-causal-masked-rows` | `fmha_fwd_hd128_bf16_causal` `2800ae3552b7` | O 1.9e-03，LSE 4.8e-08，无可见 key 的行 LSE 为 -inf |
| `asm-varlen-bwd` | `fmha_fwd_hd128_bf16_group` `c64e27c2a14a`<br>`fmha_bwd_hd128_odo_bf16_group` `2c38f1ae45af`<br>`fmha_bwd_hd128_bf16_a32_psskddv_group` `a221dd425cd7`<br>`fmha_bwd_hd128_dq_convert_bf16_group` `638272b55e8a` | O 1.8e-03，LSE 4.7e-08，dQ 3.2e-03，dK 3.3e-03，dV 2.5e-03 |
| `ck-splitkv` | `FmhaFwdSplitKVKernel` `45efe0cf10c3`<br>`FmhaFwdSplitKVCombineKernel` `6b267df0c2b3` | O 2.2e-03，LSE 4.0e-08，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-splitkv-append` | `FmhaFwdAppendKVKernel` `7fb951558a66`<br>`FmhaFwdSplitKVKernel` `45efe0cf10c3`<br>`FmhaFwdSplitKVCombineKernel` `6b267df0c2b3` | O 2.2e-03，LSE 3.0e-08，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-splitkv-empty-keys` | `FmhaFwdSplitKVKernel` `45efe0cf10c3`<br>`FmhaFwdSplitKVCombineKernel` `6b267df0c2b3` | O 2.1e-03，LSE 3.3e-08，无可见 key 的行 LSE 为 -inf，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-splitkv-one-split` | `FmhaFwdSplitKVKernel` `45efe0cf10c3`<br>`FmhaFwdSplitKVCombineKernel` `6b267df0c2b3` | O 2.2e-03，LSE 4.3e-08，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-bwd` | `attn_fwd` `5cb9d681ad92`<br>`_bwd_preprocess` `9367e91f005b`<br>`bwd_kernel_fused_noncausal` `628c62471fab` | O 2.2e-03，LSE 5.0e-08，Delta 4.7e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa2-bwd-causal` | `attn_fwd` `6f1baa861802`<br>`_bwd_preprocess` `9367e91f005b`<br>`bwd_kernel_fused_causal` `37c4902432c9` | O 2.2e-03，LSE 5.4e-08，Delta 4.8e-08，dQ 2.3e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa2-fwd` | `attn_fwd` `5cb9d681ad92` | O 2.2e-03，LSE 4.9e-08 |
| `fa2-fwd-causal` | `attn_fwd` `6f1baa861802` | O 2.2e-03，LSE 5.0e-08 |
| `fa2-fwd-causal-masked-rows` | `attn_fwd` `30535f6b99d7` | O 1.9e-03，LSE 4.9e-08，无可见 key 的行 LSE 为 -inf、0.0 |
| `fa2-fwd-window` | `attn_fwd` `f0ec1f6561c3` | O 2.1e-03，LSE 4.7e-08 |
| `fa2-kvcache-append` | `_fwd_kernel_splitK` `a99fc13ee28f`<br>`_splitK_reduce` `e9d8938d8879` | O 2.7e-03，LSE 6.1e-05，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-kvcache-one-split` | `_fwd_kernel_splitK` `a99fc13ee28f`<br>`_splitK_reduce` `ca31f82594c0` | O 2.5e-03，LSE 1.5e-04，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-kvcache-split` | `_fwd_kernel_splitK` `338001465dac`<br>`_splitK_reduce` `afcc9b05c8cc` | O 2.7e-03，LSE 5.9e-05，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-varlen-bwd` | `attn_fwd` `a13f07deaca5`<br>`_bwd_preprocess` `e331d7235e93`<br>`bwd_kernel_fused_noncausal` `f9788268f787` | O 1.8e-03，LSE 5.1e-08，Delta 4.6e-08，dQ 3.2e-03，dK 3.3e-03，dV 2.5e-03 |
| `fa2-varlen-fwd` | `attn_fwd` `a13f07deaca5` | O 1.8e-03，LSE 4.9e-08 |
| `fa2-varlen-fwd-empty-keys` | `attn_fwd` `a13f07deaca5` | O 1.8e-03，LSE 5.3e-08，无可见 key 的行 LSE 为 0.0 |
| `fa3-fp8-fwd` | `attn_fwd` `a42b7045a4e0` | O 2.3e-02，LSE 2.4e-07 |
| `gemm-bf16` | `_gemm_a16_w16_kernel…` `904a862ed931` | Y 1.7e-03 |
| `gemm-bf16-accumulate` | `_gemm_a16_w16_atomic_kernel…` `98c3f3188e04` | Y 7.9e-08 |
| `gmm-bf16` | `gmm_kernel` `28228aa70fa0` | Y 1.7e-03 |
| `grouped-gemm-fp8` | `_grouped_gemm_kernel…` `4ae2227aeae8` | Y 1.7e-03 |
| `mhc-pre-gemm` | `mhc_pre_gemm_sqrsum_kernel` `6a60c8f7d5f8` | D 2.9e-07，sqr_sum 6.8e-08 |
| `mqa-logits` | `_gluon_fp8_mqa_logits_kernel…` `0c7c5461d8c6` | logits 5.0e-06 |

### gfx942

| 用例 | 启动的 kernel 与 HSACO 前 12 位 | 相对误差 |
| --- | --- | --- |
| `asm-bwd` | `fmha_fwd_hd128_bf16_rtna` `5a82037e8a11`<br>`fmha_bwd_hd128_odo_bf16` `5561f3959987`<br>`fmha_bwd_hd128_bf16_a32_rtna_psskddv` `e51047868e16`<br>`fmha_bwd_hd128_dq_convert_bf16_rtna` `89093b168d14` | O 2.1e-03，LSE 4.8e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `asm-bwd-causal` | `fmha_fwd_hd128_bf16_causal_rtna` `e2b65a55f340`<br>`fmha_bwd_hd128_odo_bf16` `5561f3959987`<br>`fmha_bwd_hd128_bf16_causal_br_a32_rtna_psskddv` `3acb44867ccb`<br>`fmha_bwd_hd128_dq_convert_bf16_rtna` `89093b168d14` | O 1.9e-03，LSE 4.8e-08，dQ 2.5e-03，dK 2.4e-03，dV 2.3e-03 |
| `asm-bwd-unequal` | `fmha_fwd_hd128_bf16_rtna` `5a82037e8a11`<br>`fmha_bwd_hd128_odo_bf16` `5561f3959987`<br>`fmha_bwd_hd128_bf16_a32_rtna_psskddv` `e51047868e16`<br>`fmha_bwd_hd128_dq_convert_bf16_rtna` `89093b168d14` | O 2.2e-03，LSE 4.6e-08，dQ 2.4e-03，dK 2.4e-03，dV 2.3e-03 |
| `asm-fwd-causal-masked-rows` | `fmha_fwd_hd128_bf16_causal_rtna` `e2b65a55f340` | O 1.9e-03，LSE 4.9e-08，无可见 key 的行 LSE 为 -inf |
| `asm-varlen-bwd` | `fmha_fwd_hd128_bf16_rtna_group` `f8d7e1dfc530`<br>`fmha_bwd_hd128_odo_bf16_group` `fdd909ba09f6`<br>`fmha_bwd_hd128_bf16_a32_rtna_pssk_group` `d41a29cb4fcb`<br>`fmha_bwd_hd128_dq_convert_bf16_rtna_group` `2aea173b4ca7` | O 1.8e-03，LSE 4.6e-08，dQ 3.2e-03，dK 3.3e-03，dV 2.5e-03 |
| `ck-splitkv` | `FmhaFwdSplitKVKernel` `6ac2b64bcd1a`<br>`FmhaFwdSplitKVCombineKernel` `989bec416f4b` | O 2.2e-03，LSE 4.0e-08，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-splitkv-append` | `FmhaFwdAppendKVKernel` `c417bbee1360`<br>`FmhaFwdSplitKVKernel` `6ac2b64bcd1a`<br>`FmhaFwdSplitKVCombineKernel` `989bec416f4b` | O 2.2e-03，LSE 3.0e-08，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-splitkv-empty-keys` | `FmhaFwdSplitKVKernel` `6ac2b64bcd1a`<br>`FmhaFwdSplitKVCombineKernel` `989bec416f4b` | O 2.1e-03，LSE 3.3e-08，无可见 key 的行 LSE 为 -inf，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-splitkv-one-split` | `FmhaFwdSplitKVKernel` `6ac2b64bcd1a`<br>`FmhaFwdSplitKVCombineKernel` `989bec416f4b` | O 2.2e-03，LSE 4.3e-08，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-bwd` | `attn_fwd` `74faf337e9ff`<br>`_bwd_preprocess` `bcc995a5579e`<br>`bwd_kernel_fused_noncausal` `869899245727` | O 2.2e-03，LSE 5.0e-08，Delta 4.7e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa2-bwd-causal` | `attn_fwd` `77bda050bce2`<br>`_bwd_preprocess` `bcc995a5579e`<br>`bwd_kernel_fused_causal` `49b8fcad6589` | O 2.2e-03，LSE 5.4e-08，Delta 4.6e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa2-fwd` | `attn_fwd` `74faf337e9ff` | O 2.2e-03，LSE 4.9e-08 |
| `fa2-fwd-causal` | `attn_fwd` `77bda050bce2` | O 2.1e-03，LSE 5.0e-08 |
| `fa2-fwd-causal-masked-rows` | `attn_fwd` `69a85111c271` | O 1.9e-03，LSE 4.9e-08，无可见 key 的行 LSE 为 -inf、0.0 |
| `fa2-fwd-window` | `attn_fwd` `02be810421ec` | O 2.1e-03，LSE 4.7e-08 |
| `fa2-kvcache-append` | `_fwd_kernel_splitK` `0baa41c44a6d`<br>`_splitK_reduce` `8e64b5e971a3` | O 2.7e-03，LSE 6.1e-05，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-kvcache-one-split` | `_fwd_kernel_splitK` `0baa41c44a6d`<br>`_splitK_reduce` `47c3e93416d7` | O 2.5e-03，LSE 1.5e-04，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-kvcache-split` | `_fwd_kernel_splitK` `83b52a1fb9c5`<br>`_splitK_reduce` `96aac9610ff1` | O 2.7e-03，LSE 5.9e-05，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-varlen-bwd` | `attn_fwd` `eb2e80872134`<br>`_bwd_preprocess` `3fb2add4cdaf`<br>`bwd_kernel_fused_noncausal` `65371428e127` | O 1.8e-03，LSE 5.1e-08，Delta 4.6e-08，dQ 3.2e-03，dK 3.3e-03，dV 2.5e-03 |
| `fa2-varlen-fwd` | `attn_fwd` `eb2e80872134` | O 1.8e-03，LSE 4.9e-08 |
| `fa2-varlen-fwd-empty-keys` | `attn_fwd` `eb2e80872134` | O 1.8e-03，LSE 5.3e-08，无可见 key 的行 LSE 为 0.0 |
| `fa3-fp8-fwd` | `attn_fwd` `30230ca14f43` | O 2.3e-02，LSE 4.9e-08 |
| `gemm-bf16` | `_gemm_a16_w16_kernel…` `5bac920e9fc4` | Y 1.7e-03 |
| `gmm-bf16` | `gmm_kernel` `3fcff7584d21` | Y 1.7e-03 |
| `mhc-pre-gemm` | `mhc_pre_gemm_sqrsum_kernel` `f4ed8bd7359b` | D 2.9e-07，sqr_sum 6.8e-08 |
| `mqa-logits` | `_fp8_mqa_logits_kernel…` `b6ca87d01e30` | logits 4.2e-08 |

## 实测确认的行为

- FA2 前向在没有可见 key 的行上，Triton 写 `0.0` 或 `-inf`，ASM 写 `-inf`，原规格要求 `+∞`。CK 分片加合并写 `-inf`。
- AITER `mha_varlen_fwd(block_table=…)` 在两个目标上均抛出 `UnboundLocalError`。
- FlashAttention `num_splits=16` 在两个目标上均被拒绝：`num_splits greater than 8 is not supported`。
- `mhc_pre_gemm_sqrsum` 用未补齐的 `out` 调用时结果错误。gfx950 上 `(m, hc_mult3, K, split_k) = (96, 24, 1024, 4)` 的 D 相对误差为 0.17 至 0.41，补齐到 32 列后为 2.9e-7。`hc_mult3=32` 无需补齐，误差相同量级。

## 未完成的检查

- gfx950 的 `mqa-logits` 实机比较通过，离线复查失败：`0x27e4: missing or ambiguous opcode for v_mfma_scale_f32_32x32x64_f8f6f4`。该指令在 CDNA4 XML 中使用 128 位编码 `ENC_VOP3PX2`，`scripts/lint/isa.py` 尚不能解析。
- 没有采集的已映射路径为 F2-2 的 ALiBi、F3-6 的 v3 反向、F3-9 的分页 decode、DG-4、DG-9、DG-10 和 DG-12。这些组除 F3-6 外只涉及 BugDisproof。
