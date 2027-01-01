# 官方 kernel 采集结果

对应 [分派对照](dispatch-map.md) 中的“已采集”。所有 kernel 都从公开 API 启动，源码和代码对象未改动。这些结果说明实际分派和固定输入下的数值行为，清单格仍为 `todo`。

| 目标 | 设备 | 镜像 | AITER | 说明 |
| --- | --- | --- | --- | --- |
| gfx950 | MI355X，SaFE `crusoe-hyperloom-dev` | `v1.0.0-rocm10-mi35x` | `581579ab`，干净 worktree | 镜像摘要见 [fa2-delta.md](fa2-delta.md) |
| gfx942 | MI300X，GPU 7 | `9ff1dae50b3f` | `e7d2453f`，干净 worktree | `--network none` 容器 |

CK 的 `ck-splitkv*`、`ck-bwd-deterministic*`、`ck-varlen-bwd-deterministic*` 和 `ck-example-*` 用例使用 Dao-AILab/flash-attention `928cdea0aaa96ea99a366109cc64d4207a69b84d` 和 CK 子模块 `6ea412f8eb7ee27cc0c976d6952a6d4d3e725901`，在同一镜像内以 `OPT_DIM=128 GPU_ARCHS=<gfx>` 编译，其余选项为默认值。`ck-example-*` 启动同一 CK 提交的 `tile_example_fmha_fwd`。`ck-deepgemm-*` 使用镜像提交的 AITER。

下列用例使用 AITER `bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df`（CK `43648b36`），因为镜像提交没有对应功能或调用失败：`ck-paged-varlen`、`ck-paged-varlen-many-splits`、gfx950 的 `opus-*`、gfx942 的 `gemm-bf16-accumulate`。每例的 `capture.json` 记录实际提交。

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

`capture_native.py` 需要在 AITER worktree 中提供 CK 子模块，采集时链接到镜像自带的副本。

[captures-gfx950.zip](captures-gfx950.zip) 和 [captures-gfx942.zip](captures-gfx942.zip) 保存全部用例的 HSACO、元数据、`capture.json`（启动参数、源码提交、比较结果）和原始 `SHA256SUMS`。反汇编和 IR 没有打包，摘要仍列在 `SHA256SUMS` 中。打包结果可复现，复查时会重新反汇编，需要支持目标架构的 LLVM，镜像自带的版本可用，路径由 `ROCM_PATH` 指定。

```bash
python3 tools/amdgpu/capture_pack.py <采集目录>/gfx950 captures-gfx950.zip
python3 tools/amdgpu/capture_pack.py --check docs/amdgpu/evidence/captures-*.zip
```

`ck-bwd-deterministic`、`ck-bwd-deterministic-head-104` 和 `ck-varlen-bwd-deterministic-head-104` 目前只有 gfx942 的结果，保存在 [captures-gfx942-dq.zip](captures-gfx942-dq.zip)。

### 带 `verified_revision` 的采集

生产合同要求记录中有 `verified_revision`，上面的包没有这个字段。采集工具现在写出它，并在核对时要求它等于 `revision`。首批证书用到的对象于 2027-01-01 重新采集，存入 [captures-gfx950-verified.zip](captures-gfx950-verified.zip) 和 [captures-gfx942-verified.zip](captures-gfx942-verified.zip)，核实方式都是 `git-head`。

| 目标 | 用例 | 证书的对象 |
| --- | --- | --- |
| gfx950 | `fa2-fwd` | `attn_fwd` `5cb9d681ad92` |
| gfx950 | `fa3-bwd-shared-heads` | `attn_fwd` `8bc8dd855819` |
| gfx950 | `asm-bwd-unequal` | `fmha_bwd_hd128_dq_convert_bf16` `39fec8ed6052` |
| gfx942 | `fa2-fwd` | `attn_fwd` `74faf337e9` |
| gfx942 | `fa3-bwd-shared-heads` | `attn_fwd` `09bbc1c2e3` |

五个对象的 HSACO 与证书目录中的逐字节相同。AITER 的路径写在 Triton 对象的调试字符串中，worktree 必须放在 `/tmp/aiter-clean`，否则机器字相同而 HSACO 摘要不同。gfx942 的 `fa3-bwd-shared-heads` 这次由自动调优选了另一份 `_bwd_preprocess`（`868984f5e1`），原先是 `bcc995a5579e`。

`_bwd_preprocess` 每个版本的分派记录见 [bwd-preprocess-variants.md](bwd-preprocess-variants.md)，由 `capture_variants.py` 采集。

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
| `ck-deepgemm-bf16` | `GroupedFlatmmKernel` `5c18722895f2` | Y 1.7e-03，组外的 Y 0.0 |
| `ck-deepgemm-fp8` | `GroupedFlatmmKernel` `82c6c45717f7` | Y 1.7e-03，组外的 Y 0.0 |
| `ck-example-splitkv-128` | `FmhaFwdSplitKVKernel` `22089aa890c5`<br>`FmhaFwdSplitKVCombineKernel` `1b17e4d3519d` | CK 自带的 CPU 对照 通过 |
| `ck-example-splitkv-16` | `FmhaFwdSplitKVKernel` `22089aa890c5`<br>`FmhaFwdSplitKVCombineKernel` `1b17e4d3519d` | CK 自带的 CPU 对照 通过 |
| `ck-example-splitkv-32` | `FmhaFwdSplitKVKernel` `22089aa890c5`<br>`FmhaFwdSplitKVCombineKernel` `1b17e4d3519d` | CK 自带的 CPU 对照 通过 |
| `ck-example-splitkv-64` | `FmhaFwdSplitKVKernel` `22089aa890c5`<br>`FmhaFwdSplitKVCombineKernel` `1b17e4d3519d` | CK 自带的 CPU 对照 通过 |
| `ck-paged-varlen` | `FmhaFwdSplitKVKernel` `6a4c6c1ecc40`<br>`FmhaFwdSplitKVCombineKernel` `045134fc8920` | O 1.9e-03，LSE 4.6e-08 |
| `ck-paged-varlen-many-splits` | `FmhaFwdSplitKVKernel` `6a4c6c1ecc40`<br>`FmhaFwdSplitKVCombineKernel` `045134fc8920` | O 2.1e-03，LSE 4.8e-08 |
| `ck-splitkv` | `FmhaFwdSplitKVKernel` `45efe0cf10c3`<br>`FmhaFwdSplitKVCombineKernel` `6b267df0c2b3` | O 2.2e-03，LSE 4.0e-08，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-splitkv-append` | `FmhaFwdAppendKVKernel` `7fb951558a66`<br>`FmhaFwdSplitKVKernel` `45efe0cf10c3`<br>`FmhaFwdSplitKVCombineKernel` `6b267df0c2b3` | O 2.2e-03，LSE 3.0e-08，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-splitkv-empty-keys` | `FmhaFwdSplitKVKernel` `45efe0cf10c3`<br>`FmhaFwdSplitKVCombineKernel` `6b267df0c2b3` | O 2.1e-03，LSE 3.3e-08，无可见 key 的行 LSE 为 -inf，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-splitkv-one-split` | `FmhaFwdSplitKVKernel` `45efe0cf10c3`<br>`FmhaFwdSplitKVCombineKernel` `6b267df0c2b3` | O 2.2e-03，LSE 4.3e-08，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-varlen-bwd-deterministic` | `FmhaFwdKernel` `19beeda90e8d`<br>`FmhaBwdPrepareWorkspaceKernel` `e59de6aadd65`<br>`FmhaBwdOGradDotOKernel` `73ed0b05944c`<br>`DqAccPrezeroKernel` `343c2f4e1340`<br>`FmhaBwdDQDKDVKernel` `343c2f4e1340`<br>`FmhaBwdConvertQGradKernel` `86146a9d7b2c` | O 1.8e-03，dQ 3.2e-03，dK 3.3e-03，dV 2.5e-03 |
| `fa2-bwd` | `attn_fwd` `5cb9d681ad92`<br>`_bwd_preprocess` `9367e91f005b`<br>`bwd_kernel_fused_noncausal` `628c62471fab` | O 2.2e-03，LSE 5.0e-08，Delta 4.7e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa2-bwd-causal` | `attn_fwd` `6f1baa861802`<br>`_bwd_preprocess` `9367e91f005b`<br>`bwd_kernel_fused_causal` `37c4902432c9` | O 2.2e-03，LSE 5.4e-08，Delta 4.8e-08，dQ 2.3e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa2-fwd` | `attn_fwd` `5cb9d681ad92` | O 2.2e-03，LSE 4.9e-08 |
| `fa2-fwd-causal` | `attn_fwd` `6f1baa861802` | O 2.2e-03，LSE 5.0e-08 |
| `fa2-fwd-causal-masked-rows` | `attn_fwd` `30535f6b99d7` | O 1.9e-03，LSE 4.9e-08，无可见 key 的行 LSE 为 -inf、0.0 |
| `fa2-fwd-causal-window-alibi` | `attn_fwd` `01a13ddece9a` | O 1.9e-03，LSE 5.5e-08 |
| `fa2-fwd-window` | `attn_fwd` `f0ec1f6561c3` | O 2.1e-03，LSE 4.7e-08 |
| `fa2-kvcache-append` | `_fwd_kernel_splitK` `a99fc13ee28f`<br>`_splitK_reduce` `e9d8938d8879` | O 2.7e-03，LSE 6.1e-05，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-kvcache-one-split` | `_fwd_kernel_splitK` `a99fc13ee28f`<br>`_splitK_reduce` `ca31f82594c0` | O 2.5e-03，LSE 1.5e-04，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-kvcache-split` | `_fwd_kernel_splitK` `338001465dac`<br>`_splitK_reduce` `afcc9b05c8cc` | O 2.7e-03，LSE 5.9e-05，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-varlen-bwd` | `attn_fwd` `a13f07deaca5`<br>`_bwd_preprocess` `e331d7235e93`<br>`bwd_kernel_fused_noncausal` `f9788268f787` | O 1.8e-03，LSE 5.1e-08，Delta 4.6e-08，dQ 3.2e-03，dK 3.3e-03，dV 2.5e-03 |
| `fa2-varlen-fwd` | `attn_fwd` `a13f07deaca5` | O 1.8e-03，LSE 4.9e-08 |
| `fa2-varlen-fwd-empty-keys` | `attn_fwd` `a13f07deaca5` | O 1.8e-03，LSE 5.3e-08，无可见 key 的行 LSE 为 0.0 |
| `fa3-bwd` | `attn_fwd` `5cb9d681ad92`<br>`_bwd_preprocess` `9367e91f005b`<br>`bwd_kernel_fused_noncausal` `628c62471fab` | O 2.2e-03，LSE 5.0e-08，Delta 4.7e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa3-bwd-causal` | `attn_fwd` `6f1baa861802`<br>`_bwd_preprocess` `9367e91f005b`<br>`bwd_kernel_fused_causal` `b6fdefd75561` | O 2.2e-03，LSE 5.4e-08，Delta 4.8e-08，dQ 2.3e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa3-bwd-causal-window` | `attn_fwd` `916fea70644d`<br>`_bwd_preprocess` `9367e91f005b`<br>`bwd_kernel_fused_causal` `957902e92209` | O 2.1e-03，LSE 4.6e-08，Delta 4.7e-08，dQ 2.4e-03，dK 2.4e-03，dV 2.3e-03 |
| `fa3-bwd-shared-heads` | `attn_fwd` `8bc8dd855819`<br>`_bwd_preprocess` `9367e91f005b`<br>`bwd_kernel_fused_noncausal` `2a69adcfda39` | O 2.2e-03，LSE 5.0e-08，Delta 4.6e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa3-bwd-window` | `attn_fwd` `f0ec1f6561c3`<br>`_bwd_preprocess` `9367e91f005b`<br>`bwd_kernel_fused_noncausal` `0ea8deacf973` | O 2.1e-03，LSE 4.5e-08，Delta 4.6e-08，dQ 2.4e-03，dK 2.4e-03，dV 2.3e-03 |
| `fa3-fp8-fwd` | `attn_fwd` `a42b7045a4e0` | O 2.3e-02，LSE 2.4e-07 |
| `fa3-paged-decode` | `_fwd_kernel_splitK` `a43742a75770`<br>`_splitK_reduce` `e9d8938d8879` | O 2.7e-03，LSE 6.4e-05 |
| `fa3-paged-decode-fp8` | `_fwd_kernel_splitK` `462fde6c2fa8`<br>`_splitK_reduce` `e9d8938d8879` | O 3.3e-02，LSE 2.7e-03 |
| `gemm-bf16` | `_gemm_a16_w16_kernel…` `904a862ed931` | Y 1.7e-03 |
| `gemm-bf16-accumulate` | `_gemm_a16_w16_atomic_kernel…` `8c8c1a9f64ce` | Y 7.8e-08 |
| `gemm-fp8-blockscale` | `_gemm_a8w8_blockscale_kernel…` `fc8ed4168ddc` | Y 1.7e-03 |
| `gmm-bf16` | `gmm_kernel` `28228aa70fa0` | Y 1.7e-03 |
| `grouped-gemm-fp8` | `_grouped_gemm_kernel…` `4ae2227aeae8` | Y 1.7e-03 |
| `mhc-pre-gemm` | `mhc_pre_gemm_sqrsum_kernel` `6a60c8f7d5f8` | D 2.9e-07，sqr_sum 6.8e-08 |
| `mqa-logits` | `_gluon_fp8_mqa_logits_kernel…` `0c7c5461d8c6` | logits 5.0e-06 |
| `opus-bmm-fp8-accumulate` | `opus_gemm_gfx950_mxfp8_k_grouped…_plan` `477c26f8abcc`<br>`opus_gemm_gfx950_mxfp8_k_grouped…` `477c26f8abcc` | D 3.7e-08 |
| `opus-gemm-fp8-accumulate` | `opus_gemm_gfx950_mxfp8_k_grouped…_plan` `477c26f8abcc`<br>`opus_gemm_gfx950_mxfp8_k_grouped…` `477c26f8abcc` | D 3.8e-08 |
| `paged-mqa-logits` | `_gluon_deepgemm_fp8_paged_mqa_logits` `fdfa24c17e1d` | logits 1.3e-05 |

### gfx942

| 用例 | 启动的 kernel 与 HSACO 前 12 位 | 相对误差 |
| --- | --- | --- |
| `asm-bwd` | `fmha_fwd_hd128_bf16_rtna` `5a82037e8a11`<br>`fmha_bwd_hd128_odo_bf16` `5561f3959987`<br>`fmha_bwd_hd128_bf16_a32_rtna_psskddv` `e51047868e16`<br>`fmha_bwd_hd128_dq_convert_bf16_rtna` `89093b168d14` | O 2.1e-03，LSE 4.8e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `asm-bwd-causal` | `fmha_fwd_hd128_bf16_causal_rtna` `e2b65a55f340`<br>`fmha_bwd_hd128_odo_bf16` `5561f3959987`<br>`fmha_bwd_hd128_bf16_causal_br_a32_rtna_psskddv` `3acb44867ccb`<br>`fmha_bwd_hd128_dq_convert_bf16_rtna` `89093b168d14` | O 1.9e-03，LSE 4.8e-08，dQ 2.5e-03，dK 2.4e-03，dV 2.3e-03 |
| `asm-bwd-unequal` | `fmha_fwd_hd128_bf16_rtna` `5a82037e8a11`<br>`fmha_bwd_hd128_odo_bf16` `5561f3959987`<br>`fmha_bwd_hd128_bf16_a32_rtna_psskddv` `e51047868e16`<br>`fmha_bwd_hd128_dq_convert_bf16_rtna` `89093b168d14` | O 2.2e-03，LSE 4.6e-08，dQ 2.4e-03，dK 2.4e-03，dV 2.3e-03 |
| `asm-fwd-causal-masked-rows` | `fmha_fwd_hd128_bf16_causal_rtna` `e2b65a55f340` | O 1.9e-03，LSE 4.9e-08，无可见 key 的行 LSE 为 -inf |
| `asm-varlen-bwd` | `fmha_fwd_hd128_bf16_rtna_group` `f8d7e1dfc530`<br>`fmha_bwd_hd128_odo_bf16_group` `fdd909ba09f6`<br>`fmha_bwd_hd128_bf16_a32_rtna_pssk_group` `d41a29cb4fcb`<br>`fmha_bwd_hd128_dq_convert_bf16_rtna_group` `2aea173b4ca7` | O 1.8e-03，LSE 4.6e-08，dQ 3.2e-03，dK 3.3e-03，dV 2.5e-03 |
| `ck-bwd-deterministic` | `FmhaFwdKernel` `7fa27385bf09`<br>`FmhaBwdPrepareWorkspaceKernel` `6d5ea33fee34`<br>`FmhaBwdOGradDotOKernel` `65770a2d9c81`<br>`FmhaBwdDQDKDVKernel` `f0544d8367b2`<br>`FmhaBwdConvertQGradKernel` `e8a5f072b704` | O 2.3e-03，dQ 2.4e-03，dK 2.4e-03，dV 2.3e-03 |
| `ck-bwd-deterministic-head-104` | `FmhaFwdKernel` `7fa27385bf09`<br>`FmhaBwdPrepareWorkspaceKernel` `6d5ea33fee34`<br>`FmhaBwdOGradDotOKernel` `dfda89a285cc`<br>`FmhaBwdDQDKDVKernel` `a393b74ed376`<br>`FmhaBwdConvertQGradKernel` `75247336e71c` | O 2.3e-03，dQ 2.4e-03，dK 2.4e-03，dV 2.3e-03 |
| `ck-deepgemm-bf16` | `GroupedFlatmmKernel` `2ffaf84f6e72` | Y 3.3e-03，组外的 Y 0.0 |
| `ck-deepgemm-fp8` | `GroupedFlatmmKernel` `39e81ccf5dc2` | Y 3.3e-03，组外的 Y 0.0 |
| `ck-example-splitkv-128` | `FmhaFwdSplitKVKernel` `3d3fd3bc7f8e`<br>`FmhaFwdSplitKVCombineKernel` `8b653c6c773d` | CK 自带的 CPU 对照 通过 |
| `ck-example-splitkv-16` | `FmhaFwdSplitKVKernel` `3d3fd3bc7f8e`<br>`FmhaFwdSplitKVCombineKernel` `8b653c6c773d` | CK 自带的 CPU 对照 通过 |
| `ck-example-splitkv-32` | `FmhaFwdSplitKVKernel` `3d3fd3bc7f8e`<br>`FmhaFwdSplitKVCombineKernel` `8b653c6c773d` | CK 自带的 CPU 对照 通过 |
| `ck-example-splitkv-64` | `FmhaFwdSplitKVKernel` `3d3fd3bc7f8e`<br>`FmhaFwdSplitKVCombineKernel` `8b653c6c773d` | CK 自带的 CPU 对照 通过 |
| `ck-paged-varlen` | `FmhaFwdSplitKVKernel` `04041b31301e`<br>`FmhaFwdSplitKVCombineKernel` `c2156dd1b7ef` | O 2.0e-03，LSE 4.3e-08 |
| `ck-paged-varlen-many-splits` | `FmhaFwdSplitKVKernel` `04041b31301e`<br>`FmhaFwdSplitKVCombineKernel` `c2156dd1b7ef` | O 2.2e-03，LSE 4.8e-08 |
| `ck-splitkv` | `FmhaFwdSplitKVKernel` `6ac2b64bcd1a`<br>`FmhaFwdSplitKVCombineKernel` `989bec416f4b` | O 2.2e-03，LSE 4.0e-08，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-splitkv-append` | `FmhaFwdAppendKVKernel` `c417bbee1360`<br>`FmhaFwdSplitKVKernel` `6ac2b64bcd1a`<br>`FmhaFwdSplitKVCombineKernel` `989bec416f4b` | O 2.2e-03，LSE 3.0e-08，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-splitkv-empty-keys` | `FmhaFwdSplitKVKernel` `6ac2b64bcd1a`<br>`FmhaFwdSplitKVCombineKernel` `989bec416f4b` | O 2.1e-03，LSE 3.3e-08，无可见 key 的行 LSE 为 -inf，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-splitkv-one-split` | `FmhaFwdSplitKVKernel` `6ac2b64bcd1a`<br>`FmhaFwdSplitKVCombineKernel` `989bec416f4b` | O 2.2e-03，LSE 4.3e-08，K 缓存 逐位相等，V 缓存 逐位相等 |
| `ck-varlen-bwd-deterministic` | `FmhaFwdKernel` `8fbf0d661ff5`<br>`FmhaBwdPrepareWorkspaceKernel` `0cba104a0263`<br>`FmhaBwdOGradDotOKernel` `53dd611e1aca`<br>`DqAccPrezeroKernel` `23589d1c64f1`<br>`FmhaBwdDQDKDVKernel` `23589d1c64f1`<br>`FmhaBwdConvertQGradKernel` `7f3ed231fdd9` | O 1.8e-03，dQ 3.2e-03，dK 3.3e-03，dV 2.5e-03 |
| `ck-varlen-bwd-deterministic-head-104` | `FmhaFwdKernel` `8fbf0d661ff5`<br>`FmhaBwdPrepareWorkspaceKernel` `0cba104a0263`<br>`FmhaBwdOGradDotOKernel` `c82213a90efe`<br>`DqAccPrezeroKernel` `61dc9b68bfa1`<br>`FmhaBwdDQDKDVKernel` `61dc9b68bfa1`<br>`FmhaBwdConvertQGradKernel` `893867edebfb` | O 1.8e-03，dQ 3.2e-03，dK 3.3e-03，dV 2.2e-03 |
| `fa2-bwd` | `attn_fwd` `74faf337e9ff`<br>`_bwd_preprocess` `bcc995a5579e`<br>`bwd_kernel_fused_noncausal` `869899245727` | O 2.2e-03，LSE 5.0e-08，Delta 4.7e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa2-bwd-causal` | `attn_fwd` `77bda050bce2`<br>`_bwd_preprocess` `bcc995a5579e`<br>`bwd_kernel_fused_causal` `49b8fcad6589` | O 2.2e-03，LSE 5.4e-08，Delta 4.6e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa2-fwd` | `attn_fwd` `74faf337e9ff` | O 2.2e-03，LSE 4.9e-08 |
| `fa2-fwd-causal` | `attn_fwd` `77bda050bce2` | O 2.1e-03，LSE 5.0e-08 |
| `fa2-fwd-causal-masked-rows` | `attn_fwd` `69a85111c271` | O 1.9e-03，LSE 4.9e-08，无可见 key 的行 LSE 为 -inf、0.0 |
| `fa2-fwd-causal-window-alibi` | `attn_fwd` `11cb766750ac` | O 1.9e-03，LSE 5.5e-08 |
| `fa2-fwd-window` | `attn_fwd` `02be810421ec` | O 2.1e-03，LSE 4.7e-08 |
| `fa2-kvcache-append` | `_fwd_kernel_splitK` `0baa41c44a6d`<br>`_splitK_reduce` `8e64b5e971a3` | O 2.7e-03，LSE 6.1e-05，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-kvcache-one-split` | `_fwd_kernel_splitK` `0baa41c44a6d`<br>`_splitK_reduce` `47c3e93416d7` | O 2.5e-03，LSE 1.5e-04，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-kvcache-split` | `_fwd_kernel_splitK` `83b52a1fb9c5`<br>`_splitK_reduce` `96aac9610ff1` | O 2.7e-03，LSE 5.9e-05，K 缓存 逐位相等，V 缓存 逐位相等 |
| `fa2-varlen-bwd` | `attn_fwd` `eb2e80872134`<br>`_bwd_preprocess` `3fb2add4cdaf`<br>`bwd_kernel_fused_noncausal` `65371428e127` | O 1.8e-03，LSE 5.1e-08，Delta 4.6e-08，dQ 3.2e-03，dK 3.3e-03，dV 2.5e-03 |
| `fa2-varlen-fwd` | `attn_fwd` `eb2e80872134` | O 1.8e-03，LSE 4.9e-08 |
| `fa2-varlen-fwd-empty-keys` | `attn_fwd` `eb2e80872134` | O 1.8e-03，LSE 5.3e-08，无可见 key 的行 LSE 为 0.0 |
| `fa3-bwd` | `attn_fwd` `74faf337e9ff`<br>`_bwd_preprocess` `bcc995a5579e`<br>`bwd_kernel_fused_noncausal` `869899245727` | O 2.2e-03，LSE 5.0e-08，Delta 4.7e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa3-bwd-causal` | `attn_fwd` `77bda050bce2`<br>`_bwd_preprocess` `bcc995a5579e`<br>`bwd_kernel_fused_causal` `49b8fcad6589` | O 2.2e-03，LSE 5.4e-08，Delta 4.6e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa3-bwd-causal-window` | `attn_fwd` `f6668eb728d2`<br>`_bwd_preprocess` `bcc995a5579e`<br>`bwd_kernel_fused_causal` `30d8c0193660` | O 2.1e-03，LSE 4.6e-08，Delta 4.6e-08，dQ 2.4e-03，dK 2.4e-03，dV 2.3e-03 |
| `fa3-bwd-shared-heads` | `attn_fwd` `09bbc1c2e348`<br>`_bwd_preprocess` `bcc995a5579e`<br>`bwd_kernel_fused_noncausal` `04e8a91ae29d` | O 2.2e-03，LSE 5.0e-08，Delta 4.6e-08，dQ 2.4e-03，dK 2.3e-03，dV 2.3e-03 |
| `fa3-bwd-window` | `attn_fwd` `02be810421ec`<br>`_bwd_preprocess` `bcc995a5579e`<br>`bwd_kernel_fused_noncausal` `40c184b2da8a` | O 2.1e-03，LSE 4.5e-08，Delta 4.6e-08，dQ 2.4e-03，dK 2.4e-03，dV 2.3e-03 |
| `fa3-fp8-fwd` | `attn_fwd` `30230ca14f43` | O 2.3e-02，LSE 4.9e-08 |
| `fa3-paged-decode` | `_fwd_kernel_splitK` `9fa4b2f1981a`<br>`_splitK_reduce` `8e64b5e971a3` | O 2.7e-03，LSE 6.4e-05 |
| `fa3-paged-decode-fp8` | `_fwd_kernel_splitK` `2f4a58d336ae`<br>`_splitK_reduce` `8e64b5e971a3` | O 3.2e-02，LSE 2.8e-03 |
| `gemm-bf16` | `_gemm_a16_w16_kernel…` `5bac920e9fc4` | Y 1.7e-03 |
| `gemm-bf16-accumulate` | `_gemm_a16_w16_atomic_kernel…` `cee051b4eedd` | Y 7.8e-08 |
| `gemm-fp8-blockscale` | `_gemm_a8w8_blockscale_kernel…` `eda4ea4030f2` | Y 1.7e-03 |
| `gmm-bf16` | `gmm_kernel` `3fcff7584d21` | Y 1.7e-03 |
| `mhc-pre-gemm` | `mhc_pre_gemm_sqrsum_kernel` `f4ed8bd7359b` | D 2.9e-07，sqr_sum 6.8e-08 |
| `mqa-logits` | `_fp8_mqa_logits_kernel…` `b6ca87d01e30` | logits 4.2e-08 |
| `native-splitkv-128` | `fmha_fwd_d64_bf16_msk0_split` `a3abb7a04aaa`<br>`fmha_fwd_d64_bf16_combine` `8f2404fa9cf1` | O 5.6e-03，LSE 4.3e-08 |
| `native-splitkv-16` | `fmha_fwd_d64_bf16_msk0_split` `a3abb7a04aaa`<br>`fmha_fwd_d64_bf16_combine` `8f2404fa9cf1` | O 5.9e-03，LSE 3.8e-08 |
| `native-splitkv-256` | `fmha_fwd_d64_bf16_msk0_split` `a3abb7a04aaa`<br>`fmha_fwd_d64_bf16_combine` `8f2404fa9cf1` | O 5.6e-03，LSE 4.3e-08 |
| `paged-mqa-logits` | `_gluon_deepgemm_fp8_paged_mqa_logits` `e26f01247b51` | logits 6.7e-08 |

## 实测确认的行为

- FA2 前向在没有可见 key 的行上，Triton 写 `0.0` 或 `-inf`，ASM 写 `-inf`，原规格要求 `+∞`。CK 分片加合并写 `-inf`。
- AITER `mha_varlen_fwd(block_table=…)` 在两个镜像提交中均抛出 `UnboundLocalError`，在 `bd6c17ec` 中正常。
- 分片数大于 8 的 CK 合并结果见 [combine-splits.md](combine-splits.md)。
- `ck-varlen-bwd-deterministic` 在 `dqdkdv` 之前启动 `DqAccPrezeroKernel`，由它把 dQ 累加区写零。
- FlashAttention `num_splits=16` 在两个目标上均被拒绝：`num_splits greater than 8 is not supported`。
- `mhc_pre_gemm_sqrsum` 用未补齐的 `out` 调用时结果错误。gfx950 上 `(m, hc_mult3, K, split_k) = (96, 24, 1024, 4)` 的 D 相对误差为 0.17 至 0.41，补齐到 32 列后为 2.9e-7。`hc_mult3=32` 无需补齐，误差相同量级。

## 未完成的检查

- CK combine 的 FP16 输出只做了运行检查，见 [combine-splits.md](combine-splits.md)，没有保存代码对象。
- CK 用例的启动日志不含 kernel 参数值，`capture.json` 只记录网格和工作组大小。
- FlashAttention 注释所说 8 个以上分片结果错误的原因没有查明。
