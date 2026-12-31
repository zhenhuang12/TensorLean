# 上游原版测试与实测日志

2026-12-31 UTC 直接调用上游入口。用例、参考实现、容差和断言均取自列出的上游版本。本页记录选定的测试函数及其全部参数，结果仅覆盖所列范围。两张卡的运行环境见 [镜像和设备](../fa2-delta.md)。

## AMD 官方 FA2 数值测试

在对应版本的 ROCm/aiter 根目录，用 ROCm PyTorch 和一张独占卡执行。以下命令会使用 pytest 参数表的全部 29 行。

```bash
git rev-parse HEAD
python3 -m pytest -v --tb=short -ra op_tests/triton_tests/attention/test_mha_dao_ai.py::test_mha_dao_ai
```

| 设备 | 上游参数及断言 | 结果 | 原始输出 |
| --- | --- | --- | --- |
| MI355X gfx950 | [ROCm/aiter 581579ab](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/op_tests/triton_tests/attention/test_mha_dao_ai.py#L34) | 29 通过，0 跳过 | [pytest](aiter-gfx950.txt) |
| MI300X gfx942 | [ROCm/aiter e7d2453f](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/op_tests/triton_tests/attention/test_mha_dao_ai.py#L45) | 29 通过，0 跳过 | [pytest](aiter-gfx942.txt) |

fixture 设置 `mha_set_impl("dao_ai")`。29 组均对比 BF16 前向输出，其中 26 组还通过 autograd 对比 dQ、dK、dV。涵盖定长、变长接口、因果、滑窗、GQA、MQA 和非整块长度。变长测试使用上游选定的 `mode="full"`。反向用例基于两种精度的 PyTorch 参考结果计算容差。两次均有两条 Cython 弃用警告。[分派](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/attention/mha.py#L949) · [参考和容差](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/test_mha_common.py#L663)

两次都核对了镜像内测试文件、`aiter/test_mha_common.py` 和 `aiter/ops/triton/attention/mha.py` 与相应上游提交的文件摘要。gfx942 镜像有另外两个算子的本地改动。该函数比较公开输出和梯度，未单独断言预处理阶段的 Delta、`dq_accum`、HSACO 身份、竞态和终止性。

## Triton 掩码访存

在 Triton v3.8.0 源码根目录中使用匹配版本的 Triton。实测使用原始 `pytest.ini`、`python/test/conftest.py` 和 `test_core.py`。

```bash
python3 -m pytest -v --tb=short -ra python/test/unit/language/test_core.py::test_masked_load
```

MI355X gfx950 上 200 通过，0 跳过。测试对长度 128 和 512 的块将有效长度减少 0 至 4 个元素，比较有效输入和掩码填充值。它会写入尾部填充值。本仓 `vector-copy` 另要求尾部保持目标原值，这一性质仍需单独证明。[原始测试](https://github.com/triton-lang/triton/blob/v3.8.0/python/test/unit/language/test_core.py#L4466) · [pytest](triton-gfx950.txt)

## LLVM 汇编与内核描述符

在 LLVM 项目 `llvmorg-21.1.8` 的 `llvm/test/MC/AMDGPU/` 目录按原文件的正例 RUN 行执行。使用 AMD LLVM 23.0.0git 的 `llvm-mc`、本机 AMD LLVM 18.0.0git 的 `llvm-objdump` 和 FileCheck 14。汇编输入和断言均为上游原文件。只执行了下列正例。

```bash
set -o pipefail
llvm-mc -triple=amdgcn -mcpu=gfx950 -show-encoding < gfx950_asm_features.s | FileCheck --check-prefix=GFX950 --strict-whitespace gfx950_asm_features.s
llvm-mc -triple=amdgcn -mcpu=gfx942 -show-encoding < gfx942_asm_features.s | FileCheck --check-prefix=GFX942 --strict-whitespace gfx942_asm_features.s
llvm-mc -triple amdgcn-amd-amdhsa -mcpu=gfx942 -filetype=obj < amdhsa-kd-kernarg-preload.s -o - | llvm-objdump -s -j .rodata - | FileCheck --check-prefix=OBJDUMP amdhsa-kd-kernarg-preload.s
```

三条正例通过。将最后一条的汇编器换成本机 AMD LLVM 18.0.0git，描述符偏移 `0x30` 处得到 `0000ac00`，上游要求 `4000ac00`，FileCheck 拒绝。另试用 LLVM `fed1c49` 的 gfx950 用例时，镜像中的汇编器无法识别其 `amdgpu9.50` triple。复测时记录测试版本和实际工具版本。[gfx950](https://github.com/llvm/llvm-project/blob/llvmorg-21.1.8/llvm/test/MC/AMDGPU/gfx950_asm_features.s) · [gfx942](https://github.com/llvm/llvm-project/blob/llvmorg-21.1.8/llvm/test/MC/AMDGPU/gfx942_asm_features.s) · [描述符](https://github.com/llvm/llvm-project/blob/llvmorg-21.1.8/llvm/test/MC/AMDGPU/amdhsa-kd-kernarg-preload.s)

## TensorLean 官方证明与反证

官方 main `763e945` 的 `proofs` 指向 `948dc9e`。在本仓固定基线的本地 checkout 上通过 Lake 重放了下列原始 PTX 入口，复用现有构建缓存。其中 `BugDisproof` 给出违反 WritesLand 的证明。全量入口见 [官方说明](https://github.com/TensorLean/TensorLean.proof/tree/948dc9e985b96bd908e6a716c627393b2a728504#verification)。

```bash
lake -d proofs build +FA2.flash_fwd_splitkv_combine_kernel.d573306e14.Goal +FA2.flash_fwd_splitkv_combine_kernel.d573306e14.BugDisproof
```

在这两个官方提交中未找到对应的 AMDGPU Lean 证书。登记 AMD 正式通过仍需把实机程序绑定到独立命题，逐项核验形式化性质。[Goal](https://github.com/TensorLean/TensorLean.proof/blob/948dc9e985b96bd908e6a716c627393b2a728504/FA2/flash_fwd_splitkv_combine_kernel/d573306e14/Goal.lean) · [BugDisproof](https://github.com/TensorLean/TensorLean.proof/blob/948dc9e985b96bd908e6a716c627393b2a728504/FA2/flash_fwd_splitkv_combine_kernel/d573306e14/BugDisproof.lean)
