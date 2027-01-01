# `_bwd_preprocess` 的步长超出 32 位

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 4 个 Goal，只针对下表列出的实现的证书。

请你审批的是范围：现有证书只覆盖全部步长和长度参数都在 32 位有符号数范围内的启动。长度参数包括 Delta 的两个步长和最大行数 `longest`。范围的 Lean 定义是 [BwdPreprocessSelect.lean](../../../specs/AMDGPU/AITER/BwdPreprocessSelect.lean) 的 `Arguments.Fit`。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

存储超过 `2^31 - 1` 字节的启动见 [bwd-preprocess-storage.md](bwd-preprocess-storage.md)，grid 为正等条件见 [bwd-preprocess-launch.md](bwd-preprocess-launch.md)。

## 需要你先知道的事

这是**没有做完的证明**，没有发现 AMD 在这些启动上出错。你有两个选择。

- **批准**：接受证书不覆盖这些启动。
- **不批准**：为这些启动补证书，gfx942 需要 10,036 份，gfx950 需要 5,016 份。现有证书分别为 464 份和 232 份。批量证明没有启动，这 4 个 Goal 保持 `review`。

被排除的启动很特殊。存储不超过 `2^31 - 1` 字节时，这样的步长只可能出现在长度为 1 的维度，或没有任何行的变长输入上，地址计算中它总是乘以 0。Lean 定理 `wide_strides_are_large` 和 `Split.wide` 证明了这一点。例如 batch 为 1 的张量，其 batch 步长可以是任意值。PyTorch 的 `as_strided` 可以造出这样的张量。正常分配的张量是否会出现这种步长，没有查。

## PTX 要求

`o_batch_stride`、`o_row_stride`、`o_head_stride` 和 `do` 的三个步长是 64 位参数，规格只要求它们非负并被 8 整除（[156–158](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L156)、[161–162](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L161)）。长度为 1 的维度没有例外。

## AMD 的实际行为

AITER 把 `torch.Tensor.stride` 的结果原样传给 kernel（[gfx950 4769–4790](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4769-L4790)、[gfx942 4747–4768](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4747-L4768)），不检查大小。Triton 3.8.0 按取值决定参数类型：32 位有符号范围内为 `i32`，到 `2^63` 之前为 `i64`，从 `2^63` 起为 `u64`，从 `2^64` 起报错。因此步长超出 32 位的启动会用另一份代码对象，参数区的布局也不同，现有证书对它不成立。

在证书中，这一限制由三项共同给出：`LengthsFit` 限制 Delta 的步长和最大行数，代码对象的参数表规定，没有编译为常量的步长和长度各占 4 字节（指针占 8 字节），`Passed` 要求内存中的参数与该表一致。版本选择函数 `select` 本身不排除超宽步长。

按未修改的 AITER 离线编译全部可达组合，存储不超限时的结果如下。

| 架构 | 代码对象 | 不同的代码 | 需要的证书 |
| --- | ---: | ---: | ---: |
| gfx942 | 13,872 | 6,269 | 10,036 |
| gfx950 | 6,936 | 4,046 | 5,016 |

数据见 [bwd-preprocess-variants.md](../evidence/bwd-preprocess-variants.md#64-位步长)。

## 32 位以内的步长

32 位以内的步长也分到不同的代码对象，见 [bwd-preprocess-objects.md](bwd-preprocess-objects.md)。首批两份证书只服务 6 个输入步长全部被 16 整除、`L > 1` 的定长启动。步长只被 8 整除，或 `L` 为 1 因而编译成常量时，由其他证书承接。B 或 H 为 1 的启动仍可由这两份服务。

## 实测

没有运行过步长超出 32 位的启动。

## 各 Goal 的范围

| 范围 | 架构 | Goal | 包含 | 排除 |
| --- | --- | --- | --- | --- |
| `fa2-delta` | 两者 | `d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3` | `Arguments.Fit` | 有步长或长度参数不小于 `2^31` |

4 个 Goal 的定义域相同，全部声明受同样的限制。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-delta` | `AITER/_bwd_preprocess` |
