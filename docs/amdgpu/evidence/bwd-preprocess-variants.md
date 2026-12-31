# `_bwd_preprocess` 的特化版本与 32 位索引回绕

FA2 `flash_bwd_dot_do_o_kernel`（`Clear_dQaccum=false`）的四个 Goal 对应 AITER 的 `_bwd_preprocess`。Triton 按参数取值编译出多个代码对象。本页给出选择规则、完整列表、实测摘要和 `2^31` 字节以上存储的行为。四行仍为 `todo`。

AITER 行号取自 gfx950 镜像的 `581579ab`，路径前缀为 `aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/`。gfx942 镜像的 `e7d2453f` 中启动代码约提前 20 行。两个镜像的 Triton 3.8.0 使用同一个 `libtriton.so`。

## 选择规则

| 输入 | 特化 | 来源 |
| --- | --- | --- |
| 头维度、dtype、`IS_VARLEN`、`PRE_BLOCK` | `tl.constexpr`，每个取值一份代码 | `bwd.py` 2775 起的签名 |
| 整数等于 1，或 `None` | 编译期常量 | `native_specialize_impl` 实测 |
| 其他整数 | 32 位范围内为 `i32`，更大为 `i64`，`2^63` 起为 `u64`，`2^64` 起抛 `OverflowError` | 同上 |
| 整数被 16 整除（含 0） | 附加整除标记 `D` | 同上 |
| 指针 16 字节对齐 | 附加整除标记 `D` | 同上 |
| 张量存储不超过 `2^31 - 1` 字节 | 附加 `tt.pointer_range=32`，下文记为 `S` | Triton `backends/amd/compiler.py` 217-228 |
| `FLASH_ATTENTION_TRITON_AMD_AUTOTUNE`，默认开启 | Triton 逐个计时后选用最快的配置 | `utils.py` 138，`bwd.py` 225-241、334-343、413-424 |

自动调优的配置如下，格式为 (`PRE_BLOCK`, `waves_per_eu`, `num_stages`, `num_warps`)。

| 设备 | 配置 |
| --- | --- |
| gfx942，少于 304 CU | (64,1,1,8)、(64,2,2,8)、(128,2,1,4) |
| gfx942，304 CU（本机 MI300X） | (64,2,2,8)、(64,1,1,4) |
| gfx950 | (64,2,2,8)、(64,2,1,8)、(64,2,2,4)，前两个的代码相同 |

关闭自动调优时的配置见 `bwd.py` 50-130，已包含在上表中。`sweep` 模式不能由环境变量选中。

## 列表与覆盖证明

[BwdPreprocessSelect.lean](../../../specs/AMDGPU/AITER/BwdPreprocessSelect.lean) 定义 `variants`，每个配置 1,440 个：四个头维度，三个存储标记，`Out` 与 `DO` 步长是否全部被 16 整除，以及长度类别。[BwdPreprocessSelectProof.lean](../../../specs/AMDGPU/AITER/BwdPreprocessSelectProof.lean) 证明以下命题。

| 定理 | 内容 |
| --- | --- |
| `covers` | 整数参数都在 32 位内的每次启动恰好选中列表中的一个版本 |
| `tight` | 列表中的每个版本都有启动会选中 |
| `wide_strides_are_large` | 超出 32 位的步长要求存储超过 `2^31 - 1` 字节，长度为 1 的维度除外 |

`covers` 假设 `Arguments.Fit`。步长超出 32 位时 Triton 生成 `i64` 版本，这些版本以及长度为 1 的维度上的超宽步长不在列表内。

版本决定代码对象，这是对编译器的实测，未证明。gfx942 的 153,600 种和 gfx950 的 92,160 种 32 位参数组合均符合。

## 编译与分派

| 目标 | 配置数 | 不同的 HSACO | 经 AITER 分派的调用 | 分派到的不同对象 | `Delta` 最大绝对误差 |
| --- | ---: | ---: | ---: | ---: | ---: |
| gfx942 | 4 | 5,760 | 176 | 126 | 4.5e-6 |
| gfx950 | 3 | 2,880 | 176 | 116 | 3.9e-6 |

编译不需要 GPU。源码路径写在调试字符串里，必须是 `/tmp/aiter-clean`。分派到的对象摘要全部在离线表中。已采集的 `bcc995a5`、`3fb2add4`、`9367e91f`、`e331d723` 与离线结果逐字节相同。

gfx942 另用仓库中的 `specialise.py dispatch` 复跑 160 次调用，得到 184 次启动和 125 个不同对象，全部在表中，最大误差 4.6e-6。gfx950 的分派只用等价的临时脚本运行过，用仓库脚本复跑时没有等到节点。

```bash
specialise.py table --target gfx942 --aiter /tmp/aiter-clean
specialise.py dispatch --target gfx942 --aiter /tmp/aiter-clean
specialise.py wrap --target gfx942 --aiter /tmp/aiter-clean
```

工具为 [specialise.py](../../../tools/amdgpu/specialise.py)，在采集镜像内运行。结果在 [bwd-preprocess-variants.zip](bwd-preprocess-variants.zip)。

| 文件 | 内容 |
| --- | --- |
| `table-<gfx>.json` | 每个配置按 `variants` 的顺序列出 HSACO 的 SHA-256 |
| `dispatch-gfx942-paired.jsonl`、`dispatch-gfx950.jsonl` | 两个目标上的同一组 176 次调用 |
| `dispatch-gfx942.jsonl` | 仓库脚本的复跑 |
| `wrap-<gfx>.json` | `2^31` 个元素以上的运行 |

## 存储达到 `2^31` 字节以上

AITER 接受这种输入。`bwd.py` 4470-4790 和 `interface_v2.py` 没有大小检查。kernel 用 int32 计算元素索引（`bwd.py` 2806-2830）。没有 `tt.pointer_range` 的代码把索引符号扩展到 64 位，因此从元素 `2^31` 起的行会从其位置之前 `2^32` 个元素处读取。

实测形状为 `(2, 65600, 128, 128)`，每个张量 4.3 GB，步长都在 32 位内。张量内全为 1，张量外为 2 和 3，每行应得 128。

| 设备 | 代码对象 | 索引低于 `2^31` 的行 | 索引从 `2^31` 起的行 |
| --- | --- | --- | --- |
| MI300X，gfx942 | `d876fe39`，8 warps | 16,777,216 行均为 128 | 16,384 行均为 768 |
| MI355X，gfx950 | `4006f967`，4 warps | 16,777,216 行均为 128 | 16,384 行均为 768 |

命题 `LoadIndexWraps` 写在 [BwdPreprocessWrap.lean](../../../specs/AMDGPU/AITER/BwdPreprocessWrap.lean)：两种固件入口各有一个合法启动，其中某个 wave 从 `Out` 之前 `2^32` 个元素处读取，该地址在所有缓冲区之外，因此这次启动不满足 `Machine.Correct`。证书在主仓和证书 fork 的 `work-lowering-next` 分支，gfx942 用 `d876fe39`，gfx950 用 8 warps 的 `63a5aec5`。后者没有在设备上运行过。

变长版本和 `i64` 步长版本在同样大小下的行为尚未检查。

## 现有工具能处理的版本

以下只统计三个存储都不超过 `2^31 - 1` 字节的版本。各配置的代表程序按代码字去重后有 428 个，gfx942 为 260，gfx950 为 168。统计用 ISA 分支 `07b900f` 的解码器和符号执行分支 `74c2e94`。其余版本未统计。

| 状态 | 程序数 |
| --- | ---: |
| 能解码，符号执行到 `s_endpgm` | 180 |
| 能解码，符号执行还缺带进位的标量加减和 64 位标量移位的规则 | 120 |
| 不能解码，缺 DPP 模式 `row_shr`，同一段代码还用到 `row_bcast` 和 `row_mask` | 128 |

最后一类用逐行扫描求和，与已证程序的旋转加镜像不同，需要第二种归约证明。
