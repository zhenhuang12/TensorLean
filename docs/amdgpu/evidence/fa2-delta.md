# FA2 Delta 实机采集和启动信息检查

2026-12-31 UTC 在官方 AITER FA2 `interface_v2.fwd` 和 `interface_v2.bwd` 的一次完整调用中观察到 `attn_fwd`、`_bwd_preprocess`、`bwd_kernel_fused_noncausal` 三次 Triton 启动。先预热，再通过 Triton 的加载和启动 hook 按函数句柄关联选中的 HSACO。两台机器分别使用其镜像自带的 AITER，对照上游 Git 树核验了 attention 和 Triton utils 目录中的 Python 源码，gfx950 分别为 8、30 个文件，gfx942 分别为 8、45 个。两份安装都未提供名为 aiter 的发行包版本元数据。源码提交和目录内容摘要见包内 `capture.json`。

包内 `revision` 表示两棵 Python 源码树匹配的上游提交。旧采集缺少安装版本的核实方式，回放时标为 `revision_method=legacy`。两个包可用于 ABI 回归，生产签收需另行采集已核实安装版本的证据。

| 目标 | 时间 UTC | AITER 源码匹配提交 | `_bwd_preprocess` SHA-256 | 代码字节 / warps |
| --- | --- | --- | --- | --- |
| [MI355X gfx950](fa2-delta-gfx950.zip) | 01:35:38 | [581579ab](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2775) | `599e2183dbd4fefd9531431eb3b424b36e351814e1fd461a54103d4f35530a60` | 1128 / 8 |
| [MI300X gfx942](fa2-delta-gfx942.zip) | 01:33:49 | [e7d2453f](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2770) | `acf68b04350e9809c77f4d6c1c95b603776282a3c91b2062599167c7b9f02432` | 1076 / 8 |

2026-12-31 06:16 UTC 在 SaFE `crusoe-hyperloom-dev` 的 MI355X 上另采一份 [来源已核实的 gfx950 包](fa2-delta-gfx950-git-head.zip)，`revision_method=git-head`。镜像自带的 AITER checkout 有一处与 FA2 无关的本地修改，采集工具拒绝使用，因此改从同一提交 `581579ab` 的干净 worktree 导入。随后用全新 Triton 缓存串行重跑三次，三次的代码对象摘要均与该包相同。

| 符号 | warps / stages | HSACO SHA-256 |
| --- | --- | --- |
| `attn_fwd` | 4 / 2 | `89051081f695920de5b59db97489221025abc3c8953715e4e111353a943b64d0` |
| `_bwd_preprocess` | 8 / 2 | `9367e91f005b3459cb85b609aead299a62ffafcb97aa2bf3bc87e95ab5d6743c` |
| `bwd_kernel_fused_noncausal` | 4 / 1 | `811b872114935b811701d97af9e587400d85339ac9fe5c2dc7339ded5f54723c` |

2026-12-31 07:04 UTC 在本机 MI300X 上采集了 [来源已核实的 gfx942 包](fa2-delta-gfx942-git-head.zip)，从 `e7d2453f` 的干净 worktree 导入，`revision_method=git-head`。首次运行与两次全新缓存重跑的代码对象摘要相同，Delta 最大绝对误差为 `4.76837158203125e-7`。

| 符号 | warps / stages | HSACO SHA-256 |
| --- | --- | --- |
| `attn_fwd` | 4 / 1 | `6a31b9f9563e4de3df75acaea41ab1ea79fcb5064d4264f7ed5e4f48456a676e` |
| `_bwd_preprocess` | 8 / 2 | `bcc995a5579e9871d4de104901840e53f5dd3a117408f78b26a30af7ef8354c2` |
| `bwd_kernel_fused_noncausal` | 4 / 1 | `365b305ca99f99f01b883a89731f503ade8dc7fc079d1ecd473f193f36b9d878` |

gfx950 新旧两包的 `_bwd_preprocess` 代码段与 descriptor 逐字节相同，HSACO 摘要却不同。现有合同按整个 HSACO 的摘要绑定程序，登记首个生产证书前需先确定如何处理这类非代码差异。复查该包时先解压，再用 `--case fa2-launch --capture-dir <目录>`。

镜像为 `lmsysorg/sglang`。gfx950 使用 SaFE 的 `v1.0.0-rocm10-mi35x@sha256:d7a39c6a632637e2a058ee96125deda3bc2972596bb2639cc0d101f68f3b366e`。gfx942 使用 `v0.5.22-rocm10-mi30x@sha256:5658cd0d8de0c68de10d2e349296f55ceff98053182fa87b2a7e942e5e7f3c2a`。两边均为 PyTorch 2.11.0+rocm10.0.0、HIP 7.15.26333、Triton 3.8.0，设备特性为 `sramecc+:xnack-`。

## 复现与证据边界

在相应镜像中使用一张独占卡，运行 [验证规程](../verification.md) 的硬件命令。固定随机种子 913，BF16，BSHD 为 `[1,128,2,128]`，无 dropout、无因果掩码、无局部窗口。对每行 Delta 比较 `sum(float32(O) * float32(dO))`，两次观测的最大绝对误差均为 `4.76837158203125e-7`。采样阈值为 `atol=rtol=1e-5`，原 Lean 规格的数值义务仍须独立证明。重新调优可能选择其他配置，按新产物重新检查。

每个 ZIP 包含 `capture.json`、`report.json` 和三个按 HSACO 摘要命名的目录，各有原代码对象、Triton 配置、TTIR、汇编、反汇编和 ELF 元数据。离线复查命令如下。

```bash
python3 tools/amdgpu/verify.py --target gfx950 --case fa2-launch
python3 tools/amdgpu/verify.py --target gfx942 --case fa2-launch
```

离线检查通过 `llvm-readobj --notes` 从同一份 HSACO 字节中重新提取 AMDGPU 元数据，核对采集文本。报告在每个启动的 `abi.instructions` 中列出 LLVM 助记符、XML 主名、编码、十进制 opcode、首个 PC 与出现次数。按 ELF 函数符号的字节范围统计静态指令，包含函数内填充，排除函数外填充。

回放时从 HSACO 的 `.wavefront_size` 取实际宽度，逐个与 Triton 配置、架构和 Lean 期望核对，写入 `abi.wavefront_size`。gfx950、gfx942 均属 GFX9，描述符第 458 位保留且必须为 0。该位在 GFX10、GFX11 才表示 wave32 选择。[LLVM 内核描述符表](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L7351)

| 真实符号 | gfx950 指令数 / 编码组合数 | gfx942 指令数 / 编码组合数 |
| --- | ---: | ---: |
| `attn_fwd` | 1167 / 90 | 1648 / 98 |
| `_bwd_preprocess` | 211 / 42 | 203 / 44 |
| `bwd_kernel_fused_noncausal` | 2321 / 93 | 3158 / 81 |

组合按 LLVM 助记符、XML 编码名和 opcode 去重。预处理分别有 40 和 42 个助记符，`v_and_b32_e32` 等可能带字面量扩展，需分别处理。先查两条预处理路径的 `ds_write_b64`（gfx950）与 `ds_write2_b32`（gfx942），以及后续 `s_waitcnt`、`s_barrier`、`ds_read_b32` 的可见性与同步条件。gfx942 在 12 月 30 日的运行中选中 4 个 warp，本轮选中 8 个，旧程序的证明须重新核对。

- `lean/Frontend/Kernel.lean` 目前覆盖 ELF64 AMDHSA 函数符号、descriptor 定位、机器标识、指令字节和 PC 连续性。Python 与 LLVM 的元数据提取属于受信边界。完整指令解码、CFG 和执行对应待补。
- `lean/PtxSem/Semantics/Launch.lean` 目前覆盖实际启动样本的 wave 大小、描述符与入口对齐、入口偏移、代码长度、kernarg 边界和互不重叠。Lean 同时拒绝错误架构、错误入口地址和零长度参数区。寄存器初值、地址空间和多 wave 执行待补。[Lean 启动检查](../../../lean/AMDGPU/Frontend/Launch.lean)
- `specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean` 目前仅有 Delta 抽样。原 8 个 Goal 中 4 个的 PTX 入口含 `ILb1E`，即 `Clear_dQaccum=true`，另 4 个为 `false`，实例清单见 [官方分派对照](dispatch-map.md)。AMD 的预处理阶段没有该参数。仍需核实并证明整体官方路径对状态的对应关系、变长、未修改区域、误差、安全性、终止与原反例。所有 Goal 和 BugDisproof 保持待办。[规格](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean)
