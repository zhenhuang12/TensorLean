# F2-8：`flash_bwd_convert_dq_kernel` 与 AITER `dq_convert`

FA2 `flash_bwd_convert_dq_kernel` 的四个 Goal 在非确定性调用中对应 AITER 提交的汇编二进制 `dq_convert`，在确定性调用中对应 CK `FmhaBwdConvertQGradKernel`。本页记录宿主分派、比例因子、地址上限和实测结果。四行在 gfx950 和 gfx942 上均为 `todo`。

`mha.py` 行号取自 AITER `581579ab`（gfx950）和 `e7d2453f`（gfx942）。

## 代码对象

| 目标 | 输入 | SHA-256 前缀 | `.text` 字数 |
| --- | --- | --- | ---: |
| gfx950 | 定长 | `39fec8ed6052` | 358 |
| gfx950 | 变长 | `638272b55e8a` | 369 |
| gfx942 | 定长，`rtna` | `89093b168d14` | 806 |
| gfx942 | 变长，`rtna` | `2aea173b4ca7` | 827 |

工作组为 256 个 work-item，网格为 `(ceil(L/64), heads, batch)`。描述符的 `compute_pgm_rsrc1` 均为 `0xc030f`：binary32 非规格化数清零，IEEE 与 DX10_CLAMP 关闭。gfx950 用 `v_cvt_pk_bf16_f32` 舍入。gfx942 加 `0x8000` 后取高半字，尾数居中时远离零舍入。

## 分派

[DqConvertDomain.lean](../../../specs/AMDGPU/AITER/DqConvertDomain.lean) 的 `Decision` 逐项给出文件和行号。

| 输入 | 去向 |
| --- | --- |
| batch 为 0 | 宿主拒绝 |
| 定长且长度不超过 16，或 `deterministic=True` | CK |
| gfx950，定长，`seqlen_k ≤ 256`，不论是否确定性 | `dq_shuffle` |
| 其余 | `dq_convert` |

## 比例因子

原 PTX kernel 计算 `dQ = Σ accum * c`。`dq_convert` 没有比例参数，只做转换。AITER 的梯度 kernel 从 kernarg `0x90` 把比例因子读入 `s47`，在写累加区之前相乘。对反汇编的寄存器跟踪结果如下，跟踪由脚本完成，未在 Lean 中证明。

| 对象 | 原子加 | 数据来自 `s47` 的乘积 | 数据为初始零 |
| --- | ---: | ---: | ---: |
| gfx950 `272de21c098a`、`a221dd425cd7` | 72 | 68 | 4 |
| gfx942 `e51047868e16`、`d41a29cb4fcb` | 44 | 40，经 LDS 中转 | 4 |

gfx942 的 LDS 地址寄存器没有逐个跟踪。

[DqConvertCompose.lean](../../../specs/AMDGPU/AITER/DqConvertCompose.lean) 写出组合义务。`GradientLeaves` 要求梯度 kernel 在 AITER 布局的累加区中留下误差逐元素不超过 `error` 的 `c * accum`，`ConvertsTo` 要求 `dq_convert` 对每个元素只做一次 BF16 舍入。`compose_expected` 证明两者合起来给出 PTX 规格的 `dq`。`GradientLeaves` 尚未证明，`ConvertsTo` 只对 gfx950 定长对象证明，目前只覆盖一个分片。

## 地址上限

`dq_convert` 用 32 位或 24 位运算计算一部分偏移，宿主不检查。以字节计的上限如下，充分性和必要性分别由 `bounds_suffice` 和 `limits` 证明，前提是 `storeOffset`、`loadOffset` 正确转写了指令，这一点只对 gfx950 定长对象证明。

| 量 | 上限 | 目标 |
| --- | --- | --- |
| dQ 行步长 | `2^23` | 两者 |
| dQ 头步长 | `2^32` | 两者 |
| 定长 dQ 的序列步长 | `2^32` | 两者 |
| 定长累加区一个序列内的偏移 | `2^32` | gfx942 |

序列步长的上限另有对真实程序的证明。两个序列各 131072 行、128 头、头维度 128 时，序列步长恰为 `2^32` 字节，两个序列的工作组同时有写往相同地址的未完成 store。`sequences_collide` 在两种固件入口下给出这样的可达状态，因此任何最终内存都不能使该启动满足 `Correct`。

| 目标 | 命题 | 证书模块 |
| --- | --- | --- |
| gfx950 | `SequencesCollide .gfx950 words descriptor` | `AMDGPU.gfx950.AITER.fmha_bwd_hd128_dq_convert_bf16.gfx950_39fec8ed60.BugDisproof` |
| gfx942 | `SequencesCollide .gfx942 words descriptor` | `AMDGPU.gfx942.AITER.fmha_bwd_hd128_dq_convert_bf16_rtna.gfx942_89093b168d.BugDisproof` |

## gfx950 定长对象的正确性证明

`Correct .gfx950 (bf16Flushed .gfx950) words descriptor` 已对采集对象 `39fec8ed6052` 证明，范围由 [DqConvertCorrect.lean](../../../specs/AMDGPU/AITER/DqConvertCorrect.lean) 的 `Pre` 给出，即一个分片、定长、头维度 104 至 128、`Served` 成立、dQ 各行不重叠、dQ 与累加区及 kernarg 不重叠，并且派发满足 ABI 的 `Legal`。两种固件入口、所有交错均包含在内。

证书模块为 `AMDGPU.gfx950.AITER.fmha_bwd_hd128_dq_convert_bf16.gfx950_39fec8ed60.Goal`，公理只有 `propext`、`Classical.choice`、`Quot.sound`。

| PTX 导出 | 命题 |
| --- | --- |
| `drf_holds` | `Goal.DataRaceFree` |
| `dlf_all_ctas` | `Goal.Terminates` |
| `all_structural` | `Goal.WritesLand` |
| `sgrid_frame_and_footprint` | `Goal.FrameAndFootprint` |
| `final_values` | `Goal.FinalValuesFlushed` |
| `write_fits` | `Goal.WriteErrorsFit` |

`WriteErrorsFit` 说明累加区的数在 BF16 可表示范围内时，`ConvertsTo` 成立，因此 gfx950 定长对象满足 `compose_expected` 的转换义务。gfx950 定长的 `storeOffset`、`loadOffset` 不再是未经证明的转写，`Internal/Addresses.lean` 从指令推出相同的地址。变长对象和 gfx942 对象仍依赖手工转写。

### 容差余量

PTX 规格 `flash_bwd_convert_dq_kernel_spec` 对 BF16 输出的容差是 `.scaled (16 / 1000) (1 / 100000)`，尺度为 `s = |c| · Σ |dq_accum|`。[DqConvertTolerance.lean](../../../specs/AMDGPU/AITER/DqConvertTolerance.lean) 的 `tolerances` 从该规格的 `Layout` 读出容差，规格文件没有改动。

`2^-126` 出现在导出命题 `Goal.WriteErrorsFit` 的 `ConvertsTo` 中，也出现在 `ComposeExpected` 的结论中。PTX 的容差没有随之改变，`tolerance_expected` 用规格原文的容差陈述最终结果。一个分片时 `s = |dq|`，累加区精确时：

```text
|存储值 - dq| ≤ s / 256 + 2^-126
容差          = 0.016 · s + 1e-5
余量          = 0.01209375 · s + (1e-5 - 2^-126)
```

`margin_expected` 证明这个等式，并证明对所有 `s ≥ 0` 余量大于 `9.9999e-6`。绝对项 `2^-126` 约为 `1.18e-38`，原先的 `2^-134` 约为 `4.6e-41`，两者都远小于 `1e-5`。

梯度 kernel 的误差 `e` 只要逐元素满足下式，结果就在容差内。这一步由 `tolerance_expected` 证明，梯度 kernel 是否满足尚未证明。

```text
e ≤ (0.01209375 · s + 1e-5 - 2^-126) / (1 + 1/256)
```

证书按描述符的冲零模式解码。`bf16Flushed` 先把非规格化操作数变为同号零再舍入，因此 `ConvertsTo` 的绝对误差项为 `2^-126`。手册没有写明 `v_cvt_pk_bf16_f32` 在该模式下的行为，依据是 gfx950 的实测，见 [flush-mode.md](flush-mode.md)。

## gfx942 缺少 `s_waitcnt`

采集到的两个 gfx942 对象把每对 BF16 数写入 LDS 再读回，随后写入 dQ。读回的 `ds_read_b32` 与使用其结果的 `buffer_store_dword` 之间只有 `s_barrier`，没有 `s_waitcnt lgkmcnt(0)`。每个对象的 16 条 dQ store 全部如此。gfx950 的两个对象没有这种用法。

CDNA3 手册 4.4 节要求程序用 `S_WAITCNT` 保证前面的操作已完成，`S_BARRIER` 条目说明 barrier 不等待任何计数器。因此 store 可能取到读回之前的寄存器值。

`reads_unfinished_load` 对定长对象证明：一个 1 × 64 × 2、d=128 的启动属于 `Served`，地址全部正确，但在两种固件入口下都有可达状态，其中 wave 0 将要使用尚未写回的寄存器。该状态在模型中是 `Faulty`，所以该启动不满足 `Correct`。

| 目标 | 命题 | 证书模块 |
| --- | --- | --- |
| gfx942 | `ReadsUnfinishedLoad .gfx942 words descriptor` | `AMDGPU.gfx942.AITER.fmha_bwd_hd128_dq_convert_bf16_rtna.gfx942_89093b168d.UnwaitedDisproof` |

变长对象只有反汇编检查，没有证书。上面的 gfx942 实测没有观察到由此产生的错误，说明这些运行中读回总是及时完成，不能说明手册保证这一点。

AITER `bd6c17ec` 提交的 gfx942 对象 `16fcd694d060`（定长）和 `ff585d2d5d19`（变长）与采集对象的反汇编只差 8 条 `s_waitcnt lgkmcnt(0)`，每处读回之后一条。同一搜索在这两个对象和 gfx950 定长对象上没有找到未完成的读取。该提交的 gfx950 对象与采集对象逐字节相同。

## gfx942 实测

MI300X，GPU 7，直接加载原始代码对象。数据为小整数，不检验舍入。

| batch × 行 × 头，d=128 | 定长对象的错误元素 | 变长对象的错误元素 |
| --- | ---: | ---: |
| 3 × 201 × 2，d 取 104、112、120、128 | 0 | 0 |
| 1 × 64 × 32767 | 0 | 0 |
| 1 × 64 × 32768 | 134217728 / 268435456 | 相同 |
| 1 × 65536 × 128 | 0 | 0 |
| 1 × 65600 × 128 | 1048576 | 0 |
| 1 × 131072 × 128 | 1074266112 / 2147483648 | 1048576 |
| 2 × 131072 × 128 | 3221749760 / 4294967296 | 2097152 |

gfx950 的这些边界尚无实测，只有 [固定输入的采集](capture-paths.md#带-verified_revision-的采集)。dccs 拒绝分配 MI355 分区，crusoe 两次查询均无空闲节点。

## CK `FmhaBwdConvertQGradKernel`

FlashAttention `928cdea0`，CK `6ea412f8`。新增的 gfx942 采集均通过 float64 对照：

| 用例 | 对象 | kernarg 字节 | dQ 相对误差 |
| --- | --- | ---: | ---: |
| `ck-bwd-deterministic` | `e8a5f072b704` | 80 | 2.4e-03 |
| `ck-bwd-deterministic-head-104` | `75247336e71c` | 80 | 2.4e-03 |
| `ck-varlen-bwd-deterministic-head-104` | `893867edebfb` | 128 | 3.2e-03 |

定长调用不启动 `DqAccPrezeroKernel`。gfx950 的定长采集待补。

变长 d=128 对象 `7f3ed231fdd9` 在 gfx942 上的边界：

| 输入 | 结果 |
| --- | --- |
| 1、2、132 个分片，小长度 | 正确 |
| 128 个分片，65535 行 | 正确 |
| 128 或 132 个分片，65536 行 | 全部元素错误，一个头的分片视图达到 4 GiB |
| dQ 65536 行 128 头 | 正确 |
| dQ 65540 行 128 头 | 981856 个元素错误 |
| dQ 131136 行 128 头，1 个分片 | 2097152 个元素错误 |

宿主能否产生这些分片数尚未核对。定长对象、d=104 对象和 gfx950 `86146a9d7b2c` 没有做边界测试。
