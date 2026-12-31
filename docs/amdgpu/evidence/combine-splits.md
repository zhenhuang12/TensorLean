# CK split-KV 合并的分片数检查

问题是 CK 的 `fmha_fwd_splitkv_combine` 在 8 个以上分片时是否正确。FlashAttention `928cdea0` 的 `csrc/flash_attn_ck/mha_fwd_kvcache.cpp` 480-481 拒绝 8 以上的值，注释称 `"Above 8 the combine kernel silently returns wrong results."`。

检查使用 CK 自己的入口 `tile_example_fmha_fwd`，源码为 FlashAttention 固定的 CK 子模块 `6ea412f8eb7ee27cc0c976d6952a6d4d3e725901`，未改动，`-v=1` 时由 CK 的 CPU 参考实现比较 O 和 LSE。设备为 MI355X（gfx950）和 MI300X（gfx942）。

## BF16，D128

每个分片数 96 次运行：定长与变长模式，`-iperm`、`-operm` 同取 0 或 1，长度 `(s, s_k)` 取 (256, 256)、(200, 8192)、(128, 16384)、(77, 1000)，种子 1 至 3，输入为均匀分布 `uf` 或正态分布 `nf` 各 48 次。表中为通过次数，两种架构都没有出现 LSE 误差。

| 分片数 | gfx950 `uf` | gfx950 `nf` | gfx942 `uf` | gfx942 `nf` |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 24 / 24 | 24 / 24 | 24 / 24 | 22 / 24 |
| 2 | 48 / 48 | 48 / 48 | 48 / 48 | 46 / 48 |
| 8 | 48 / 48 | 48 / 48 | 48 / 48 | 46 / 48 |
| 9 | 48 / 48 | 48 / 48 | 48 / 48 | 42 / 48 |
| 16、32、64、65、128 | 各 48 / 48 | 各 48 / 48 | 各 48 / 48 | 各 40 / 48 |

- 分片数为 1 时启动普通前向。变长模式的普通前向没有编译，输出 `not supported yet`，因此只有 24 次有结果。
- gfx942 未通过的运行都是 `s=256, s_k=256`，每次有 1 至 2 个 O 元素超出 CK 的 1e-2 容差，最大差 0.03125。1、2、8 个分片时同样出现，9 个以上分片时次数更多。**推断**：0.03125 等于 BF16 在 [4, 8) 内的一个最小间隔，属于舍入差异。证明的误差界需要容纳它。

命令形式：

```bash
tile_example_fmha_fwd -v=1 -prec=bf16 -mode=0 -b=2 -h=2 -d=128 -s=200 -s_k=8192 -lse=1 \
  -iperm=1 -operm=1 -init=uf -seed=1 -num_splits=16 -kname=1 -warmup=0 -repeat=1
```

另以 9、16、17、31、32、33、63、64、100、127、128 个分片检查不输出 LSE、因果掩码、GQA、单行 query、3 批 5 头及变长模式，`s_k` 取 16384、12345、2000，共 231 次。两种架构全部通过。

## FP16，D128

`-s=200 -s_k=16384 -lse=1`，定长与变长模式各一次。gfx950 的 2、8、16、64、128 个分片和 gfx942 的 2、16、128 个分片全部通过。FP16 没有保存代码对象。

## 已保存的采集

`ck-example-splitkv-16`、`-32`、`-64`、`-128` 保存 BF16 定长的代码对象。`ck-paged-varlen` 和 `ck-paged-varlen-many-splits` 经 AITER `bd6c17ec` 的公开入口 `mha_varlen_fwd` 启动变长 combine，两种架构上后者的网格都表明运行了 64 个分片，并与独立的 float64 参考比较。

CK 按上界 8、16、32、64、128 各编译一个 combine 实例，运行时选择。

## 256 个分片

CK 拒绝 128 以上的值：`num_splits greater than 128 is not supported`。`kLogMaxSplits=8` 的以下 8 个 Goal 允许 256 个分片，CK 只覆盖其中一部分输入：

- F3-1：`e190de16ea`、`sm90_09fc0f6038`、`sm90_52cb2de993`、`sm90_7a73de08a7`
- F3-2：`d8cb8a2227`、`ff82aa48d6`、`sm90_628535f8c5`、`sm90_8fccbc4242`

gfx942 的 AITER 原生 D64 BF16 定长路径可运行 256 个分片，O 的相对误差 5.6e-3，用例 `native-splitkv-256`，可作为 F3-2 中 BF16 Goal 的候选。gfx950 的同一调用不启动这条路径。其余情况没有找到支持 256 个分片的官方入口。这些行没有提出跳过，保持 `todo`。

## 未查明

FlashAttention 注释所述错误没有复现。CK 源码同为该仓库固定的子模块，差别可能在它的宿主代码或当时的 CK 版本。
