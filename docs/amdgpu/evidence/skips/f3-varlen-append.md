# f3-varlen-append

提案：gfx950 和 gfx942 跳过 `proofs/FA3/FlashAttnFwdSm90/b1c44e7c77/BugDisproof.lean`，即 [F3-8](../dispatch-map.md#实例归组)。原实例在变长 batch 中追加 KV。

## 检索

版本见 [检索的版本](README.md#检索的版本)。检索词：`k_new`、`v_new`、`seqlen_knew`、`appendkv`、`kvcache`、`Varlen is not`、`cu_seqlens_k_new`、`need_append_kvcache`。

| 实现 | 结果 |
| --- | --- |
| AITER v3 `fwd` | decode kernel 拒绝变长 |
| AITER v2 `fwd_kvcache` | 接口只有定长形状，KV 追加由 PyTorch 索引完成 |
| CK `fmha_fwd_appendkv` | 示例入口遇到 group 模式时改为 batch 模式，`example/ck_tile/01_fmha/fmha_fwd_runner.hpp`（`6ea412f8`）413-419：`fmha_fwd_appendkv() will be invoked. ignoring the 'mode' option` |
| FlashAttention CK 后端 | `flash_attn_with_kvcache` 只接受定长形状，`flash_attn_varlen_func` 没有追加参数 |

## 拒绝位置与实测

公开入口为 `interface_v3.fwd`，同时传入 `cu_seqlens_q`、`k_new` 和 `v_new`。

| 提交 | 位置 | gfx950、gfx942 的输出 |
| --- | --- | --- |
| `581579ab`、`e7d2453f` | `flash_attn_triton_amd/interface_v3.py` 216-217 | `NotImplementedError: Varlen is not yet supported with the decode kernel in the AMD Triton backend` |
| `bd6c17ec` | `attention/dao_ai/interface_v3.py` 215-216 | 同上 |

不带追加、只读缓存的变长 decode 报同一错误。

## 重查条件

上述 `NotImplementedError` 取消，或 CK 的 `appendkv` 支持 group 模式。
