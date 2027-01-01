"""The differences that every certificate of an official kernel must have on record.

One entry of `REQUIRED` names a family of kernels and, for groups of PTX goals, the classes of
`docs/amdgpu/differences/`. `?name` is an entry of `unwritten.json`, which has no page yet. Entries for the same
kernels and goals add up. `differences.py` compares this table with the pages in both directions, so renaming a kernel,
deleting a page or deleting an unwritten entry needs an edit here as well. A goal and kernel without an entry cannot be
registered. Give a certificate without any difference an entry with an empty string.

`ROWS` has the classes of the rows that are not goals. A row without an entry has no difference.
"""

BOTH = "gfx950 gfx942"

# Family: targets, then the kernels as in the folders of the certificates.
KERNELS = {
    "triton-forward": {BOTH: "AITER/attn_fwd"},
    "triton-delta": {BOTH: "AITER/_bwd_preprocess"},
    "triton-backward": {BOTH: "AITER/bwd_kernel_fused_noncausal"},
    "asm-forward": {
        "gfx950": "AITER/fmha_fwd_hd128_bf16 AITER/fmha_fwd_hd128_bf16_group",
        "gfx942": "AITER/fmha_fwd_hd128_bf16_rtna AITER/fmha_fwd_hd128_bf16_rtna_group",
    },
    "asm-forward-fp8": {
        "gfx950": "AITER/fmha_fwd_hd128_fp8_gfx950 AITER/fmha_fwd_hd128_fp8_group_gfx950",
        "gfx942": "AITER/fmha_fwd_hd128_fp8 AITER/fmha_fwd_hd128_fp8_group",
    },
    "asm-forward-fp8-gfx942": {
        "gfx942": "AITER/fmha_fwd_hd128_fp8 AITER/fmha_fwd_hd128_fp8_group"
    },
    "asm-delta": {
        BOTH: "AITER/fmha_bwd_hd128_odo_bf16 AITER/fmha_bwd_hd128_odo_bf16_group"
    },
    "asm-backward": {
        "gfx950": "AITER/fmha_bwd_hd128_bf16_a32_psskddv AITER/fmha_bwd_hd128_bf16_a32_psskddv_group"
        " AITER/fmha_bwd_hd128_bf16_a16_psskddv",
        "gfx942": "AITER/fmha_bwd_hd128_bf16_a32_rtna AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv"
        " AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group",
    },
    "asm-backward-causal": {
        "gfx950": "AITER/fmha_bwd_hd128_bf16_causal_br_a32_psskddv AITER/fmha_bwd_hd128_bf16_causal_br_a16_psskddv",
        "gfx942": "AITER/fmha_bwd_hd128_bf16_causal_br_a32_rtna_psskddv",
    },
    "asm-backward-a16": {"gfx950": "AITER/fmha_bwd_hd128_bf16_a16_psskddv"},
    "asm-backward-causal-a16": {
        "gfx950": "AITER/fmha_bwd_hd128_bf16_causal_br_a16_psskddv"
    },
    "asm-convert": {"gfx950": "AITER/fmha_bwd_hd128_dq_convert_bf16"},
    "asm-convert-gfx942": {"gfx942": "AITER/fmha_bwd_hd128_dq_convert_bf16_rtna"},
    "ck-forward": {BOTH: "CK/FmhaFwdKernel"},
    "ck-append": {BOTH: "CK/FmhaFwdAppendKVKernel"},
    "ck-split": {BOTH: "CK/FmhaFwdSplitKVKernel"},
    "ck-combine": {BOTH: "CK/FmhaFwdSplitKVCombineKernel"},
    "ck-delta": {BOTH: "CK/FmhaBwdOGradDotOKernel"},
    "ck-backward": {BOTH: "CK/FmhaBwdDQDKDVKernel"},
    "ck-convert": {BOTH: "CK/FmhaBwdConvertQGradKernel"},
}

# Group: the folder in the proof repository, then the instances. `!` marks the `BugDisproof.lean` of an instance.
GOALS = {
    "forward-even": "FA2/flash_fwd_kernel b211300add sm100_7e0b7a03f1 sm100_ee82cff400 sm90_865a5c6c44",
    "forward-varlen": "FA2/flash_fwd_kernel e222ebdbde sm100_1baba86277 sm100_ae8a308958 sm90_7a73229ae3",
    "forward-any-dim": "FA2/flash_fwd_kernel d2d2148642 sm100_025ad74804 sm100_ed948d0176 sm90_420008ed0f",
    "forward-bugs": "FA2/flash_fwd_kernel b211300add! sm90_27a4c5e5e2! sm90_418e105578! sm90_420008ed0f!",
    "splits-varlen": "FA2/flash_fwd_splitkv_kernel fd22aafdb1 sm100_52e23ef9e4",
    "splits-fixed": "FA2/flash_fwd_splitkv_kernel sm100_834ddf47d7 sm90_32797a3e78",
    "one-split-varlen": "FA2/flash_fwd_splitkv_kernel sm100_72990c81bf sm90_48a997bdd5",
    "one-split-fixed": "FA2/flash_fwd_splitkv_kernel sm100_d50681e4d7 sm90_099a264c7d",
    "split-bug": "FA2/flash_fwd_splitkv_kernel sm90_48a997bdd5!",
    "append-bug": "FA2/flash_fwd_splitkv_kernel sm90_9d01eddd77!",
    "combine-fa2": "FA2/flash_fwd_splitkv_combine_kernel a08a5c0632 d573306e14 e703fa89db f85840f010 ff7232eeea"
    " sm100_39d9702f4e sm100_5917d5459a sm100_8658ecb8dc sm100_be367b91fd sm100_d489e9421d sm100_e2cbadafb2"
    " sm100_fe97c4e96a sm90_0ce3a304e3 sm90_318582dc9f",
    "combine-bug": "FA2/flash_fwd_splitkv_combine_kernel d573306e14!",
    "delta-clear": "FA2/flash_bwd_dot_do_o_kernel sm100_c606f5f821 sm100_eb7de73db1 sm90_73490b0a0e sm90_82bb0af90f",
    "delta-keep": "FA2/flash_bwd_dot_do_o_kernel d091f5de45 sm100_2f93d3fb32 sm100_f64cc1f00b sm90_0fe11858d3",
    "delta-bug": "FA2/flash_bwd_dot_do_o_kernel sm90_82bb0af90f!",
    "backward-even": "FA2/flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel"
    " cc284c516e sm100_007c00fefd sm100_f1c1de48c8 sm90_2547bedbce",
    "backward-varlen": "FA2/flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel"
    " sm100_5be3ae0a6d sm100_c537daee20 sm90_1eb1a555e6 sm90_4c8bf76e69",
    "backward-bug": "FA2/flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel cc284c516e!",
    "convert-fa2": "FA2/flash_bwd_convert_dq_kernel"
    " sm100_34d799a439 sm100_92dafa3090 sm90_0a3cf1ea0b sm90_8a6783f887",
    "forward-fp8": "FA3/FlashAttnFwdSm90 sm90_8a3789d9a6",
    "paged-bug": "FA3/FlashAttnFwdSm90 sm90_05d097d619!",
    "combine-fa3": "FA3/FlashAttnFwdCombine b2d6e11d4d c9cda20d0f d230d26793 d503722890 d8ac482803 d8cb8a2227"
    " d9f96b04fe da43da0fec e02261e118 e190de16ea e2742d61c4 ef7d5978bc f45c31a177 ff82aa48d6 sm90_0586ad3ee5"
    " sm90_09fc0f6038 sm90_152a522bf8 sm90_1ccb5ba2e3 sm90_244354cbe9 sm90_2d94d7261a sm90_373da76ae8"
    " sm90_3e63ee1cdd sm90_46a49a9973 sm90_497e6c8744 sm90_4b2b185ce5 sm90_52cb2de993 sm90_591839f44e"
    " sm90_621653f9b3 sm90_6266c8be0d sm90_628535f8c5 sm90_79d0a375cc sm90_7a73de08a7 sm90_7bff061df4"
    " sm90_880fd34793 sm90_8ced5dee2d sm90_8fccbc4242",
    "preprocess": "FA3/FlashAttnBwdPreprocess e518ceb6a5 sm90_86c56b7081",
    "preprocess-bug": "FA3/FlashAttnBwdPreprocess e518ceb6a5!",
    "backward-plain": "FA3/FlashAttnBwdSm90 a432c8a67d sm90_54aefe98c6",
    "backward-grouped": "FA3/FlashAttnBwdSm90 b2656a37e7 sm90_56970d1c5e",
    "deterministic-plain": "FA3/FlashAttnBwdSm90 e671f468a0 sm90_0fb4469546",
    "deterministic-grouped": "FA3/FlashAttnBwdSm90 sm90_0b2555204f sm90_4a765dea3e",
    "convert-fa3": "FA3/FlashAttnBwdPostprocessConvertdQ f3c61f769c sm90_10e19f702e sm90_62eda604ba",
}

FORWARD = "forward-even forward-varlen forward-any-dim"
SPLITS = "splits-varlen splits-fixed one-split-varlen one-split-fixed"
DELTA = "delta-clear delta-keep"
BACKWARD = "backward-even backward-varlen"
PLAIN = "backward-plain backward-grouped"
DETERMINISTIC = "deterministic-plain deterministic-grouped"

# The open questions of every goal on the assembly and CK routes.
OPEN = "?device-premises-asm-ck ?result-form-asm-ck"
OPEN_FA2 = f"{OPEN} ?ptx-defects-asm-ck"

# (families, {goal groups: classes})
REQUIRED = [
    (
        "triton-forward",
        {
            FORWARD: "address-space device-premises execution-form forward-fixed-shape layout ptx-defects"
            " result-form",
            "forward-varlen forward-any-dim": "forward-lse",
            "forward-bugs paged-bug": "?bug-rows",
        },
    ),
    (
        "triton-delta",
        {
            "delta-keep": "address-space bwd-preprocess-launch bwd-preprocess-objects bwd-preprocess-storage"
            " bwd-preprocess-strides execution-form layout lds-same-value ptx-defects result-form",
            "delta-bug preprocess-bug": "?bug-rows",
        },
    ),
    (
        "triton-backward",
        {
            BACKWARD: "address-space backward-fixed-shape device-premises dq-scale execution-form layout"
            " lds-same-value probability-range ptx-defects result-form",
            "backward-bug": "?bug-rows",
        },
    ),
    (
        "asm-forward",
        {
            FORWARD: OPEN_FA2,
            "forward-even forward-varlen": "address-space layout official-route offsets",
            "forward-varlen": "parameters",
            "forward-varlen forward-any-dim": "forward-lse",
            "forward-any-dim": "?asm-forward-dim-range",
            "forward-bugs paged-bug": "?bug-rows",
        },
    ),
    (
        "asm-forward-fp8",
        {
            "forward-fp8": f"address-space official-route offsets parameters {OPEN} ?fp8-rounding",
            "paged-bug": "?bug-rows",
        },
    ),
    ("asm-forward-fp8-gfx942", {"forward-fp8": "fp8-format"}),
    (
        "asm-delta",
        {
            f"{DELTA} preprocess": "address-space layout official-route offsets",
            DELTA: OPEN_FA2,
            "delta-clear preprocess": "backward-host-steps",
            "preprocess": f"backward-natural-log parameters {OPEN}",
            "delta-bug preprocess-bug": "?bug-rows",
        },
    ),
    (
        "asm-backward",
        {
            BACKWARD: f"address-space backward-accumulator layout official-route offsets {OPEN_FA2}",
            "backward-varlen": "parameters",
            "backward-bug": "?bug-rows",
        },
    ),
    (
        "asm-backward asm-backward-causal",
        {
            PLAIN: "address-space backward-accumulator backward-natural-log layout official-route offsets parameters",
            f"{PLAIN} {DETERMINISTIC}": f"{OPEN} keyless-rows",
            DETERMINISTIC: "?asm-deterministic-range",
            "backward-grouped deterministic-grouped": "backward-host-steps",
        },
    ),
    ("asm-backward-a16", {BACKWARD: "accumulator-order"}),
    ("asm-backward-a16 asm-backward-causal-a16", {PLAIN: "accumulator-order"}),
    (
        "asm-convert",
        {
            "convert-fa2": "address-space dq-convert-range dq-scale execution-form layout result-form"
            " ?dq-convert-structure"
        },
    ),
    ("asm-convert-gfx942", {"convert-fa2": "?dq-convert-gfx942-wait"}),
    (
        "ck-forward",
        {
            FORWARD: OPEN_FA2,
            "forward-any-dim": "address-space layout offsets parameters",
            "forward-even forward-varlen": "?ck-forward-range",
            "forward-varlen forward-any-dim": "forward-lse",
            "forward-bugs paged-bug": "?bug-rows",
        },
    ),
    ("ck-append", {"append-bug": "?bug-rows"}),
    (
        "ck-split",
        {
            SPLITS: f"address-space forward-splits offsets {OPEN_FA2}",
            "splits-varlen one-split-varlen": "layout",
            "one-split-varlen one-split-fixed": "forward-lse",
            "split-bug append-bug": "?bug-rows",
        },
    ),
    (
        "ck-combine",
        {
            "one-split-varlen one-split-fixed": f"address-space forward-lse forward-splits {OPEN_FA2}",
            "combine-fa2": f"address-space combine {OPEN_FA2}",
            "combine-fa3": f"address-space combine {OPEN}",
            "combine-bug": "?bug-rows",
        },
    ),
    (
        "ck-delta",
        {
            f"{DELTA} preprocess": "address-space ?ck-delta-range",
            DELTA: OPEN_FA2,
            "delta-clear preprocess": "backward-host-steps",
            "preprocess": f"backward-natural-log {OPEN}",
            "delta-bug preprocess-bug": "?bug-rows",
        },
    ),
    (
        "ck-backward",
        {
            BACKWARD: f"address-space backward-accumulator {OPEN_FA2} ?ck-backward-range",
            f"{PLAIN} {DETERMINISTIC}": "address-space backward-accumulator backward-natural-log"
            f" {OPEN} keyless-rows",
            PLAIN: "?ck-backward-range",
            DETERMINISTIC: "layout offsets",
            "backward-grouped deterministic-grouped": "backward-host-steps",
            "backward-bug": "?bug-rows",
        },
    ),
    (
        "ck-convert",
        {
            "convert-fa2 convert-fa3": f"address-space layout offsets parameters {OPEN}",
        },
    ),
]

# `lean` and `instr` rows of `coverage.tsv` with a difference, and their classes. They hold for both targets.
ROWS = {
    "bfe": "exact-values",
    "cvt": "exact-values",
    "cvtFromF8x2": "exact-values",
    "cvtPack": "exact-values",
    "cvtToF8x2": "exact-values",
    "fbin": "exact-values",
    "ffma": "exact-values",
    "ffmaMix": "exact-values",
    "fmax3": "exact-values",
    "fsetp": "exact-values",
    "ibin": "exact-values",
    "mmaSync": "exact-values",
    "redux": "exact-values",
    "setp": "exact-values",
    "shr": "exact-values",
    "wgmma": "exact-values",
    "bar": "barrier-late-wait barrier-shared-wave",
    "cpAsyncArrive": "expect-after-copy",
    "lean/Reconstruct/DlfDrf/FwdPipe2D.lean": "pipeline-waves",
    "lean/Reconstruct/DlfDrf/MqaPipeModel.lean": "pipeline-waves",
    "lean/Reconstruct/DlfDrf/Mqa2LoopModel.lean": "pipeline-waves",
}


def row_differences(rows=ROWS):
    """(target, no kernel, row) to the classes, in the form of `required_differences`."""
    return {
        (target, "", row): set(classes.split())
        for row, classes in rows.items()
        for target in BOTH.split()
    }


def kernel_targets(kernels=KERNELS):
    """`<provider>/<kernel>` to the targets that its code object is built for."""
    result = {}
    for family in kernels.values():
        for targets, names in family.items():
            for name in names.split():
                result.setdefault(name, set()).update(targets.split())
    return result


def group_sources(group, goals=GOALS):
    """The `source` paths of a goal group, as in `coverage.tsv`."""
    folder, *instances = goals[group].split()
    return [
        f"proofs/{folder}/{name.removesuffix('!')}/{'BugDisproof' if name.endswith('!') else 'Goal'}.lean"
        for name in instances
    ]


def required_differences(required=REQUIRED, kernels=KERNELS, goals=GOALS):
    """(target, kernel, source) to the classes and the unwritten entries, which start with `?`."""
    result = {}
    for families, rules in required:
        members = [
            (target, name)
            for family in families.split()
            for targets, names in kernels[family].items()
            for target in targets.split()
            for name in names.split()
        ]
        for groups, classes in rules.items():
            sources = [
                source
                for group in groups.split()
                for source in group_sources(group, goals)
            ]
            for target, name in members:
                for source in sources:
                    result.setdefault((target, name, source), set()).update(
                        classes.split()
                    )
    return result
