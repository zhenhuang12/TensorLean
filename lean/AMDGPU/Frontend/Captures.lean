import AMDGPU.Frontend.CodeObject

/-!
The code objects that AMD's official AITER FA2 kernels (`flash_attn_triton_amd`) compile to, captured
from runs on both targets. File names are the first digits of the SHA-256 of the contents.
-/

namespace AMDGPU.Frontend.Captures

def attnFwd950 : File := code_object% "Captures/89051081.hsaco"
def bwdPreprocess950 : File := code_object% "Captures/9367e91f.hsaco"
def bwdNoncausal950 : File := code_object% "Captures/811b8721.hsaco"
def attnFwd942 : File := code_object% "Captures/6a31b9f9.hsaco"
def bwdPreprocess942 : File := code_object% "Captures/bcc995a5.hsaco"
def bwdNoncausal942 : File := code_object% "Captures/365b305c.hsaco"

/-- `flush_cache` and `FmhaBwdConvertQGradKernel` in one code object, from FlashAttention's CK backend on
gfx942 and gfx950 (case `ck-varlen-bwd-deterministic` of the capture evidence). -/
def convertQGrad942 : File := code_object% "Captures/7f3ed231.hsaco"
def convertQGrad950 : File := code_object% "Captures/86146a9d.hsaco"

/-- AITER's assembly kernel `fmha_bwd_hd128_dq_convert_bf16`, whose descriptor leaves the kernarg size
unspecified. -/
def dqConvert950 : File := code_object% "Captures/39fec8ed.hsaco"

/-- An AITER Opus GEMM with its plan kernel. Its compiler writes the subarchitecture in `amdhsa.target`. -/
def opusGemm950 : File := code_object% "Captures/477c26f8.hsaco"

end AMDGPU.Frontend.Captures
