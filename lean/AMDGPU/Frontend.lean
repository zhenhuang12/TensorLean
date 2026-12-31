import AMDGPU.Frontend.Anchors
import AMDGPU.Frontend.AssertedSource
import AMDGPU.Frontend.CodeObject
import AMDGPU.Frontend.DecodeMode
import AMDGPU.Frontend.Descriptor
import AMDGPU.Frontend.Elf
import AMDGPU.Frontend.Kernel
import AMDGPU.Frontend.Launch
import AMDGPU.Frontend.LaunchAbi
import AMDGPU.Frontend.LineInfo
import AMDGPU.Frontend.Load
import AMDGPU.Frontend.Memory
import AMDGPU.Frontend.MessagePack
import AMDGPU.Frontend.Metadata
import AMDGPU.Frontend.Program
import AMDGPU.Frontend.Registers
import AMDGPU.Frontend.SourceAsserts
import AMDGPU.Frontend.Structured
import AMDGPU.Frontend.Targets
import AMDGPU.Frontend.Translate

/-! From a captured code object to a program: the container, the descriptor, the metadata, the decoder,
structured code, source locations and source assertions. -/
