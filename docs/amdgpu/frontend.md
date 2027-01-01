# 前端对照：PTX 文本与 AMD code object

PTX 前端读取编译器输出的文本。AMD 前端读取采集到的 HSACO 文件，在 Lean 内从 ELF 字节得到指令字、descriptor、kernarg 布局、段大小、target 和入口。证书对文件本身陈述定理。

```lean
import AMDGPU.Frontend.LoadCases

def file : File := code_object% "kernel.hsaco"
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem accepted : file.load.isOk = true := by decide +kernel
def program : Loaded := file.load.get accepted
```

六份采集件的装载结果已各由一个模块检查一次，见 [Programs](../../lean/AMDGPU/Frontend/Programs)。证书导入后直接使用，不再重复装载：

```lean
import AMDGPU.Frontend.Programs.BwdPreprocess950

-- Captures.bwdPreprocess950_loaded : bwdPreprocess950.load = .ok bwdPreprocess950Program
```

`loaded_program%` 生成的字面量不受信，由上述定理核对。`loaded_expected`、`programs_expected`、`wrong_programs_expected` 见 [ProgramCases](../../lean/AMDGPU/Frontend/ProgramCases.lean)。

命题带有参数 `file : AMDGPU.Frontend.File` 时，[verify.py](../../tools/amdgpu/verify.py) 用自己读取的采集件字节填入该参数，再与证书的定理类型比较。翻转一个字节、换用其他采集件或其他 target 都会被拒绝。

[load_expected](../../lean/AMDGPU/Frontend/LoadCases.lean) 给出 `program.kernel`、`program.table` 和 `program.structured` 与文件的对应关系，下表各定理由此适用。`code_object%` 在编译时读取文件并生成字节的数值，这一步受信。

预期命题在 `*Spec.lean`，证明在 `*Cases.lean`。`Translate` 的一般性证明在 `Translate.lean`。六份采集件在 [Captures](../../lean/AMDGPU/Frontend/Captures.lean)。

## Lex

| PTX 声明 | 对证书作者的保证 | AMD 对应 |
| --- | --- | --- |
| `Tok`、`LTok`、`isWordChar`、`digitVal`、`natIn`、`literal?`、`takeWord`、`tokLine`、`tokens` | 文本变为带行号的记号，非法字符报错 | `File`、`field`、`read`、`slice`、`words`、`bytes`、`sections`、`symbols`。`field_expected`、`read_expected`、`lists_expected`、`slice_expected` 说明每个数是哪些字节，越界读取报出字节位置。`slice_expected` 是充要条件：区间在文件内时才有结果，且结果只含这些字节 |
| `tokens` 返回的 `.version`、`.target` 头 | 目标可知 | `File.target`。`header_expected` 是充要条件：头部的 12 个固定字段、ABI 版本 3 或 4、`e_flags` 的处理器和特性都符合 [LexFormsSpec](../../lean/AMDGPU/Frontend/LexFormsSpec.lean) 中独立写出的表。`captured_files_expected`、`wrong_files_expected` |
| 记号流中没有的内容报错 | 文件只有一种读法 | `File.container`，见[容器](#容器)。`section_check_expected`、`section_forms_expected`、`segment_forms_expected`：对任意文件，读取成功则每个节的名字、类型、标志、地址和每个段的类型、标志都在独立的表中，段内容在文件内且装载地址递增。反例见 `wrong_sections_expected`、`unsupported_sections_expected`、`wrong_segments_expected`、`wrong_dynamic_expected`、`wrong_symbols_expected`、`wrong_static_expected` |
| `lineLocs`、`lineChains` | 每行指令的源码位置和内联调用链 | `File.lineInfo`、`LineInfo.location`、`sites`、`chain`。`line_table_expected`、`line_program_expected`、`attribute_forms_expected`、`unit_expected`：对任意字节，读取成功则行号程序的每个操作、标准操作码表、文件号、属性 form 和编译单元头都属于 [LineProgramSpec](../../lean/AMDGPU/Frontend/LineProgramSpec.lean) 按 DWARF 4 写出的规则。`ranges_expected`、`location_expected`、`sites_expected`、`captured_lines_expected`、`wrong_lines_expected` |

## Env

| PTX 声明 | 保证 | AMD 对应 |
| --- | --- | --- |
| `POp` | 操作数的语法 | 无文本操作数，由 `Decode.instruction` 从编码字段直接得到 |
| `RegDecl`、`index?`、`reg?`、`reg`、`regOrSink`、`opnd` | 只引用已声明的寄存器 | `checkRegisters`、`registers_expected`：寄存器都在 descriptor 分配的范围内。`register_messages_expected`：第一个越界寄存器连同字的位置和名字报出。`named_reads_expected`、`named_writes_expected`、`named_memory_expected`：指令读写的每个寄存器都在受检查的列表中 |
| `sym`、`addr` | 符号与参数名解析为地址 | `File.symbols`、`File.symbol`（`symbol_expected` 是充要条件，`symbol_messages_expected` 给出每种拒绝的消息，另有 `two_kernel_containers_expected`、`wrong_pairs_expected`、`wrong_symbols_expected`）、`Kernel.argument`、`argumentNamed`（`argument_expected`、`argument_messages_expected`） |
| `label` | 分支目标存在 | `checkTargets`（`targets_expected`）：执行始终停留在指令起点，`s_branch` 和 `s_cbranch` 都不能指向代码之前。`target_messages_expected`、`entry_messages_expected`：拒绝时报出字的位置 |

## Instr

| PTX 声明 | 保证 | AMD 对应 |
| --- | --- | --- |
| `ityOf`、`ftyOf`、`ctyOf`、`spaceOf`、`cmpOf`、`fcmpOf`、`sregOf`、`irndOf`、`frnd`、`cacheOps`、`ldCacheHints`、`nope`、`only`、`memOrder`、`memStrength`、`fmodsOf`、`nearest`、`opWidth`、`vecWidth`、`coordsOf` | 类型和修饰符逐项识别，未知项报错 | `Decode.instruction` 按编码识别字段 |
| `atomOf`、`bulkReduceOf`、`barrier`、`wgElemOf`、`wgmmaOf`、`tcgen05Of`、`bulkStoreOf`、`clcOf`、`tmaMulticastOf`、`build` | 助记符与操作数变为一条 `Instr` | `Decode.code`。`table_expected`、`code_expected`：每个字属于一条指令，指令由该位置的字按文件的 target 解码。`captured_instructions_expected`、`wrong_instructions_expected`、`wrong_target_expected` |

单条编码的含义见 [InstrFormsSpec](../../lean/AMDGPU/Frontend/InstrFormsSpec.lean)。预期指令由反汇编文本得出，不经过解码器，生成脚本为 [test_instr_forms.py](../../tests/amdgpu/test_instr_forms.py)。

- `forms_expected`：六份采集件中的 397 种指令形式各取一例，另加 1126 条由 LLVM 汇编的编码（gfx942 551 条，gfx950 575 条），解码结果与反汇编一致。
- `changed_bit_expected`：上述每条编码翻转任意一位，结果为拒绝或另一条指令。读写指令的缓存控制位 `SC0`、`SC1`、`NT` 除外，解码不区分它们。
- `only_gfx950_expected`、`unsupported_forms_expected`：不支持的编码在所在的字被拒绝。

同一形式的其他寄存器号和立即数由 [decode_isa.py](../../tests/amdgpu/decode_isa.py) 编译执行核对，六份采集件的 10277 条指令无差异，这部分不是定理。gfx950 的编码由其采集镜像中的 LLVM 汇编，本机 LLVM 不支持 gfx950。

## Kernel

| PTX 声明 | 保证 | AMD 对应 |
| --- | --- | --- |
| `Param`、`Kernel`、`paramBytes`、`Module`、`Module.kernel?` | 参数偏移、入口和模块来自文本 | `Param`、`Metadata`、`Descriptor`、`Kernel`、`File.kernel`、`File.kernels`。`kernel_expected`、`kernel_unique_expected`、`readers_agree_expected`、`wrong_readers_expected`、`captured_kernels_expected`、`kernel_names_expected`、`two_kernel_metadata_expected`、`two_kernel_reads_expected`、`kernels_apart_expected` |
| `globalBase`、`GlobalVar`、`layout`、`initGlobal`、`intSize`、`initData`、`varDecl`、`elemSize`、`alignUp` | 全局变量的布局和初值 | 链接器已完成布局。`Container.variables`、`File.initialByte`。`loaded_sections_expected`、`variables_expected`、`two_kernel_containers_expected`、`wrong_globals_expected`。含初值的变量和重定位被拒绝，见[容器](#容器) |
| `SharedVar`、`groupBytes`、`sharedVar` | 组内存的布局 | 大小由 descriptor 和派发包给出，两处须一致。`kernel_expected` |
| `Item`、`KSt`、`St`、`P`、`lineNo`、`fail`、`peek`、`next`、`expect`、`word`、`number`、`isSym`、`isWord`、`skipStmt`、`skipBlock`、`signed`、`operand`、`instruction`、`classOf`、`declare`、`regDecl`、`skipFunc`、`param`、`pushScope`、`popScope`、`block`、`perfDirectives`、`entry`、`func`、`module`、`front` | 文本解析，错误带行号 | ELF、descriptor 和 MessagePack 读取，错误带字节位置。`wrong_kernels_expected`、`wrong_names_expected`、`wrong_descriptors_expected`、`wrong_metadata_expected`、`edited_files_expected` |
| `POp.mapNames`、`POp.names`、`maxScope`、`nextRegIndex`、`inlineBody`、`inlineCalls`、`expandCvtRelu`、`stripAbortPrintf`、`withRotatedCopies` | 展开函数调用和伪指令 | 编译器已完成，机器码无须变换。`s_swappc` 等调用指令由解码器拒绝 |
| `parseModule`、`parseEntry`、`parse`、`problems`、`kernelProblems`、`KSt.kernel`、`KSt.problems`、`KSt.labels`、`KSt.instrs`、`Globals`、`globalsOf`、`ginstr`、`Kernel.reg?` | 一次调用得到 kernel 或问题 | `File.onlyKernel`、`File.load`、`File.loadKernel`（`load_expected`、`load_kernel_expected`）、`kernelNames`、`checkedCode`。只报告首个问题 |
| `translatedE`、`translated`、`endsInBranch` | 结构化程序 | `translate`、`File.load` |
| `clusterDims`、`launchCluster`、`threads` | 启动形状 | AMD 派发没有 cluster。`Kernel.abi`、`launchArgs` 给出 `Lowering` 使用的启动接口。`abi_expected`、`captured_abi_expected` |

descriptor 的舍入、非规格化、IEEE、DX10_CLAMP、TG_SPLIT 等模式及寄存器数见 `modes_expected`、`registers_expected`、`wrong_modes_expected`、`reserved_bits_expected`、`wrong_counts_expected`、`wrong_registers_expected`。

### `KernelExpected`

[KernelBytesSpec](../../lean/AMDGPU/Frontend/KernelBytesSpec.lean) 直接对文件字节陈述 `file.kernel name` 的返回值，只借用 `File.field` 和结果的类型。ELF、MessagePack 和 descriptor 的字段位置在其中另写一遍。

- `kernel_expected`：返回的每个字段都由字节给出，descriptor 的模式、寄存器数、预装入和参数布局满足启动要求。
- `kernel_unique_expected`：对给定文件和名称，满足该命题的 kernel 至多一个。
- `readers_agree_expected`：任何满足同一命题的读取器，在两者都接受的文件上返回同一个 kernel。
- `wrong_readers_expected`：把某个字段改错的 53 个读取器都不满足该命题。

该命题约束被接受的结果。拒绝所有文件的读取器也满足它，这由各 `captured_*_expected` 排除。

### 容器

`File.container` 核对 ELF 的重复描述，任何矛盾都带字节位置拒绝。

| 内容 | 要求 |
| --- | --- |
| 节 | 名称不重复，类型和标志与 `sectionForms` 一致。装载的节有序、不重叠，位置和权限与所在的段一致 |
| 段 | 类型和标志与 `segmentForms` 一致，装载的段有序、不重叠。`PT_DYNAMIC`、`PT_NOTE` 与对应的节一致 |
| 动态表 | 恰有 `DT_SYMTAB`、`DT_SYMENT`、`DT_STRTAB`、`DT_STRSZ`、`DT_GNU_HASH`、`DT_HASH` 和结尾，值与各节一致 |
| 符号 | 核对类型、绑定、可见性、所属节和范围，互不重叠，名称不重复。每个 kernel 与其 `.kd` 成对。`.dynsym` 与 `.symtab` 的全局符号相同 |
| metadata | `.symbol` 等于 `.name` 加 `.kd`，与符号一一对应。`.address_space` 与参数种类对应 |

采集到的 127 份官方 code object 中没有重定位、`.data` 或带初值的变量。变量只有 HIP 加入的一字节 `__hip_cuid_*`，位于 `.bss`。因此 `.bss` 变量受支持，其余形式报 `section … is not supported`、`dynamic entry of type …` 或类型不符。单份文件有 1 至 6 个 kernel，另有两份各 268 个。

`Captures.convertQGrad942` 和 `convertQGrad950` 是 FlashAttention CK 后端的两份官方文件，各有两个 kernel 和一个变量，来自[采集件](evidence/capture-paths.md) `ck-varlen-bwd-deterministic`。预期值取自 `llvm-readelf`。

### `MODE` 与其他生成器的对象

程序在 descriptor 给出的模式中解码。`Decode.code` 的结果是 `Unmoded`，它不是程序，只有 `Decode.codeInMode` 给出程序。`Kernel.code` 取文件中 descriptor 的模式，`Lowering.Abi.mode` 没有默认值，遗漏模式的启动接口无法通过编译。

| 定理 | 内容 |
| --- | --- |
| `moded_expected` | 每个字只有一个模式，字 0 和字 64 取 descriptor 的模式，后继指令沿用当前模式，`s_setreg` 除外。每条指令的含义取自所在模式 |
| `in_mode_expected` | 对任意模式和任意指令，所在模式给出的含义与 [ModeSpec](../../lean/AMDGPU/Frontend/ModeSpec.lean) 中逐个构造子写出的规则相同，没有规则的一律拒绝 |
| `modes_expected`、`accepted_modes_expected`、`descriptor_modes_expected` | 接受 `FLOAT_DENORM_MODE_32` 的 0 和 3，`IEEE`、`DX10_CLAMP` 的 0 和 1，其余值拒绝 |
| `abi_mode_expected`、`abi_expected` | 启动接口的模式等于 descriptor 的模式 |
| `mode_changes_expected`、`mode_refusals_expected` | 同样的字在两种模式下是两个程序。分支进入另一模式、未覆盖的模式和依赖 `IEEE`、`DX10_CLAMP` 的指令被拒绝 |

冲零模式对每类指令的影响、手册依据和待测项见 [flush-mode.md](evidence/flush-mode.md)。

AITER 的汇编 kernel 和新版 LLVM 另有三种形式：

- `KERNARG_SIZE` 为 0。LLVM 用 0 表示未指定，此时启动接口取 metadata 的大小。非 0 时两处须相等。`unspecified_kernarg_expected`
- `amdhsa.target` 写作 `amdgpu9.50-amd-amdhsa-unknown-gfx950`。须与 `e_flags` 的 target 和特性一致。`subarch_target_expected`
- 指令使用 `M0`。每个 wave 都有该寄存器，不计入分配。`special_registers_expected`

正例取自官方文件 `Captures.dqConvert950` 和 `Captures.opusGemm950`。

#### 官方对象的读取结果

127 份官方文件共 748 个 kernel，由 [ReadObjects.lean](../../tests/amdgpu/ReadObjects.lean) 用编译后的同一读取函数执行（2026-12-31，a16-31）。727 个能装载，没有 kernel 因容器、元数据、模式或结构化失败被拒绝。这是执行结果，不是定理。

| 文件 | kernel | 装载 | `0x3c0` | `0x3f0` | `0x0c0` |
| --- | ---: | ---: | --- | --- | --- |
| `f4ed8bd7359b`（gfx942，CK） | 268 | 268 | 268/268 | | |
| `6a60c8f7d5f8`（gfx950，CK） | 268 | 268 | 268/268 | | |
| 其余 125 份 | 212 | 191 | 112/118 | 72/72 | 7/22 |

其余 21 个 kernel 的第一处拒绝：

| 拒绝的形式 | kernel | 原因 |
| --- | ---: | --- |
| `buffer_load_dword … idxen lds` | 7 | AITER 汇编 `fmha_bwd`。手册分别给出带索引的缓冲区地址和 LDS 地址，两者的组合尚未建模，没有设备用例 |
| `IEEE` 和 `DX10_CLAMP` 为 0 时的 min、max、clamp | 6 | AITER 汇编 `fmha_fwd`。手册给出 `IEEE` 为 0 时的伪代码，尚未建模，没有设备用例 |
| `s_getpc_b64` | 6 | CK `FmhaBwdPrepareWorkspace…` 和 `FmhaBwdOGradDotO…` 调用函数。模型没有跨函数的程序计数器 |
| 冲零模式下的 `v_cvt_f32_bf16` | 2 | AITER 汇编 `fmha_bwd_hd128_odo_bf16*`。手册未写明是否清零，没有设备用例 |

### 证明模块的内存

CI 的托管 runner 只有 16 GB。`Frontend.Stages` 把读取一个文件拆成容器、解码、寄存器、分支和结构化程序几步，每步只对上一步的字面结果做一次内核检查，其他证明复用这些结果。描述符名的后缀按 UTF-8 字节比较。命题没有变化。

单独编译一个模块的内存峰值（GB，a16-31，`/usr/bin/time -f '%M KB' lake -d lean env lean <文件>`）。拆出的模块与原模块列在同一行：

| 模块 | 改前 | 改后 |
| --- | ---: | --- |
| `ContainerCases` | 33.9 | 5.8，`WrongContainerCases` 4.3 |
| `KernelCases` | 30.3 | 4.5 |
| `TranslateCases` | 24.3 | 3.1，`WrongStructuresCases` 5.1，`WrongStructures950Cases` 5.1 |
| `LineInfoCases` | 17.5 | 2.9 |
| `EnvCases` | 13.7 | 5.1 |
| `Programs.BwdNoncausal942` | 12.3 | 5.2 |
| `InstrCases` | 10.9 | 3.3 |
| `Programs.BwdNoncausal950` | 10.3 | 4.5 |
| `SourceAssertsCases` | 8.8 | 4.6 |
| `DescriptorCases` | 8.6 | 3.5 |
| `Programs.AttnFwd942` | 7.6 | 3.8 |
| `LaunchAbiCases` | 6.9 | 3.4 |
| `AnchorsCases` | 6.7 | 4.8，`WrongAnchorsCases` 4.3，`WrongVariablesCases` 3.6 |
| `Programs.AttnFwd950` | 6.4 | 3.4 |
| `ProgramCases` | 5.6 | 5.5 |
| `LexFormsCases`、`LineProgramCases`、`EnvMessagesCases`、`AssertedSourceCases` | 新增或扩充 | 2.4、2.3、2.4、2.9 |

其余模块改前改后都低于 5 GB。

### 变异测试

[mutate_frontend.py](../../tests/amdgpu/mutate_frontend.py) 每次改动 `Elf`、`Metadata`、`Kernel`、`Memory`、`Load` 中的一处，例如去掉一项检查或改错一个结果，再构建证明。变异体须能编译，并须使对具体文件或数值求值的定理失败。仅 `KernelBytesCases` 失败不算通过，因为一般性证明的脚本可能失配而命题仍成立。

```bash
python3 tests/amdgpu/mutate_frontend.py --scratch /tmp/mutants --jobs 24
```

2026-12-31 在 a16-31 运行，75 个变异体全部由求值定理否决，未改动的副本构建成功。首轮有 5 个存活，即未装载节的地址、`sh_link`、`.symtab` 多出的全局符号、空参数名和 kernel 种类，已各补反例。变异体是手选的，不是对源码的穷举。

上述脚本看证明是否失败，而证明脚本失败不等于命题为假。[refute_frontend.py](../../tests/amdgpu/refute_frontend.py) 因此反过来要求 Lean 证明命题的否定：每次改动读取器的一处，只重编受影响的模块，规格文件必须仍能编译，再从给定的文件或数值证明对应命题为假。同一反驳对未改动的读取器必须失败。

```bash
python3 tests/amdgpu/refute_frontend.py --scratch /tmp/refute --jobs 24
```

2026-12-31 在 a16-31 运行，120 个变异的命题全部被证明为假，其中有模式规则 13 个，指令的寄存器列表 7 个，注释行 3 个，kernel 符号中的字面量 2 个。它们包括评审报告中 Lex、Env、AssertedPtx 三行的全部存活变异，另有一批自拟的“多接受一种形式”，例如 ABI 版本 2、`.data` 节、可写的代码段、`DW_FORM_line_string`、弱符号和局部符号、指向代码之后的分支。报告中的 `RF_source_line_last` 只在行号超过副本时改变计数，而此时结果已经是 `none`，与原函数等价，这里改测行号等于副本长度的情形。`load-unchecked`、`mode-standard`、`mode-kept`、`mode-preloading` 在 `mutate_frontend.py` 中只会使证明脚本失败，因此改在这里反驳。

## Translate

| PTX 声明 | 保证 | AMD 对应 |
| --- | --- | --- |
| `Target`、`Terminator`、`neg`、`andThen`、`registerOnly`、`SpinBlock`、`CFG`、`spinAt?`、`cfg`、`postorder`、`meet`、`idoms`、`dominates`、`postDominators`、`Loop`、`FlaggedLoop`、`LoopForm`、`loopBody`、`loopAt`、`joinAfter`、`instrsOf`、`firstFreeRegister`、`blockBody`、`Region`、`go` | 找到控制流结构的过程 | `Ending`、`Block`、`Graph`、`Nesting`。过程不受信，结果由 `Stmt.start` 对照程序检查 |
| `relabel`、`syntheticMark`、`numberCopies`、`numberSynthetic`、`rotatedSites`、`syntheticInstrs` | 标记复制和补入的指令 | 不复制也不补入指令 |
| `translateMarked`、`translateWith`、`translateE`、`translate` | 得到结构化程序，失败给出原因 | `translate`。`translate_expected`：结构化程序与机器码的执行相同，含未结束的执行。`wave_expected`、`visited_expected` 把它接到网格机器的任意调度。`captured_structures_expected`、`wrong_statements_expected`、`wrong_structures_expected` |

## SourceAsserts

断言是采集源码副本中的注释，写法为 `# TENSORLEAN_ASSERT(claim, tensorlean.by_nonlinear())`。

| PTX 声明 | 保证 | AMD 对应 |
| --- | --- | --- |
| `SrcExpr`、`Hint`、`SrcExpr.show`、`Hint.show` | 断言和提示的内容 | 同名声明，表达式用 Python 运算符 |
| `CTok`、`isIdentChar`、`cIntLiteral?`、`longOps`、`shortOps`、`lexIdent`、`lexC`、`ParseM`、`peekTok`、`advanceTok`、`expectOp`、`binaryPrec`、`hintOf`、`parseAssertArgs`、`withoutComments` | C 表达式按优先级解析 | `lexSource`、`expression`、`hintOf`、`parseAssert`。链式比较被拒绝。`example_expected`、`wrong_asserts_expected` |
| `SourceAssert`、`readSourceAsserts` | 断言位于其后第一条语句 | 同名声明。`read_asserts_expected` 对任意输入成立 |
| `unmodifiedLine` | 副本行号换回源码行号 | `sourceLine`、`source_line_expected` |
| 由行号找到指令 | 断言对应的程序点 | `SourceAssert.words`。`place_expected`、`captured_places_expected`、`no_place_expected` |

整份官方源码的读取由 [test_source_asserts.py](../../tests/amdgpu/test_source_asserts.py) 用编译后的同一函数执行，PTX 端的读取也只在编译后执行。code object 不含源码摘要，两者的对应见[源码与采集件的对应](#源码与采集件的对应)。

## AssertedPtx

| PTX 声明 | 保证 | AMD 对应 |
| --- | --- | --- |
| `moduleIdFree`、`isLocationLine`、`assertedDifferences` | 加入断言后编译出的 PTX 与原 PTX 相同，行号可对应 | 副本不参与编译，被验证的始终是采集件。`recoverSource`、`recover_expected`、`recover_complete_expected`、`marks_expected`、`plain_expected`、`source_line_expected`、`wrong_copies_expected`、`wrong_recovers_expected`：除去断言注释后与采集源码逐行相同，无错误的副本都能还原，否则报出第一处错误的行号。注释行和断言首行由规格独立定义：首个非空白字符为 `#`。采集源码与采集件的关系见[源码与采集件的对应](#源码与采集件的对应) |

## Anchors

| PTX 声明 | 保证 | AMD 对应 |
| --- | --- | --- |
| `anchoredSource`、`compileAnchored`、`recordedCommand` | 编译带锚点的副本，由编译器写出变量所在寄存器 | 不编译改动过的源码。用采集镜像中的编译器重新编译采集到的 TTIR，只增加环境变量 `LLVM_EXTRACT_DI_LOCAL_VARIABLES=1`，得到带 DWARF 变量位置的文件，见 [Variables](../../lean/AMDGPU/Frontend/Captures/Variables) |
| `canonicalModuleNames`、`kernelsOf`、`comparedLine`、`nameTokens`、`NameMap`、`extend`、`commutes`、`matchLines` | 副本与原件只差寄存器名 | `Kernel.anchors`：代码字、descriptor、target 和地址与采集件全部相同才接受。`anchors_expected`、`other_code_rejected`。代码有少量不同时用 `Kernel.alignedAnchors`，证书列出两份代码的相同片段，逐字核对。`aligned_anchors_expected`、`wrong_parts_rejected` |
| `Anchor`、`anchorsIn`、`kernelAnchors`、`moduleAnchors` | 变量所在的寄存器 | `Anchor`、`heldAt`、`argument?`、`SourceAssert.places`。`held_at_expected`、`captured_anchors_expected`、`placed_variables_expected`、`wrong_variables_expected`、`unplaced_variable_rejected` |

位置信息是不受信的提示。代码相同只说明寄存器属于这段代码，变量与寄存器的数值关系须由证书自行证明。没有位置的变量报错。预期值由 `llvm-dwarfdump` 的输出算出。

采集件自身的 `.debug_abbrev` 只有 compile unit、subprogram 和 inlined subroutine，没有变量条目。metadata 的参数没有 `.name`。`kernel.ttir` 有变量名和源码位置，没有寄存器。

在采集镜像 `lmsysorg/sglang:v1.0.0-rocm10-mi35x`（gfx950）和 `lmsysorg/sglang:v0.5.22-rocm10-mi30x`（gfx942）中，以未改动的 TTIR 为输入比较各选项：

| 选项 | 结果 |
| --- | --- |
| 无 | 六份 HSACO 逐字节相同 |
| `LLVM_EXTRACT_DI_LOCAL_VARIABLES=1` | 五份 `.text` 相同并带有变量位置。gfx942 `bwd_kernel_fused_noncausal` 从第 3569 个字起不同 |
| `TRITON_DUMP_MIR` | 六份 `.text` 均不同，参数不再预装入 SGPR |
| `LLVM_IR_ENABLE_DUMP=1` | 在 gfx942 `_bwd_preprocess` 和 `bwd_kernel_fused_noncausal` 上试过，文件相同，可得到寄存器分配后的 machine IR，有源码行号，没有变量名 |

gfx942 `bwd_kernel_fused_noncausal` 的两份代码都是 5392 个字，不同处只有三处跳转（采集件的字 3569、3572、3605，另一份多出几条指令）和末尾循环前的 5 个 `s_nop`。`bwdNoncausal942Parts` 列出其余五个相同片段，共 5384 个字。只有这些字上才给出变量位置，寄存器编号取自另一份文件中对应的字。

- `aligned_anchors_expected`：对任意文件和片段成立。片段逐字相同、次序一致，变量在某字有位置当且仅当该字在片段内且另一份代码的对应字上有该位置，所有寄存器已分配。
- `captured_aligned_anchors_expected`：44 个参数和 15 个变量的全部位置，预期摘要由独立脚本从 `llvm-dwarfdump` 的输出算出。
- `placed_aligned_expected`：`bwd.py` 第 4316 行的 13 个字位于不同处的前后两侧，`offs_q` 都在 `v62`。
- `wrong_parts_rejected`：片段包含不同的字、次序错误、重叠、越界或为空，以及另一个 kernel 的文件，都被拒绝。

## 源码与采集件的对应

HSACO 不含源码摘要。[source-binding.json](evidence/source-binding.json) 固定每份 FA2 采集件的源码、源码树、编译选项、TTIR、汇编和 HSACO 的 SHA-256，以及重编译所用 Triton 的摘要。由三组离线检查核对：

1. `BindingTests`（[test_source_link.py](../../tests/amdgpu/test_source_link.py)）：证据包、`Captures` 中的文件与固定摘要一致。不需要下载。
2. `verify.py --check-capture <目录> --source <AITER 检出或归档>`：源文件和两棵源码树与固定值一致，TTIR 中的位置落在源码的对应函数内。目录含 `.git` 时另由 git 核对 revision。
3. [recompile_source.py](../../tests/amdgpu/recompile_source.py)：用 PyPI 的 Triton 3.8.0 重新编译未改动的官方源码，不需要 GPU。经 AITER 自己的 `interface_v2` 以采集时的形状调用，对每个自动调优配置只编译、不启动。

```bash
export AITER_SOURCES=<目录>   # 含 581579ab 和 e7d2453f 两份检出
export TRITON_WHEEL=<解包的 wheel>
python3 -m unittest tests/amdgpu/test_source_link.py
```

重编译结果：

| kernel | TTIR | 汇编 | `.text` | `.rodata`、`.note` |
| --- | --- | --- | --- | --- |
| gfx950、gfx942 `_bwd_preprocess` | 逐字节相同 | 逐字节相同 | 相同 | 相同 |
| gfx950、gfx942 `bwd_kernel_fused_noncausal` | 逐字节相同 | 逐字节相同 | 相同 | 相同 |
| gfx950、gfx942 `attn_fwd` | 逐字节相同 | 不同 | 不同 | 相同 |

HSACO 整体均不相同。两边 LLD 写入的 LLVM 提交不同，采集镜像为 `4611156032e1`，PyPI 为 `5f07f818b51b`。推断 `attn_fwd` 的指令差异也来自这一版本差别。工具只把调试信息中的安装路径换成采集时的路径。

剩余信任：

- 六份 TTIR 由固定的官方源码得到，这一步可离线复查，依赖该 Triton 前端的行为。
- 四份 kernel 的代码、descriptor 和 metadata 可从源码完整复现。
- 两份 `attn_fwd` 从 TTIR 到 HSACO 依赖采集镜像中的编译器。上文“无选项”一行记录了该镜像由 TTIR 重编译得到逐字节相同的文件，本次没有重跑。
- 证书的定理只涉及 HSACO 的字节，不依赖以上任何一步。

## 汇总模块

| PTX 模块 | AMD 模块 | 状态 |
| --- | --- | --- |
| `Frontend` | `AMDGPU.Frontend` | `frontend_umbrella_expected`、`umbrellas_neutral`。Anchors 缺一份采集件 |
| `PtxSemSemantics` | `AMDGPU.Semantics` | `semantics_umbrella_expected`。包含当前全部语义模块 |
| `ProofCore` | `AMDGPU.ProofCore` | `proof_core_umbrella_expected`。包含 `Lowering.Instr` 的全部证明模块，其命名空间为 `AMDGPU.Lowering.Rows`。未完成：符号层 `AMDGPU.Symbolic` 尚未并入集成分支 |

## 内核检查耗时

`file.load.isOk` 用 `decide +kernel` 检查，包括解析、解码、寄存器和分支检查，以及两个入口的结构化。

| 采集件 | 指令 | 字 | 秒 |
| --- | ---: | ---: | ---: |
| gfx942 `bwd_kernel_fused_noncausal` | 3429 | 5392 | 24.5 |
| gfx950 `bwd_kernel_fused_noncausal` | 2579 | 3888 | 22.3 |
| gfx942 `attn_fwd` | 1905 | 2960 | 14.1 |
| gfx950 `attn_fwd` | 1429 | 2160 | 10.6 |
| gfx942 `_bwd_preprocess` | 462 | 528 | 3.2 |
| gfx950 `_bwd_preprocess` | 473 | 544 | 3.2 |

`Programs` 中每个模块承担一次装载和比较，构建需 6 至 39 秒。导入最大的一个模块后，测试文件总共用时 3.05 秒。
