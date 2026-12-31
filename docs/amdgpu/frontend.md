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
| `Tok`、`LTok`、`isWordChar`、`digitVal`、`natIn`、`literal?`、`takeWord`、`tokLine`、`tokens` | 文本变为带行号的记号，非法字符报错 | `File`、`field`、`read`、`slice`、`words`、`bytes`、`sections`、`symbols`。`field_expected`、`read_expected`、`lists_expected`、`slice_expected` 说明每个数是哪些字节，越界读取报出字节位置 |
| `tokens` 返回的 `.version`、`.target` 头 | 目标可知 | `File.target`，未知处理器和未知标志位报错。`captured_files_expected`、`wrong_files_expected` |
| `lineLocs`、`lineChains` | 每行指令的源码位置和内联调用链 | `File.lineInfo`、`LineInfo.location`、`sites`、`chain`。`ranges_expected`、`location_expected`、`sites_expected`、`captured_lines_expected`、`wrong_lines_expected` |

## Env

| PTX 声明 | 保证 | AMD 对应 |
| --- | --- | --- |
| `POp` | 操作数的语法 | 无文本操作数，由 `Decode.instruction` 从编码字段直接得到 |
| `RegDecl`、`index?`、`reg?`、`reg`、`regOrSink`、`opnd` | 只引用已声明的寄存器 | `checkRegisters`、`registers_expected`：寄存器都在 descriptor 分配的范围内 |
| `sym`、`addr` | 符号与参数名解析为地址 | `File.symbol`（`symbol_expected`）、`Kernel.argument`、`argumentNamed`（`argument_expected`） |
| `label` | 分支目标存在 | `checkTargets`（`targets_expected`）：执行始终停留在指令起点，负目标被拒绝 |

## Instr

| PTX 声明 | 保证 | AMD 对应 |
| --- | --- | --- |
| `ityOf`、`ftyOf`、`ctyOf`、`spaceOf`、`cmpOf`、`fcmpOf`、`sregOf`、`irndOf`、`frnd`、`cacheOps`、`ldCacheHints`、`nope`、`only`、`memOrder`、`memStrength`、`fmodsOf`、`nearest`、`opWidth`、`vecWidth`、`coordsOf` | 类型和修饰符逐项识别，未知项报错 | `Decode.instruction` 按编码识别字段 |
| `atomOf`、`bulkReduceOf`、`barrier`、`wgElemOf`、`wgmmaOf`、`tcgen05Of`、`bulkStoreOf`、`clcOf`、`tmaMulticastOf`、`build` | 助记符与操作数变为一条 `Instr` | `Decode.code`。`table_expected`、`code_expected`：每个字属于一条指令，指令由该位置的字按文件的 target 解码。`captured_instructions_expected`、`wrong_instructions_expected`、`wrong_target_expected` |

单条编码的含义见 [InstrFormsSpec](../../lean/AMDGPU/Frontend/InstrFormsSpec.lean)。预期指令由反汇编文本得出，不经过解码器，生成脚本为 [test_instr_forms.py](../../tests/amdgpu/test_instr_forms.py)。

- `forms_expected`：六份采集件中的 397 种指令形式各取一例，另加 719 条由 LLVM 汇编的编码（gfx942 358 条，gfx950 361 条），解码结果与反汇编一致。
- `changed_bit_expected`：上述每条编码翻转任意一位，结果为拒绝或另一条指令。
- `only_gfx950_expected`、`unsupported_forms_expected`：不支持的编码在所在的字被拒绝。

同一形式的其他寄存器号和立即数由 [decode_isa.py](../../tests/amdgpu/decode_isa.py) 编译执行核对，六份采集件的 10277 条指令无差异，这部分不是定理。gfx950 的编码由其采集镜像中的 LLVM 汇编，本机 LLVM 不支持 gfx950。

## Kernel

| PTX 声明 | 保证 | AMD 对应 |
| --- | --- | --- |
| `Param`、`Kernel`、`paramBytes`、`Module`、`Module.kernel?` | 参数偏移、入口和模块来自文本 | `Param`、`Metadata`、`Descriptor`、`Kernel`、`File.kernel`。`kernel_expected`、`captured_kernels_expected`、`kernel_names_expected` |
| `globalBase`、`GlobalVar`、`SharedVar`、`layout`、`initGlobal`、`intSize`、`initData`、`groupBytes`、`varDecl`、`sharedVar`、`elemSize`、`alignUp` | 全局和共享变量的布局 | 采集件没有变量段和重定位。含重定位的文件被拒绝。组内存由 descriptor 和派发包给出 |
| `Item`、`KSt`、`St`、`P`、`lineNo`、`fail`、`peek`、`next`、`expect`、`word`、`number`、`isSym`、`isWord`、`skipStmt`、`skipBlock`、`signed`、`operand`、`instruction`、`classOf`、`declare`、`regDecl`、`skipFunc`、`param`、`pushScope`、`popScope`、`block`、`perfDirectives`、`entry`、`func`、`module`、`front` | 文本解析，错误带行号 | ELF、descriptor 和 MessagePack 读取，错误带字节位置。`wrong_kernels_expected`、`wrong_names_expected`、`edited_files_expected` |
| `POp.mapNames`、`POp.names`、`maxScope`、`nextRegIndex`、`inlineBody`、`inlineCalls`、`expandCvtRelu`、`stripAbortPrintf`、`withRotatedCopies` | 展开函数调用和伪指令 | 编译器已完成，机器码无须变换。`s_swappc` 等调用指令由解码器拒绝 |
| `parseModule`、`parseEntry`、`parse`、`problems`、`kernelProblems`、`KSt.kernel`、`KSt.problems`、`KSt.labels`、`KSt.instrs`、`Globals`、`globalsOf`、`ginstr`、`Kernel.reg?` | 一次调用得到 kernel 或问题 | `File.onlyKernel`、`File.load`、`kernelNames`、`checkedCode`。只报告首个问题 |
| `translatedE`、`translated`、`endsInBranch` | 结构化程序 | `translate`、`File.load` |
| `clusterDims`、`launchCluster`、`threads` | 启动形状 | AMD 派发没有 cluster。`Kernel.abi`、`launchArgs` 给出 `Lowering` 使用的启动接口。`abi_expected`、`captured_abi_expected` |

descriptor 的舍入、非规格化、IEEE、DX10_CLAMP、TG_SPLIT 等模式及寄存器数见 `modes_expected`、`registers_expected`、`wrong_modes_expected`、`reserved_bits_expected`、`wrong_counts_expected`、`wrong_registers_expected`。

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

整份官方源码的读取由 [test_source_asserts.py](../../tests/amdgpu/test_source_asserts.py) 用编译后的同一函数执行，PTX 端的读取也只在编译后执行。code object 不含源码摘要，源码与它的对应依赖采集记录。

## AssertedPtx

| PTX 声明 | 保证 | AMD 对应 |
| --- | --- | --- |
| `moduleIdFree`、`isLocationLine`、`assertedDifferences` | 加入断言后编译出的 PTX 与原 PTX 相同，行号可对应 | 副本不参与编译，被验证的始终是采集件。`recoverSource`、`recover_expected`、`plain_expected`、`source_line_expected`、`wrong_copies_expected`：除去断言注释后与采集源码逐行相同 |

## Anchors（一份采集件未完成）

| PTX 声明 | 保证 | AMD 对应 |
| --- | --- | --- |
| `anchoredSource`、`compileAnchored`、`recordedCommand` | 编译带锚点的副本，由编译器写出变量所在寄存器 | 不编译改动过的源码。用采集镜像中的编译器重新编译采集到的 TTIR，只增加环境变量 `LLVM_EXTRACT_DI_LOCAL_VARIABLES=1`，得到带 DWARF 变量位置的文件，见 [Variables](../../lean/AMDGPU/Frontend/Captures/Variables) |
| `canonicalModuleNames`、`kernelsOf`、`comparedLine`、`nameTokens`、`NameMap`、`extend`、`commutes`、`matchLines` | 副本与原件只差寄存器名 | `Kernel.anchors`：代码字、descriptor、target 和地址与采集件全部相同才接受。`anchors_expected`、`other_code_rejected` |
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

因此 gfx942 `bwd_kernel_fused_noncausal` 没有可用的变量位置，断言在该 kernel 上只能对应到指令。

## 源码与采集件的对应

HSACO 不含源码摘要，两者的对应依赖采集记录。`verify.py --check-capture <目录> --source <AITER 检出或归档>` 离线核对：

- 两个源文件的 SHA-256 与采集记录一致，两棵源码树的 blob 标识与固定值一致。目录含 `.git` 时另由 git 核对 revision。
- TTIR 记录的 kernel 位置正是源码中该函数的定义，TTIR 中每个带名称的 AITER 位置都落在使用该名称的函数内。

这些检查支持该对应关系，仍不能证明采集时编译的就是这份源码。上文的重新编译说明 HSACO 可由采集的 TTIR 得到。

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
