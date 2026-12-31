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

单条编码的含义由 `Decode.lean` 负责，不在这些定理内。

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

## Anchors（未完成）

| PTX 声明 | 保证 | AMD 对应 |
| --- | --- | --- |
| `anchoredSource`、`compileAnchored`、`recordedCommand` | 编译带锚点的副本，由编译器写出变量所在寄存器 | 无 |
| `canonicalModuleNames`、`kernelsOf`、`comparedLine`、`nameTokens`、`NameMap`、`extend`、`commutes`、`matchLines`、`Anchor`、`anchorsIn`、`kernelAnchors`、`moduleAnchors` | 副本与原件只差寄存器名时，得到变量的寄存器 | 无 |

采集件缺少变量到寄存器的记录：

- 六份文件的 `.debug_abbrev` 只有 compile unit、subprogram 和 inlined subroutine，没有变量条目，也没有 `DW_AT_location` 和 `DW_AT_const_value`。
- metadata 的参数没有 `.name`。
- `kernel.ttir` 有变量名和源码位置，没有寄存器。
- 部分指令的行号为 0，例如 gfx942 `bwd_kernel_fused_noncausal` 的 5392 个字中有 141 个。

因此断言目前能对应到指令，断言中的变量不能对应到寄存器。补齐需要在采集环境用同一版本 Triton 编译带锚点的副本，并证明结果与采集件只差寄存器名。这会编译一份改动过的 kernel 源码，是否允许须由负责人决定。

## 汇总模块

| PTX 模块 | AMD 模块 | 状态 |
| --- | --- | --- |
| `Frontend` | `AMDGPU.Frontend` | `frontend_umbrella_expected`、`umbrellas_neutral`。Anchors 未完成 |
| `PtxSemSemantics` | `AMDGPU.Semantics` | `semantics_umbrella_expected`。包含当前全部语义模块 |
| `ProofCore` | `AMDGPU.ProofCore` | `proof_core_umbrella_expected`。未完成：符号层尚不存在，`Lowering.Instr` 中依赖 `Sequence` 或 `IntegerSpec` 的 22 个模块与 `LoweredSpec`、`MemSpec` 有重名声明，无法同时导入 |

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
