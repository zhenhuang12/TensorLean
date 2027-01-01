import AMDGPU.Lowering.Instr.ArriveRowSpec
import AMDGPU.Lowering.Instr.AsyncCopySpec
import AMDGPU.Lowering.Instr.BarRowSpec
import AMDGPU.Lowering.Instr.ClusterRowsSpec
import AMDGPU.Lowering.Instr.CopyGroupsSpec
import AMDGPU.Lowering.Instr.TensorRowSpec
import AMDGPU.Lowering.Instr.WarpBarrierSpec
import AMDGPU.Lowering.Instr.WarpProductSpec
import AMDGPU.Reconstruct.BarHistorySpec
import AMDGPU.Reconstruct.FailureSpec
import AMDGPU.Reconstruct.HandOffSpec
import AMDGPU.Reconstruct.NumberedCodeSpec
import AMDGPU.Reconstruct.PipelineMixedWorkSpec
import AMDGPU.Reconstruct.RemoteCodeSpec
import AMDGPU.Reconstruct.StepRulesSpec
import AMDGPU.Reconstruct.TensorPairSpec
import AMDGPU.Semantics.MachineSpec

/-! Expected statements for `CTAState` and `CTAStep`: what stands for each part of the state of a CTA, and for each rule.

The ISA has no mbarrier, no numbered barrier and no copy engine. Their state is in words of LDS or global memory, and their rules are
sequences of instructions. Each field names the declaration of PTX that it is about. The fields are about the interleaved machine, with any
steps of other waves in between, unless they are about numbers alone.

These statements are not those of PTX. A sequence stands for an instruction only for programs that use it as its statement asks: one lane acts for a
warp that is alone in its wave, and a copy between two workgroups needs code in both. `tmemClosed` and `clcFailed` are no words in
memory. They come from the history of the operations. The differences are listed by row in `docs/amdgpu/evidence/machine-rows.md`. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

/-- `CTAState`. -/
structure CtaStateRow (Group : Type) [DecidableEq Group] (waves : Nat) : Prop where
  /-- `shared`: a load of LDS returns what is in it or what a store on its way will write. -/
  shared : Machine.LdsVisibleExpected
  /-- `global`: an old value stays visible to a cache until the workgroup has stored to the byte. -/
  global : Machine.StaleExpected
  /-- `inflight`: the vector memory operations of a wave, oldest first. -/
  inflight : Machine.VectorOrderExpected
  /-- The groups of `cp.async`: which operations were issued in which group. -/
  groups : GroupedCompleteExpected Group waves
  /-- `mbar`: the word of `mbarrier.init`, and what an arrival makes of a word. -/
  mbarInit : InitRowExpected Group waves
  mbar : PhaseWordExpected
  /-- `MBar.tx`: bytes that are missing are arrivals that are missing. -/
  tx : DeferredArrivalExpected
  /-- Any history of the operations on one mbarrier, `mbarrier.expect_tx` and `mbarrier.inval` among them, and where PTX goes wrong. -/
  mbarHistory : BarHistoryExpected Group waves
  excess : ExcessExpected
  /-- `bars` with a thread count, and without. -/
  bars : NamedBarrierExpected
  /-- Rounds of one barrier with different thread counts, and with and without one. -/
  barsVaried : CountedRoundsExpected
  barsMixed : MixedRoundsExpected
  barsAll : BarrierLevelsExpected
  /-- `tmemLive`: the live allocations of two CTAs in one word of global memory. -/
  columns : ColumnsExpected
  /-- `tmemClosed`: which allocations of a history come after a `relinquish`. As long as none does, the word has the allocations of PTX. -/
  closed : AllocFailsExpected
  history : AllocHistoryExpected Group waves
  /-- `clusterGen`, `clusterWarps`, `clusterArrival`: the rounds of the cluster barrier in one global counter. If warps end early, the numbers of
  `barsAll` for all warps of the cluster count the rounds. -/
  cluster : RoundsExpected
  /-- `Launch.rankOf` and the other cluster registers, and the addresses of `mapa`. -/
  clusterRank : ClusterRankExpected
  clusterRegister : ClusterRegisterExpected
  clusterCount : ClusterCountExpected Group waves
  mapa : MapaExpected
  /-- `tmem`: each element of an accumulator has its own place in the registers. -/
  tmem : TileHolderExpected
  /-- `Status.exited`: a wave that has ended has nothing outstanding and never changes. -/
  exited : Machine.EndExpected

/-- `CTAStep`, `CTAGoesWrong` and `CTAStuck`. -/
structure CtaStepRow (Group : Type) [DecidableEq Group] (waves : Nat) : Prop where
  /-- `thread` and `warp`: a step belongs to one wave or to the barrier of one workgroup, and changes nothing of the others. -/
  steps : Machine.AgentExpected
  own : Machine.LocalityExpected
  /-- `barFire` for `bar.sync` and the barrier 0: `s_barrier` for a whole workgroup. It opens exactly when a wave has arrived and all
  others have arrived or ended. -/
  barFire : Machine.BarrierExpected
  barRow : BarRowExpected Group waves
  /-- `barFire` with a thread count: arrivals in turn, each of which may end the round. -/
  barCount : NamedArrivalsExpected
  /-- `barFire` without a count: the code of the arrival, of the end of a warp, of the wait, and of all of `barrier.sync`. With the words in global
  memory this is `clusterFire` warp by warp, where a round does not wait for warps that have ended. -/
  barArrive : ArriveCodeExpected Group waves
  barLeave : LeaveCodeExpected Group waves
  barWait : WaitCodeExpected Group waves
  barSync : NumberedBarrierExpected Group waves
  /-- `clusterFire` with one counter: a workgroup arrives in one step, and passes the wait only after all have arrived. -/
  clusterArrive : ArriveExpected Group waves
  clusterFire : PollExpected Group waves
  /-- `thread` for `mbarrier.arrive` and `mbarrier.try_wait`. -/
  arrive : ArriveRowExpected Group waves
  test : TestRowExpected Group waves
  /-- `completeTx` after the bytes are in memory, where the arrival was announced before. -/
  announced : AnnouncedArrivalExpected Group waves
  /-- `s_barrier` and polling in one program. -/
  mixed : MixedPassedExpected
  mixedSeparate : MixedSeparateExpected
  mixedEnds : MixedEndsExpected
  mixedPolls : MixedPollsExpected
  sections : SectionsExpected
  sectionsEnd : SectionsEndExpected
  sectionsReady : SectionsReadyExpected
  /-- `allocOp` for one CTA, and for a pair with its two halves. -/
  alloc : AllocExpected Group waves
  dealloc : DeallocExpected Group waves
  paired : PairedExpected Group waves
  /-- `pairEarly`: the first warp goes on, and takes the column at any later time. -/
  early : EarlyExpected Group waves
  collect : CollectExpected Group waves
  /-- Any number of arrivals and waits of any waves: an execution of the machine is a sequence of the rules of PTX. -/
  rules : StepRulesExpected
  enabled : EnabledExpected
  /-- `asyncComplete` for `asyncCopy`, and the waits for its groups. -/
  asyncCopy : AsyncCopyExpected Group waves
  waitGroup : EveryWaitExpected Group waves
  /-- `asyncComplete` for `bulkCopy`, `bulkStore`, `tensorLoad` and `tensorStore`. -/
  transfer : TensorRowExpected Group waves
  /-- `asyncComplete` for `bulkReduce`, and for `tensorStore` with `add`. -/
  reduce : TensorReduceExpected Group waves
  /-- `asyncComplete` for `wgmma` and `tcMma`. The matrix instructions work in the order of issue. -/
  product : WarpProductExpected
  /-- `asyncComplete` for `tcLd` and `tcSt`. -/
  tileLoad : TileLoadExpected
  tileStore : TileStoreExpected
  /-- After `asyncComplete` and the arrival, a wave that has seen the end of the phase reads what was copied. This covers
  `cpAsyncArrive` and `tcCommit` too. -/
  handOff : HandOffExpected
  owned : OwnedExpected
  /-- `asyncComplete` for `smemCopy`, through global memory: the code of both workgroups, and the rules for waves that do so repeatedly. -/
  smemCopy : RemoteCopyExpected Group waves
  /-- `clcFailed`: a request after a failed one fails as well. -/
  lateRequest : LateRequestExpected Group waves
  remote : RemoteExpected
  addZero : AddZeroExpected
  /-- `CTAGoesWrong`: with a plan no phase gets too many arrivals, and no two waves have conflicting operations outstanding. -/
  noExcess : NoExcessExpected
  separate : SeparateExpected
  /-- `CTAStuck`: the machine always has a step before the end. A deadlock at counters is a loop, and a program with a plan has none. -/
  notStuck : Machine.NoStuckExpected
  ends : EndsExpected

def CtaStateExpected : Prop := ∀ (Group : Type) [DecidableEq Group] (waves : Nat), CtaStateRow Group waves
def CtaStepExpected : Prop := ∀ (Group : Type) [DecidableEq Group] (waves : Nat), CtaStepRow Group waves

end AMDGPU.Pipeline
