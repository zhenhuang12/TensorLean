import AMDGPU.Symbolic.MetaTheory.Places

/-! The global words that an access with a place reads and stores. -/

namespace AMDGPU.Symbolic

open Separation Wide

variable {scalars : SReg → Word} {global : Memory} {named atoms : Nat → Word} {G : Graph} {env : Env}
  {forms : Log (Option Wide)} {setting : Setting}

/-- The access of the event is to rows below `2 ^ 31`. -/
def Event.Few (event : Event) (G : Graph) (forms : Log (Option Wide)) (setting : Setting) (atoms : Nat → Word) : Prop :=
  ∀ site, event.site? G forms setting.coordinates setting.tensors = some site →
    64 * (atoms site.place.block).toNat + 64 ≤ 2 ^ 31

def Event.Placed (event : Event) (G : Graph) (forms : Log (Option Wide)) (setting : Setting) : Prop :=
  event.placed G forms setting.coordinates setting.tensors setting.short setting.arguments = true

/-- A word of the kernel arguments. -/
def ArgumentWord (setting : Setting) (env : Env) (address : Nat) : Prop := ∃ offset, offset % 4 = 0 ∧
  offset + 4 ≤ setting.arguments ∧ address = (pair (env.regs.sgpr 0) (env.regs.sgpr 1)).toNat + offset

/-- A word of a tensor in the block of this place. -/
def BlockWord (setting : Setting) (atoms : Nat → Word) (place : Elements) (address : Nat) : Prop :=
  ∃ digit column, digit < 64 ∧ place.buffer.Word setting.coordinates atoms address
    (64 * (atoms place.block).toNat + digit) column

theorem placed_read (wf : G.Wf) (known : Known? atoms env G forms) (eq : launchAtoms scalars global named = atoms)
    (tensors : TensorsHold setting atoms) {interval : Nat} {op : SymOp}
    (placed : (Event.access interval op).Placed G forms setting) (few : (Event.access interval op).Few G forms setting atoms)
    {read : Space × Nat} (member : read ∈ (op.denote env G).reads) (space : read.1 = .global) :
    (op.denote env G).size = 4 ∧ (ArgumentWord setting env read.2 ∨
      ∃ site, (Event.access interval op).site? G forms setting.coordinates setting.tensors = some site ∧
        site.stores = false ∧ site.place.buffer ∈ setting.tensors ∧ BlockWord setting atoms site.place read.2) := by
  unfold Event.Placed Event.placed at placed
  cases op with
  | sload dst low high delta count =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at placed
    obtain ⟨⟨⟨first, second⟩, aligned⟩, inside⟩ := placed
    simp only [SymOp.denote, Pending.reads, List.mem_map, List.mem_range, exists_exists_and_eq_and] at member
    obtain ⟨k, small, rfl⟩ := member
    refine ⟨rfl, .inl ⟨delta + 4 * k, ?_, by omega, ?_⟩⟩
    · have := Nat.eq_of_beq_eq_true aligned
      omega
    · dsimp only
      rw [G.isSgpr_value env wf first, G.isSgpr_value env wf second]
  | vload dst low high address deltas =>
    cases address with
    | lds offset =>
      simp only [SymOp.denote, Pending.reads, List.mem_flatMap, List.mem_filterMap, List.mem_map] at member
      obtain ⟨_, _, lane, _, at_⟩ := member
      split at at_
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp at_
        cases space
      · cases at_
    | _ =>
      simp only [Bool.and_eq_true] at placed
      obtain ⟨place, located⟩ := Option.isSome_iff_exists.mp placed.2
      have found := congrArg (Option.map fun place => (⟨place, false, deltas.map (·, 0)⟩ : ElementSite)) located
      obtain ⟨inBuffers, inside, -, -⟩ := G.locate_sound wf known eq located
      obtain ⟨-, lane, below, delta, listed, here⟩ := site_load wf known eq tensors located (few _ found) member
      obtain ⟨extent, holds⟩ := tensors.holds _ inBuffers
      obtain ⟨digit, column, small, word, -⟩ := place.word_of (at_ := setting.coordinates) inside (tensors.shaped _ inBuffers) holds.rows.2 lane below listed
      exact ⟨rfl, .inr ⟨_, found, rfl, inBuffers, digit, column, small, here ▸ word⟩⟩
  | nload form dst low high address delta old =>
    cases address with
    | lds offset =>
      simp only [SymOp.denote, Pending.reads, List.mem_filterMap] at member
      obtain ⟨lane, _, at_⟩ := member
      split at at_
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp at_
        cases space
      · cases at_
    | _ => cases placed
  | tload | bload =>
    simp only [SymOp.denote, Pending.reads, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨_, _, rfl | rfl⟩ := member <;> cases space
  | store | nstore | deliver => cases member
  | rmw => cases placed

theorem placed_store (wf : G.Wf) (known : Known? atoms env G forms) (eq : launchAtoms scalars global named = atoms)
    (tensors : TensorsHold setting atoms) {interval : Nat} {op : SymOp}
    (placed : (Event.access interval op).Placed G forms setting) (few : (Event.access interval op).Few G forms setting atoms)
    {entry : Stored} (member : entry ∈ entriesOf (op.denote env G) .global) :
    ∃ site, (Event.access interval op).site? G forms setting.coordinates setting.tensors = some site ∧
      site.stores = true ∧ site.place.buffer ∈ setting.tensors ∧ ∃ lane : Fin 64, ∃ word ∈ site.words,
        site.place.rowAt atoms lane < (atoms site.place.buffer.rows).toNat ∧
        site.place.inside (site.words.map (·.1)) = true ∧
        entry = ⟨site.place.buffer.pointer atoms + site.place.total setting.coordinates atoms lane + word.1, 4,
          G.value env word.2 lane⟩ := by
  unfold Event.Placed Event.placed at placed
  have nothing {op : SymOp} (none : (op.denote env G).stores .global = []) : ¬entry ∈ entriesOf (op.denote env G) .global := by
    unfold entriesOf
    rw [none]
    exact List.not_mem_nil
  cases op with
  | store low high address data words =>
    have outside (full : fullMask forms low high = true)
        (found : (G.locate forms setting.coordinates setting.tensors address (data.map (·.1))).isSome = true) :
        ∃ site, (Event.access interval (.store low high address data words)).site? G forms setting.coordinates setting.tensors =
          some site ∧ site.stores = true ∧ site.place.buffer ∈ setting.tensors ∧ ∃ lane : Fin 64, ∃ word ∈ site.words,
            site.place.rowAt atoms lane < (atoms site.place.buffer.rows).toNat ∧
            site.place.inside (site.words.map (·.1)) = true ∧
            entry = ⟨site.place.buffer.pointer atoms + site.place.total setting.coordinates atoms lane + word.1, 4,
              G.value env word.2 lane⟩ := by
      obtain ⟨place, located⟩ := Option.isSome_iff_exists.mp found
      have found : (Event.access interval (.store low high address data words)).site? G forms setting.coordinates
          setting.tensors = some ⟨place, true, data⟩ :=
        congrArg (Option.map fun place => (⟨place, true, data⟩ : ElementSite)) located
      obtain ⟨inBuffers, inside, -, -⟩ := G.locate_sound wf known eq located
      obtain ⟨lane, below, word, listed, same⟩ :=
        (site_store wf known eq tensors found rfl (few _ found) rfl full).mp member
      exact ⟨_, found, rfl, inBuffers, lane, word, listed, below, inside, same⟩
    cases address with
    | lds offset => exact (nothing rfl member).elim
    | _ =>
      simp only [Bool.and_eq_true] at placed
      exact outside placed.1 placed.2
  | nstore short low high address delta data =>
    cases address with
    | lds offset => exact (nothing rfl member).elim
    | _ => cases placed
  | rmw => cases placed
  | _ => exact (nothing rfl member).elim

/-- Placed accesses are plain loads and stores, and those that store to global memory store words. -/
theorem placed_plain {interval : Nat} {op : SymOp} (placed : (Event.access interval op).Placed G forms setting) :
    (op.denote env G).isLate = false ∧ ∀ space, (op.denote env G).written space = (op.denote env G).stores space := by
  unfold Event.Placed Event.placed at placed
  cases op <;> first | exact ⟨rfl, fun _ => rfl⟩ | cases placed

end AMDGPU.Symbolic
