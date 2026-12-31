import AMDGPU.Lowering.Instr.ElementRowsSpec
import AMDGPU.Lowering.Instr.MemoryRowsSpec

/-!
Complete `ld`, `ld.v2`, `ld.v4`, `st`, `st.v2` and `st.v4`: the access together with the code that extends or
takes apart the loaded words (`ConvertIntegerExpected`, `SplitElementsExpected`), or that puts together the
words to store (`JoinElementsExpected`). The statements hold for every code that implements a result.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The code reads the loaded registers and no others. -/
def ReadsLoaded (place : Placement) (code : Code) (inputs : List RegWidth) (temp count : Nat) : Prop :=
  place.Fits code ∧ place.sources = (List.range count).map (fun k => .vgpr (temp + k)) ∧ count = regCount inputs ∧
    place.predicates = [] ∧ place.masks = [] ∧ code.masks = []

/-- After the load of `loaded` and the code, active lanes have the results in consecutive registers from
`place.dst`. Inactive lanes keep them. -/
def Converted (place : Placement) (code : Code) (inputs outputs : List RegWidth)
    (result : List Nat → List Bool → Option (List Nat × List Bool)) (r r' : Regs) (temps : List Nat)
    (loaded : Fin 64 → List Word) : Prop :=
  ∃ words : Fin 64 → List Word,
    (∀ lane : Fin 64, r.exec[lane] = true → ∀ expected, result (values inputs (loaded lane)) [] = some expected →
      values outputs (words lane) = expected.1) ∧
    (∀ index < code.words.length, Writes r r' (place.dst + index) fun lane => (words lane).getD index 0) ∧
    Keeps r r' (temps ++ place.vregs code) (place.sregs code)

/-- `ld` of whole words into registers of any type. -/
def LoadConvertedExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (code : Code) (inputs outputs : List RegWidth) (result : List Nat → List Bool → Option (List Nat × List Bool))
    (r : Regs) (address : Address) (location : Location) (queue : Queue) (count temp next : Nat) (place : Placement),
    Implements code inputs 0 outputs result → r.locate address = some location → location.queue = some queue →
    ReadsLoaded place code inputs temp count →
    (∀ lane : Fin 64, r.exec[lane] = true → ∀ word < count, ((location.address (4 * word))[lane]).isSome) →
    ∃ op, (Instr.load count temp address).effect r next = .memory queue op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (completion : Completion),
        m.Allows g op completion → rest.regs = r →
        let r₁ := ((m.complete g i op rest completion).wave g i).regs
        ∃ (r' : Regs) (loaded : Fin 64 → List Word), Run (place.instrs code) r₁ r' ∧
          (∀ lane : Fin 64, r.exec[lane] = true → (loaded lane).length = count ∧ ∀ word < count, ∀ k < 4,
            m.Visible g .vector location.space (((location.address (4 * word))[lane]).getD 0 + k)
              (wordByte ((loaded lane).getD word 0) k)) ∧
          Converted place code inputs outputs result r r' ((List.range count).map (temp + ·)) loaded

/-- `ld` of 8 and 16 bits, and `ld.v2` of 8-bit elements, which is one access of 16 bits. The loaded word is
extended by the sign or by zeros. -/
def LoadNarrowConvertedExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (code : Code) (input : RegWidth) (outputs : List RegWidth)
    (result : List Nat → List Bool → Option (List Nat × List Bool))
    (r : Regs) (address : Address) (location : Location) (queue : Queue) (short signed : Bool) (temp next : Nat)
    (place : Placement),
    Implements code [input] 0 outputs result → r.locate address = some location → location.queue = some queue →
    ReadsLoaded place code [input] temp 1 →
    (∀ lane : Fin 64, r.exec[lane] = true → ((location.address 0)[lane]).isSome) →
    let size := if short then 2 else 1
    ∃ op, (Instr.narrowLoad ⟨short, signed, .word⟩ temp address).effect r next = .memory queue op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (completion : Completion),
        m.Allows g op completion → rest.regs = r →
        let r₁ := ((m.complete g i op rest completion).wave g i).regs
        ∃ (r' : Regs) (loaded : Fin 64 → Word), Run (place.instrs code) r₁ r' ∧
          (∀ lane : Fin 64, r.exec[lane] = true → ∃ bits : Word,
            (if signed then (loaded lane).toInt else (loaded lane).toNat) = lowInteger signed size bits ∧
            ∀ k < size, m.Visible g .vector location.space (((location.address 0)[lane]).getD 0 + k) (wordByte bits k)) ∧
          Converted place code [input] outputs result r r' [temp] fun lane => [loaded lane]

/-- `st`, `st.v2` and `st.v4`: the code runs first, and its result registers are stored. `narrow` is the size
of an access of 8 or 16 bits, which takes one register. The address is in other registers. -/
def StoreConvertedExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (code : Code) (inputs outputs : List RegWidth) (result : List Nat → List Bool → Option (List Nat × List Bool))
    (r : Regs) (address : Address) (location : Location) (queue : Queue) (next : Nat) (place : Placement),
    Implements code inputs 0 outputs result → r.locate address = some location → location.queue = some queue →
    place.Fits code → place.sources.length = regCount inputs → place.predicates = [] → place.masks = [] →
    code.masks = [] →
    (∀ index ∈ Instr.addressRegs address, index ∉ place.vregs code) →
    (∀ index ∈ Instr.addressScalars address, index ∉ place.sregs code) →
    ∃ (r' : Regs) (words : Fin 64 → List Word), Run (place.instrs code) r r' ∧
      (∀ lane : Fin 64, ∀ expected, result (values inputs (place.sources.map (r.vsrc lane))) [] = some expected →
        values outputs (words lane) = expected.1) ∧
      Keeps r r' (place.vregs code) (place.sregs code) ∧
      (let count := code.words.length
        let position (index : Fin 64 × Fin count) := (location.address (4 * index.2.val))[index.1]
        let stores (index : Fin 64 × Fin count) := r.exec[index.1] = true ∧ (position index).isSome
        let target (index : Fin 64 × Fin count) := (position index).getD 0
        BytesApart 4 stores target →
        ∃ op, (Instr.store count place.dst address).effect r' next = .memory queue op ∧
          ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (completion : Completion),
            m.Allows g op completion →
            let m' := m.complete g i op rest completion
            BytesLand 4 (m.memory g location.space) (m'.memory g location.space) stores target
              (fun index => (words index.1).getD index.2.val 0) ∧
            OnlyMemory m m' g i rest location.space) ∧
      ∀ short : Bool, 0 < code.words.length →
        let size := if short then 2 else 1
        let stores (lane : Fin 64) := r.exec[lane] = true ∧ (location.address 0)[lane].isSome
        let target (lane : Fin 64) := (location.address 0)[lane].getD 0
        BytesApart size stores target →
        ∃ op, (Instr.narrowStore short false place.dst address).effect r' next = .memory queue op ∧
          ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (completion : Completion),
            m.Allows g op completion →
            let m' := m.complete g i op rest completion
            BytesLand size (m.memory g location.space) (m'.memory g location.space) stores target
              (fun lane => (words lane).getD 0 0) ∧
            OnlyMemory m m' g i rest location.space

end AMDGPU.Lowering.Rows
