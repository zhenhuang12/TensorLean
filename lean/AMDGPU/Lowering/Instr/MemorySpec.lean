import AMDGPU.Lowering.Instr.Sequence

/-!
Expected behaviour of PTX 32-bit loads and stores for the modeled AMDGPU opcodes. An operation is issued
first and completes later, so each statement gives what is issued and what completing it does in any
machine state, for every completion the memory system may choose. Each loaded byte is a visible value of
`Machine.Visible`. It is the byte in memory at completion when no other value is visible there.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- What a load of workgroup `g` through `cache` may return for the word at `address`. -/
def LoadedWord (m : Machine Group waves) (g : Group) (cache : Cache) (space : Space) (address : Nat)
    (value : Word) : Prop :=
  (∀ k < 4, m.Visible g cache space (address + k) (wordByte value k)) ∧
  ((∀ k < 4, ∀ other, m.Visible g cache space (address + k) other →
      other = m.memory g space (address + k)) →
    value = (m.memory g space).read address)

/-- A `vload` puts one word per address in consecutive registers of the active lanes and changes no
memory. A missing address gives 0. -/
def LoadLands (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending) (rest : Wave)
    (space : Space) (dst count : Nat) (active : Fin 64 → Bool)
    (address : Nat → Fin 64 → Option Nat) : Prop :=
  ∀ result, m.Allows g op result →
    let m' := m.complete g i op rest result
    (∀ word < count, ∀ lane : Fin 64,
      let value := ((m'.wave g i).regs.vgpr (dst + word))[lane]
      if active lane then
        match address word lane with
        | some place => LoadedWord m g .vector space place value
        | none => value = 0
      else value = (rest.regs.vgpr (dst + word))[lane]) ∧
    Keeps rest.regs (m'.wave g i).regs ((List.range count).map (dst + ·)) [] ∧
    m'.global = m.global ∧ m'.lds = m.lds

/-- `ld.global.b32` and its vectors through a raw buffer. Word `word` of a lane is checked against the
buffer's size on its own. -/
def LoadGlobalExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (buffer : Buffer) (count dst addr resource offset next : Nat),
    r.buffer? resource = some buffer →
    ∃ op, (Instr.bufferLoad count dst addr resource offset).effect r next = .memory .vm op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave),
        LoadLands m g i op rest .global dst count (fun lane => r.exec[lane]) fun word lane =>
          buffer.address? ((r.vgpr addr)[lane].toNat + offset + 4 * word)

/-- `ld.shared.b32`. -/
def LoadSharedExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (dst addr offset next : Nat),
    ∃ op, (Instr.dsRead32 dst addr offset).effect r next = .memory .lgkm op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave),
        LoadLands m g i op rest .lds dst 1 (fun lane => r.exec[lane]) fun _ lane =>
          some ((r.vgpr addr)[lane].toNat + offset)

/-- `ld.param`: kernel arguments are loaded to consecutive SGPRs, one value for all lanes. -/
def LoadParamExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (count dst base offset next : Nat),
    ∃ op, (Instr.sload count dst base offset).effect r next = .memory .lgkm op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g op result →
        let m' := m.complete g i op rest result
        (∀ word < count, LoadedWord m g .scalar .global ((r.pair base).toNat + offset + 4 * word)
          ((m'.wave g i).regs.sgpr (dst + word))) ∧
        Keeps rest.regs (m'.wave g i).regs [] ((List.range count).map (dst + ·)) ∧
        m'.global = m.global ∧ m'.lds = m.lds

/-- Words at different addresses do not overlap. -/
def WordsApart {Index : Type} (stores : Index → Prop) (address : Index → Nat) : Prop :=
  ∀ a b, stores a → stores b → a ≠ b → address a + 4 ≤ address b ∨ address b + 4 ≤ address a

/-- Every stored word can be read back, and other bytes are unchanged. -/
def StoreLands {Index : Type} (before after : Memory) (stores : Index → Prop)
    (address : Index → Nat) (value : Index → Word) : Prop :=
  (∀ index, stores index → after.read (address index) = value index) ∧
  ∀ byte, (∀ index, stores index → byte < address index ∨ address index + 4 ≤ byte) →
    after byte = before byte

/-- `st.global.b32` through a raw buffer. A lane that is inactive or out of range stores nothing. -/
def StoreGlobalExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (buffer : Buffer) (src addr resource offset next : Nat),
    r.buffer? resource = some buffer →
    let distance (lane : Fin 64) := (r.vgpr addr)[lane].toNat + offset
    let stores (lane : Fin 64) := r.exec[lane] = true ∧ distance lane < buffer.records
    let address (lane : Fin 64) := buffer.base + distance lane
    WordsApart stores address →
    ∃ op, (Instr.bufferStore src addr resource offset).effect r next = .memory .vm op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g op result →
        let m' := m.complete g i op rest result
        StoreLands m.global m'.global stores address (fun lane => (r.vgpr src)[lane]) ∧
        m'.lds = m.lds ∧ (m'.wave g i).regs = rest.regs

/-- `st.shared.b64`: two words per lane, in the LDS of the wave's workgroup only. -/
def StoreSharedExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (addr data offset next : Nat),
    let stores (word : Fin 64 × Fin 2) := r.exec[word.1] = true
    let address (word : Fin 64 × Fin 2) := (r.vgpr addr)[word.1].toNat + offset + 4 * word.2.val
    WordsApart stores address →
    ∃ op, (Instr.dsWrite64 addr data offset).effect r next = .memory .lgkm op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g op result →
        let m' := m.complete g i op rest result
        StoreLands (m.lds g) (m'.lds g) stores address
          (fun word => (r.vgpr (data + word.2.val))[word.1]) ∧
        (∀ h, h ≠ g → m'.lds h = m.lds h) ∧ m'.global = m.global ∧
        (m'.wave g i).regs = rest.regs

end AMDGPU.Lowering.Rows
