import AMDGPU.Lowering.Instr.GroupValue
import AMDGPU.Lowering.Instr.GroupProduct
import PtxSem.Semantics.Wgmma

/-!
`wgmma` in the PTX semantics and in `AMDGPU.Lowering.Rows.GroupProductExpected`: both put the elements of the factors and of the
result at the same places, an integer result is the same, and the exact sum of `GroupValueExpected` is the PTX result.
`performed_integer` and `performed_float` read these values off `performWgmma`. It has no result for a descriptor with a base
offset.
-/

open PtxSem.Semantics (B32 ExtReal Mem Reg RegFile Val WgDesc WgPart WgSpec performWgmma wgAccumAt wgARegAt wgFloatAt wgIntAt
  wgMatrix wgRegFloat wgRegInt wgRegMatrix)

namespace AMDGPU.Lowering.Rows

/-! ### Places -/

/-- The elements of a factor in shared memory. The high word is the upper half of the PTX descriptor. -/
theorem descriptor_address (low high : Word) (kMajor : Bool) (size mn k : Nat) :
    (WgDesc.ofBits (high ++ low : BitVec 64).toNat).addr kMajor size mn k = Descriptor.address ⟨low, high⟩ kMajor size mn k := by
  have whole : (high ++ low : BitVec 64).toNat = high.toNat * 2 ^ 32 + low.toNat := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt low.isLt]
  have lowSmall := low.isLt
  have highSmall := high.isLt
  have mode : high.toNat / 2 ^ 30 < 4 := by omega
  have parts : (high ++ low : BitVec 64).toNat % 2 ^ 14 = low.toNat % 2 ^ 14 ∧
      (high ++ low : BitVec 64).toNat / 2 ^ 16 % 2 ^ 14 = low.toNat / 2 ^ 16 % 2 ^ 14 ∧
      (high ++ low : BitVec 64).toNat / 2 ^ 32 % 2 ^ 14 = high.toNat % 2 ^ 14 ∧
      (high ++ low : BitVec 64).toNat / 2 ^ 62 % 4 = high.toNat / 2 ^ 30 := by
    rw [whole]
    omega
  simp only [WgDesc.ofBits, parts.1, parts.2.1, parts.2.2.1, parts.2.2.2, WgDesc.addr, Descriptor.address, Descriptor.swizzle,
    Descriptor.offset, Descriptor.line, Descriptor.start, Descriptor.stride, Descriptor.leading, Descriptor.mode]
  have modes : high.toNat / 2 ^ 30 = 0 ∨ high.toNat / 2 ^ 30 = 1 ∨ high.toNat / 2 ^ 30 = 2 ∨ high.toNat / 2 ^ 30 = 3 := by omega
  rcases modes with mode | mode | mode | mode <;> simp only [mode] <;> cases kMajor <;>
    simp [WgDesc.offset, WgDesc.line, PtxSem.Semantics.Swizzle.apply, PtxSem.Semantics.Swizzle.bytes]

theorem result_place (thread item : Nat) : wgAccumAt thread item = groupPlace thread item := rfl

theorem source_place (parts count row k : Nat) : wgARegAt parts count row k = groupSource parts count row k := rfl

/-! ### Values -/

/-- The integer result of the PTX semantics is the word of the statement. -/
theorem integer_result (p : GroupProduct) (whole : p.a.isInteger = true) (start : Word) (a b : Nat → Word) :
    (List.range p.depth).foldl (fun sum k => sum + p.a.integer (a k) * p.b.integer (b k)) (start.toNat : ℤ) % 2 ^ 32 =
      (p.sum start a b).toNat := by
  have fold (items : List Nat) (value : Nat → ℤ) (sum : ℤ) : items.foldl (fun sum k => sum + value k) sum = sum + (items.map value).sum := by
    induction items generalizing sum with
    | nil => simp
    | cons item items step => rw [List.foldl_cons, step, List.map_cons, List.sum_cons, add_assoc]
  unfold GroupProduct.sum
  rw [whole, ite_eq_left rfl, fold, BitVec.toNat_add, BitVec.toNat_ofInt]
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  simp

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

omit [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
/-- The exact sum is the PTX result for factors that are numbers. `x` and `y` are the factors before the negation. -/
theorem exact_result (count : Nat) (start : 𝕜) (negateA negateB : Bool) (x y : Nat → 𝕜) :
    let neg (negate : Bool) (value : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
      if negate then PtxSem.Semantics.FP.sub ((0 : 𝕜) : ExtReal 𝕜) value else some value
    (List.range count).foldlM (init := (start : ExtReal 𝕜)) (fun sum k => do
        PtxSem.Semantics.FP.add sum (← PtxSem.Semantics.FP.mul (← neg negateA (x k : ExtReal 𝕜)) (← neg negateB (y k : ExtReal 𝕜)))) =
      some (((start + ((List.range count).map fun k => (if negateA then -x k else x k) * (if negateB then -y k else y k)).sum : 𝕜)) : ExtReal 𝕜) := by
  intro neg
  have negated (negate : Bool) (value : 𝕜) : neg negate (value : ExtReal 𝕜) = some (((if negate then -value else value : 𝕜)) : ExtReal 𝕜) := by
    cases negate with
    | false => rfl
    | true =>
      change PtxSem.Semantics.FP.sub ((0 : 𝕜) : ExtReal 𝕜) (value : ExtReal 𝕜) = some ((-value : 𝕜) : ExtReal 𝕜)
      rw [← zero_sub value]
      with_unfolding_all rfl
  induction count with
  | zero => simp
  | succ count step =>
    rw [List.range_succ, List.foldlM_append, step, List.map_append, List.sum_append, ← add_assoc]
    simp only [List.foldlM_cons, List.foldlM_nil, negated, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rfl

omit [IsStrictOrderedRing 𝕜] in
/-- The exact sum of the statement in the field of the PTX semantics. -/
theorem exact_cast (p : GroupProduct) (start : ℚ) (a b : Nat → Word) :
    ((p.exact start a b : ℚ) : 𝕜) = (start : 𝕜) + ((List.range p.depth).map fun k =>
      (if p.negateA then -((Reconstruct.Numerics.codeNumber p.a.format (a k).toNat : ℚ) : 𝕜) else
        ((Reconstruct.Numerics.codeNumber p.a.format (a k).toNat : ℚ) : 𝕜)) *
      (if p.negateB then -((Reconstruct.Numerics.codeNumber p.b.format (b k).toNat : ℚ) : 𝕜) else
        ((Reconstruct.Numerics.codeNumber p.b.format (b k).toNat : ℚ) : 𝕜))).sum := by
  unfold GroupProduct.exact FactorType.number
  rw [Rat.cast_add, Rat.cast_list_sum, List.map_map]
  refine congrArg ((start : 𝕜) + List.sum ·) (List.map_congr_left fun k _ => ?_)
  simp only [Function.comp_apply, Rat.cast_mul]
  split_ifs <;> simp

/-! ### A performed `wgmma` -/

theorem known_items {α β : Type} {read : α → Option β} : ∀ {inputs : List α} {outputs : List β}, inputs.mapM read = some outputs →
    ∀ (index : Nat) (small : index < inputs.length), ∃ output, read inputs[index] = some output ∧ outputs[index]? = some output
  | [], _, _, index, small => absurd small (Nat.not_lt_zero index)
  | input :: inputs, outputs, done, index, small => by
    rw [List.mapM_cons] at done
    obtain ⟨first, head, done⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨others, tail, done⟩ := Option.bind_eq_some_iff.mp done
    obtain rfl := Option.some.inj done
    cases index with
    | zero => exact ⟨first, head, rfl⟩
    | succ index => exact known_items tail index (Nat.lt_of_succ_lt_succ small)

theorem finished_items {α β ε : Type} {read : α → Except ε β} : ∀ {inputs : List α} {outputs : List β}, inputs.mapM read = .ok outputs →
    outputs.length = inputs.length ∧
    ∀ (index : Nat) (small : index < inputs.length), ∃ output, read inputs[index] = .ok output ∧ outputs[index]? = some output
  | [], outputs, done => by
    obtain rfl : [] = outputs := Except.ok.inj done
    exact ⟨rfl, fun index small => absurd small (Nat.not_lt_zero index)⟩
  | input :: inputs, outputs, done => by
    rw [List.mapM_cons] at done
    cases head : read input with
    | error message =>
      rw [head] at done
      cases done
    | ok first =>
      rw [head] at done
      cases tail : inputs.mapM read with
      | error message =>
        change (inputs.mapM read >>= fun others => pure (first :: others)) = Except.ok outputs at done
        rw [tail] at done
        cases done
      | ok others =>
        change (inputs.mapM read >>= fun others => pure (first :: others)) = Except.ok outputs at done
        rw [tail] at done
        obtain rfl : first :: others = outputs := Except.ok.inj done
        obtain ⟨count, known⟩ := finished_items tail
        refine ⟨congrArg (· + 1) count, fun index small => ?_⟩
        cases index with
        | zero => exact ⟨first, head, rfl⟩
        | succ index => exact known index (Nat.lt_of_succ_lt_succ small)

theorem known_row {β : Type} [Inhabited β] {count : Nat} {read : Nat → Option β} {items : Array β}
    (done : (List.range count).toArray.mapM read = some items) {index : Nat} (small : index < count) : read index = some items[index]! := by
  rw [List.mapM_toArray] at done
  change Option.map List.toArray ((List.range count).mapM read) = some items at done
  obtain ⟨list, listed, rfl⟩ := Option.map_eq_some_iff.mp done
  obtain ⟨item, known, at_⟩ := known_items listed index (by simpa using small)
  rw [List.getElem_range] at known
  rw [known, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, at_]
  rfl

/-- The elements of a matrix that the PTX semantics has read. -/
theorem known_matrix {β : Type} [Inhabited β] {rows columns : Nat} {read : Nat → Nat → Option β} {matrix : Array (Array β)}
    (done : ((List.range rows).toArray.mapM fun row => (List.range columns).toArray.mapM (read row)) = some matrix) {row column : Nat}
    (rowSmall : row < rows) (columnSmall : column < columns) : read row column = some (matrix[row]!)[column]! :=
  known_row (known_row done rowSmall) columnSmall


theorem finished_bind {α β ε : Type} {first : Except ε α} {next : α → Except ε β} {result : β} (done : first >>= next = .ok result) :
    ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first with
  | error message => cases done
  | ok value => exact ⟨value, rfl, done⟩

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
/-- The registers after the accumulators got their values. -/
theorem accumulators_written (values : List (Nat × Val 𝕜)) (apart : (values.map Prod.fst).Nodup) (rf : RegFile 𝕜) {index : Nat}
    {register : Nat} {value : Val 𝕜} (at_ : values[index]? = some (register, value)) :
    (values.foldl (fun rf (r, v) => rf.set (⟨r⟩ : Reg B32) v) rf).b32 register = value := by
  have kept : ∀ (values : List (Nat × Val 𝕜)) (rf : RegFile 𝕜), register ∉ values.map Prod.fst →
      (values.foldl (fun rf (r, v) => rf.set (⟨r⟩ : Reg B32) v) rf).b32 register = rf.b32 register := by
    intro values
    induction values with
    | nil => exact fun _ _ => rfl
    | cons first values step =>
      intro rf other
      rw [List.map_cons, List.mem_cons, not_or] at other
      rw [List.foldl_cons, step _ other.2]
      exact ite_eq_right other.1
  induction values generalizing rf index with
  | nil => cases at_
  | cons first values step =>
    rw [List.map_cons, List.nodup_cons] at apart
    rw [List.foldl_cons]
    cases index with
    | zero =>
      obtain rfl : first = (register, value) := Option.some.inj at_
      rw [kept values _ apart.1]
      exact ite_eq_left rfl
    | succ index => exact step apart.2 _ at_

/-- The place of an element of the first factor, as the PTX semantics reads it. -/
def readFirst {β : Type} (spec : WgSpec) (p : WgPart) (registers : Nat → Option (RegFile 𝕜)) (memory : Nat → Option β)
    (register : Nat → Val 𝕜 → Option β) (row k : Nat) : Option β :=
  if spec.aRegs.isEmpty then memory ((WgDesc.ofBits p.aDesc).addr (!spec.transA) spec.ty.a.bytes row k)
  else do
    let (thread, index, part) := wgARegAt (4 / spec.ty.a.bytes) spec.shape.k row k
    register part ((← registers thread).b32 (← spec.aRegs[index]?))

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
theorem known_first {β : Type} [Inhabited β] {spec : WgSpec} {p : WgPart} {registers : Nat → Option (RegFile 𝕜)}
    {memory : Nat → Option β} {register : Nat → Val 𝕜 → Option β} {matrix : Array (Array β)}
    (done : (if spec.aRegs.isEmpty then wgMatrix memory (WgDesc.ofBits p.aDesc) (!spec.transA) spec.ty.a.bytes 64 spec.shape.k
      else wgRegMatrix register registers spec.aRegs spec.ty.a spec.shape.k) = some matrix)
    {row k : Nat} (rowSmall : row < 64) (columnSmall : k < spec.shape.k) :
    readFirst spec p registers memory register row k = some (matrix[row]!)[k]! := by
  unfold readFirst
  split_ifs at done ⊢
  all_goals exact known_matrix done rowSmall columnSmall

theorem place_small {n thread item : Nat} (eights : n % 8 = 0) (threadSmall : thread < 128) (itemSmall : item < n / 2) :
    (groupPlace thread item).1 < 64 ∧ (groupPlace thread item).2 < n := by
  unfold groupPlace
  constructor <;> dsimp only <;> omega

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
theorem finished_sum {found : Option (ExtReal 𝕜)} {register : Nat} {result : Nat × Val 𝕜}
    (done : (match found with
      | some total => pure (register, .num .fp32 total)
      | _ => throw "wgmma: an infinite or NaN product or sum") = (.ok result : Except String _)) :
    ∃ total, found = some total ∧ result = (register, .num .fp32 total) := by
  cases found with
  | none => cases done
  | some total => exact ⟨total, rfl, (Except.ok.inj done).symm⟩

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
/-- The step of the PTX semantics for a thread, where `value` gives an accumulator its value. -/
theorem thread_finished {regs : Nat → Option (RegFile 𝕜)} {message : String} {wg : Nat} {files : List (Nat × Nat × RegFile 𝕜)}
    {accumulators : List Nat} {value : Nat × Nat × RegFile 𝕜 → Nat × Nat → Except String (Nat × Val 𝕜)} {out : List (Nat × RegFile 𝕜)}
    (known : ((List.range 128).mapM fun t => match regs (128 * wg + t) with
      | some rf => pure (128 * wg + t, t, rf)
      | none => throw message) = (.ok files : Except String _))
    (done : (files.mapM fun file => do
      let values ← accumulators.zipIdx.mapM (value file)
      pure (file.1, values.foldl (fun (rf : RegFile 𝕜) (r, v) => rf.set (⟨r⟩ : Reg B32) v) file.2.2)) = (.ok out : Except String _))
    (named : ∀ file place written, value file place = .ok written → written.1 = place.1)
    (apart : accumulators.Nodup) {thread item : Nat} (threadSmall : thread < 128) (itemSmall : item < accumulators.length) :
    ∃ before after : RegFile 𝕜, regs (128 * wg + thread) = some before ∧ out[thread]? = some (128 * wg + thread, after) ∧
      value (128 * wg + thread, thread, before) (accumulators[item], item) =
        .ok (accumulators[item], after.b32 accumulators[item]) := by
  obtain ⟨fileCount, fileKnown⟩ := finished_items known
  rw [List.length_range] at fileCount
  obtain ⟨file, found, fileAt⟩ := fileKnown thread (by rwa [List.length_range])
  rw [List.getElem_range] at found
  cases present : regs (128 * wg + thread) with
  | none =>
    rw [present] at found
    cases found
  | some before =>
    rw [present] at found
    obtain rfl : (128 * wg + thread, thread, before) = file := Except.ok.inj found
    obtain ⟨_, outKnown⟩ := finished_items done
    obtain ⟨written, finished, outAt⟩ := outKnown thread (fileCount ▸ threadSmall)
    rw [(List.getElem?_eq_some_iff.mp fileAt).2] at finished
    obtain ⟨values, valuesDone, finished⟩ := finished_bind finished
    obtain rfl := Except.ok.inj finished
    obtain ⟨valueCount, valueKnown⟩ := finished_items valuesDone
    have names : values.map Prod.fst = accumulators := by
      refine List.ext_getElem? fun index => ?_
      rw [List.getElem?_map]
      by_cases small : index < accumulators.length
      · obtain ⟨written, finished, at_⟩ := valueKnown index (by rwa [List.length_zipIdx])
        rw [at_, Option.map_some, named _ _ _ finished, List.getElem_zipIdx, List.getElem?_eq_getElem small]
      · rw [List.getElem?_eq_none (by rw [valueCount, List.length_zipIdx]; omega), List.getElem?_eq_none (by omega)]
        rfl
    obtain ⟨⟨register, result⟩, finished, at_⟩ := valueKnown item (by rwa [List.length_zipIdx])
    have same := named _ _ _ finished
    rw [List.getElem_zipIdx, Nat.zero_add] at finished same
    dsimp only at same
    subst same
    refine ⟨before, _, rfl, outAt, ?_⟩
    rw [accumulators_written values (names ▸ apart) before at_]
    exact finished

omit [IsStrictOrderedRing 𝕜] in
/-- What a finished integer `wgmma` of the PTX semantics puts into an accumulator. The parser takes only shapes with
`columns` and `count`. -/
theorem performed_integer {spec : WgSpec} {p : WgPart} {wg : Nat} {regs : Nat → Option (RegFile 𝕜)} {m : Mem 𝕜}
    {out : List (Nat × RegFile 𝕜)} (done : performWgmma spec p wg regs m = .ok out) (integers : spec.ty.d = .s32)
    (columns : spec.shape.n % 8 = 0) (count : spec.d.length = spec.shape.n / 2) (apart : spec.d.Nodup)
    {thread item : Nat} (threadSmall : thread < 128) (itemSmall : item < spec.d.length) :
    ∃ (before after : RegFile 𝕜) (x y : Nat → ℤ) (start : ℤ),
      regs (128 * wg + thread) = some before ∧ out[thread]? = some (128 * wg + thread, after) ∧
      (∀ k < spec.shape.k, readFirst spec p (fun t => regs (128 * wg + t)) (wgIntAt m · spec.ty.a) (wgRegInt spec.ty.a)
        (groupPlace thread item).1 k = some (x k)) ∧
      (∀ k < spec.shape.k, wgIntAt m ((WgDesc.ofBits p.bDesc).addr (!spec.transB) spec.ty.b.bytes (groupPlace thread item).2 k) spec.ty.b =
        some (y k)) ∧
      (if p.scaleD then (before.b32 spec.d[item]).bits? .w32 = some start else start = 0) ∧
      after.b32 spec.d[item] = .int ((List.range spec.shape.k).foldl (fun sum k => sum + x k * y k) start % 2 ^ 32) := by
  have small := place_small columns threadSmall (count ▸ itemSmall)
  unfold performWgmma at done
  simp only [integers] at done
  split at done
  · cases done
  obtain ⟨files, known, done⟩ := finished_bind done
  split at done
  next A first =>
    split at done
    next B second =>
      obtain ⟨before, after, present, written, value⟩ := thread_finished known done (fun file place written finished => by
        split at finished
        · split at finished
          · exact (Except.ok.inj finished) ▸ rfl
          · cases finished
        · exact (Except.ok.inj finished) ▸ rfl) apart threadSmall itemSmall
      refine ⟨before, after, fun k => (A[(groupPlace thread item).1]!)[k]!, fun k => (B[(groupPlace thread item).2]!)[k]!, ?_⟩
      have factors := And.intro (fun k (kSmall : k < spec.shape.k) => known_first first small.1 kSmall)
        (fun k (kSmall : k < spec.shape.k) => known_matrix second small.2 kSmall)
      split at value
      next scaled =>
        split at value
        next start held =>
          exact ⟨start, present, written, factors.1, factors.2, (ite_eq_left scaled).mpr held,
            (Prod.mk.inj (Except.ok.inj value)).2.symm⟩
        next => cases value
      next scaled =>
        exact ⟨0, present, written, factors.1, factors.2, (ite_eq_right scaled).mpr rfl, (Prod.mk.inj (Except.ok.inj value)).2.symm⟩
    next => cases done
  next => cases done

omit [IsStrictOrderedRing 𝕜] in
/-- What a finished floating-point `wgmma` of the PTX semantics puts into an accumulator. `exact_result` has the sum. -/
theorem performed_float {spec : WgSpec} {p : WgPart} {wg : Nat} {regs : Nat → Option (RegFile 𝕜)} {m : Mem 𝕜}
    {out : List (Nat × RegFile 𝕜)} (done : performWgmma spec p wg regs m = .ok out) (floats : spec.ty.d = .f32)
    (columns : spec.shape.n % 8 = 0) (count : spec.d.length = spec.shape.n / 2) (apart : spec.d.Nodup)
    {thread item : Nat} (threadSmall : thread < 128) (itemSmall : item < spec.d.length) :
    let neg (negate : Bool) (value : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
      if negate then PtxSem.Semantics.FP.sub ((0 : 𝕜) : ExtReal 𝕜) value else some value
    ∃ (before after : RegFile 𝕜) (x y : Nat → ExtReal 𝕜) (start total : ExtReal 𝕜),
      regs (128 * wg + thread) = some before ∧ out[thread]? = some (128 * wg + thread, after) ∧
      (∀ k < spec.shape.k, readFirst spec p (fun t => regs (128 * wg + t)) (wgFloatAt m · spec.ty.a) (wgRegFloat spec.ty.a)
        (groupPlace thread item).1 k = some (x k)) ∧
      (∀ k < spec.shape.k, wgFloatAt m ((WgDesc.ofBits p.bDesc).addr (!spec.transB) spec.ty.b.bytes (groupPlace thread item).2 k) spec.ty.b =
        some (y k)) ∧
      (if p.scaleD then PtxSem.Semantics.FP.ofVal .fp32 (before.b32 spec.d[item]) = some start else start = ((0 : 𝕜) : ExtReal 𝕜)) ∧
      (List.range spec.shape.k).foldlM (init := start) (fun sum k => do
        PtxSem.Semantics.FP.add sum (← PtxSem.Semantics.FP.mul (← neg spec.negA (x k)) (← neg spec.negB (y k)))) = some total ∧
      after.b32 spec.d[item] = .num .fp32 total := by
  intro neg
  have small := place_small columns threadSmall (count ▸ itemSmall)
  unfold performWgmma at done
  simp only [floats] at done
  split at done
  · cases done
  obtain ⟨files, known, done⟩ := finished_bind done
  split at done
  next A first =>
    split at done
    next B second =>
      obtain ⟨before, after, present, written, value⟩ := thread_finished known done (fun file place written finished => by
        by_cases scaled : p.scaleD = true
        · rw [ite_eq_left scaled] at finished
          split at finished
          · obtain ⟨_, _, finished⟩ := finished_bind finished
            obtain ⟨_, _, rfl⟩ := finished_sum finished
            rfl
          · cases finished
        · rw [ite_eq_right scaled] at finished
          obtain ⟨_, _, finished⟩ := finished_bind finished
          obtain ⟨_, _, rfl⟩ := finished_sum finished
          rfl) apart threadSmall itemSmall
      refine ⟨before, after, fun k => (A[(groupPlace thread item).1]!)[k]!, fun k => (B[(groupPlace thread item).2]!)[k]!, ?_⟩
      have factors := And.intro (fun k (kSmall : k < spec.shape.k) => known_first first small.1 kSmall)
        (fun k (kSmall : k < spec.shape.k) => known_matrix second small.2 kSmall)
      by_cases scaled : p.scaleD = true
      · rw [ite_eq_left scaled] at value
        split at value
        next start held =>
          obtain ⟨_, same, value⟩ := finished_bind value
          obtain rfl := Except.ok.inj same
          obtain ⟨total, summed, value⟩ := finished_sum value
          exact ⟨start, total, present, written, factors.1, factors.2, (ite_eq_left scaled).mpr held, summed,
            (Prod.mk.inj value).2⟩
        next => cases value
      · rw [ite_eq_right scaled] at value
        obtain ⟨_, same, value⟩ := finished_bind value
        obtain rfl := Except.ok.inj same
        obtain ⟨total, summed, value⟩ := finished_sum value
        exact ⟨_, total, present, written, factors.1, factors.2, (ite_eq_right scaled).mpr rfl, summed,
          (Prod.mk.inj value).2⟩
    next => cases done
  next => cases done

end AMDGPU.Lowering.Rows

#print axioms AMDGPU.Lowering.Rows.descriptor_address
#print axioms AMDGPU.Lowering.Rows.integer_result
#print axioms AMDGPU.Lowering.Rows.exact_result
#print axioms AMDGPU.Lowering.Rows.exact_cast
#print axioms AMDGPU.Lowering.Rows.performed_integer
#print axioms AMDGPU.Lowering.Rows.performed_float
#print axioms AMDGPU.Lowering.Rows.group_product_expected
#print axioms AMDGPU.Lowering.Rows.group_value_expected
#print axioms AMDGPU.Lowering.Rows.factor_code_expected
