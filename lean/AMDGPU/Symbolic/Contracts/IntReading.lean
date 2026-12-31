import AMDGPU.Symbolic.Contracts.IntReadingSpec
import AMDGPU.Symbolic.MetaTheory.IntReading

namespace AMDGPU.Symbolic.Contracts

theorem reader_expected : ReaderExpected := by
  intro reader width positive
  refine ⟨fun value fits => Reader.read_ofInt positive fits, fun bits => ⟨?_, Reader.ofInt_read _ bits⟩⟩
  cases reader with
  | signed => exact ⟨BitVec.le_toInt bits, BitVec.toInt_lt⟩
  | unsigned => exact ⟨Int.natCast_nonneg _, show (bits.toNat : Int) < _ by exact_mod_cast bits.isLt⟩

theorem integer_reading_expected : IntegerReadingExpected := fun _ _ _ _ _ _ h => Term.toInt?_eval h

theorem no_wrap_expected : NoWrapExpected :=
  fun _ _ _ _ _ h => ⟨Term.toInt?_of_noWrap h, Term.eval_of_noWrap h⟩

theorem wide_reading_expected : WideReadingExpected :=
  fun _ _ _ _ _ _ _ => ⟨fun _ h => Term.toInt64?_eval h, Term.eval_of_noWrap64⟩

theorem overflow_expected : OverflowExpected := by
  intro env value lane
  constructor
  · simp [Term.toInt?, Term.eval, Op.eval, Reader.read, Reader.check, Reader.Fits]
  · simp [Term.toInt?, Term.eval, Op.eval, Reader.read, Reader.check, Reader.Fits]

end AMDGPU.Symbolic.Contracts
