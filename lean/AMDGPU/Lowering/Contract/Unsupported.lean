import AMDGPU.Lowering.Contract.UnsupportedSpec

namespace AMDGPU.Lowering.Contract

open Spec Layout

theorem readsCluster_iff (e : Expr) : readsCluster e = true ↔
    ∃ name ∈ ["clusterDim.x", "clusterDim.y", "clusterDim.z"], Mentions name e := by
  constructor
  · intro found
    induction e with
    | var name => exact ⟨name, List.contains_iff_mem.mp found, .var⟩
    | lit => cases found
    | get a i first second =>
      rcases Bool.or_eq_true_iff.mp found with h | h
      · obtain ⟨name, member, h⟩ := first h; exact ⟨name, member, .getArray h⟩
      · obtain ⟨name, member, h⟩ := second h; exact ⟨name, member, .getIndex h⟩
    | not a inner => obtain ⟨name, member, h⟩ := inner found; exact ⟨name, member, .not h⟩
    | as target a inner => obtain ⟨name, member, h⟩ := inner found; exact ⟨name, member, .as h⟩
    | ite a b c first second third =>
      rcases Bool.or_eq_true_iff.mp found with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · obtain ⟨name, member, h⟩ := first h; exact ⟨name, member, .condition h⟩
        · obtain ⟨name, member, h⟩ := second h; exact ⟨name, member, .whenTrue h⟩
      · obtain ⟨name, member, h⟩ := third h; exact ⟨name, member, .whenFalse h⟩
    | _ a b first second =>
      rcases Bool.or_eq_true_iff.mp found with h | h
      · obtain ⟨name, member, h⟩ := first h
        exact ⟨name, member, .left _ (by simp [binaryOperators]) h⟩
      · obtain ⟨name, member, h⟩ := second h
        exact ⟨name, member, .right _ (by simp [binaryOperators]) h⟩
  · rintro ⟨name, member, found⟩
    induction found with
    | var => exact List.contains_iff_mem.mpr member
    | getArray _ h => exact Bool.or_eq_true_iff.mpr (.inl h)
    | getIndex _ h => exact Bool.or_eq_true_iff.mpr (.inr h)
    | not _ h | as _ h => exact h
    | condition _ h | whenTrue _ h | whenFalse _ h => simp [readsCluster, h]
    | left op known _ h =>
      simp only [binaryOperators, List.mem_cons, List.not_mem_nil, or_false] at known
      rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Bool.or_eq_true_iff.mpr (.inl h)
    | right op known _ h =>
      simp only [binaryOperators, List.mem_cons, List.not_mem_nil, or_false] at known
      rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Bool.or_eq_true_iff.mpr (.inr h)

theorem anyEntry_iff {α : Type} (test : α → Bool) (shape : Shape) (x : shape.Tensor α) :
    anyEntry test shape x = true ↔ ∃ i, test (entry shape x i) = true := by
  induction shape with
  | scalar => exact ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  | dim size rest inner =>
    simp only [anyEntry, List.any_eq_true, List.mem_finRange, true_and, inner]
    exact ⟨fun ⟨i, j, h⟩ => ⟨⟨i, j⟩, h⟩, fun ⟨⟨i, j⟩, h⟩ => ⟨i, j, h⟩⟩

theorem ofCluster_iff {T : Type} (view : TensorLayout T) :
    (anyEntry readsCluster _ view.var || view.f_layout.any (anyEntry readsCluster _) ||
      view.allocated.any fun given => readsCluster given.1 || readsCluster given.2) = true ↔
      OfCluster view := by
  simp only [Bool.or_eq_true, Option.any_eq_true, anyEntry_iff, readsCluster_iff, OfCluster]
  constructor
  · rintro ((⟨i, name, member, h⟩ | ⟨place, given, i, name, member, h⟩) |
      ⟨⟨base, count⟩, given, ⟨name, member, h⟩ | ⟨name, member, h⟩⟩)
    · exact ⟨name, member, .inl ⟨i, h⟩⟩
    · exact ⟨name, member, .inr (.inl ⟨place, given, i, h⟩)⟩
    · exact ⟨name, member, .inr (.inr ⟨base, count, given, .inl h⟩)⟩
    · exact ⟨name, member, .inr (.inr ⟨base, count, given, .inr h⟩)⟩
  · rintro ⟨name, member, ⟨i, h⟩ | ⟨place, given, i, h⟩ | ⟨base, count, given, h | h⟩⟩
    · exact .inl (.inl ⟨i, name, member, h⟩)
    · exact .inl (.inr ⟨place, given, i, name, member, h⟩)
    · exact .inr ⟨(base, count), given, .inl ⟨name, member, h⟩⟩
    · exact .inr ⟨(base, count), given, .inr ⟨name, member, h⟩⟩

theorem mem_unsupported {T : Type} (view : TensorLayout T) (feature : Feature) :
    feature ∈ unsupported view ↔ Describes view feature := by
  have cluster := ofCluster_iff view
  unfold unsupported
  cases box : view.box <;> cases place : view.f_layout <;> cases extent : view.extent <;>
    cases swizzle : view.swizzle <;> cases feature <;>
    simp_all [Describes]

theorem mem_rejectionsIn {T : Type} (side other : Side) (views : List (TensorLayout T)) (index : ℕ)
    (feature : Feature) : ⟨side, index, feature⟩ ∈ rejectionsIn other views ↔
      side = other ∧ ∃ view, views[index]? = some view ∧ Describes view feature := by
  simp only [rejectionsIn, List.mem_flatMap, List.mem_map, Rejection.mk.injEq, Prod.exists,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨view, _, found, _, member, rfl, rfl, rfl⟩
    exact ⟨rfl, view, found, (mem_unsupported view _).mp member⟩
  · rintro ⟨rfl, view, found, described⟩
    exact ⟨view, index, found, feature, (mem_unsupported view _).mpr described, rfl, rfl, rfl⟩

theorem rejections_expected : RejectionsExpected := by
  intro State In Out layout index feature
  simp [Layout.rejections, mem_rejectionsIn]

theorem check_expected : CheckExpected := by
  intro State In Out layout
  unfold Layout.check
  split
  · rename_i none
    exact ⟨⟨fun _ => none, fun _ => rfl⟩, fun _ wrong => nomatch wrong⟩
  · rename_i some
    refine ⟨⟨fun wrong => (nomatch wrong), fun none => absurd none some⟩, fun errors same => ?_⟩
    cases same
    exact ⟨rfl, some⟩

theorem notation_rejected : NotationRejected := ⟨rfl, rfl⟩

theorem unsupported_never_verified : UnsupportedNeverVerified := by
  intro S sizes layout given found
  have rejected : layout.rejections ≠ [] := by
    rcases found with ⟨view, member, feature, described⟩ | ⟨view, member, feature, described⟩
    · obtain ⟨index, at_index⟩ := List.mem_iff_getElem?.mp member
      exact List.ne_nil_of_mem
        ((rejections_expected _ _ _ layout index feature).1.mpr ⟨view, at_index, described⟩)
    · obtain ⟨index, at_index⟩ := List.mem_iff_getElem?.mp member
      exact List.ne_nil_of_mem
        ((rejections_expected _ _ _ layout index feature).2.mpr ⟨view, at_index, described⟩)
  have check : S.check sizes = .error layout.rejections := by
    simp only [MemSpec.check, given, Layout.check, rejected, ite_false]
  obtain ⟨first, rest, list⟩ := List.exists_cons_of_ne_nil rejected
  refine ⟨⟨first, rest, list ▸ check⟩, fun target program entry verified => ?_⟩
  rw [verified.supported sizes] at check
  cases check

end AMDGPU.Lowering.Contract
