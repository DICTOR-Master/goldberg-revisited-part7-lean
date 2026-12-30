module

public import GoldbergRevisited.P7XMedFill

@[expose] public section

/-!
# 12-X on the median: control (must fail) for the union

The union of the piece `pin3 f g` (gap `g > 0`) and its images under the same four motions `quadMots (mxS1 g) mxS2` is the
hull `mxK f g` (`mx_union`, the positive twin). The hull `mxK f (2 g)` of the corners with the wrong gap `2 g` is not that
union (`mx_control_wrong_gap`): its lowest corner lies at height `-3 - 4 g`, below every corner of the union.
-/

namespace GoldbergRevisited

open Set

section P7XMedControl

variable {f g : ℝ}

theorem mxK_above (g : ℝ) (hg : 0 ≤ g) : mxK f g ⊆ {z : Space | -3 - 2 * g ≤ z 2} := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [mxV] <;> linarith
  · exact convex_halfSpace_ge (f := fun z : Space => z 2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _

/-- **control (must fail)**: with the wrong gap `2 g` the hull is not the union of the same four pieces -/
theorem mx_control_wrong_gap (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hg : 0 < g) :
    mxK f (2 * g) ≠ ⋃ i, quadMots (mxS1 g) mxS2 i '' pin3 f g := by
  intro h
  rw [← (mx_union hf0 hf1 hg.le).1] at h
  have hm : mxV f (2 * g) 13 ∈ mxK f g := h ▸ subset_convexHull ℝ _ ⟨13, rfl⟩
  have := mxK_above g hg.le hm
  simp [mxV] at this
  linarith

end P7XMedControl

end GoldbergRevisited
