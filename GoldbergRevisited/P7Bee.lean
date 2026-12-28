module

public import GoldbergRevisited.P7Zono
public import GoldbergRevisited.P4BeeFam
public import GoldbergRevisited.P6Bee0

@[expose] public section

/-!
# Goldberg's 12-VI and 12-VI-0 (Part VII): every double bee-cell and every reduced one

M. Goldberg, "On the dodecahedral space-fillers", Geom. Dedicata 10 (1981) 79-89: 12-VI, the trapezo-rhombic dodecahedron
(double bee-cell); 12-VI-0, the reduced one.

* `goldberg12VI_image`: the double bee-cell `goldberg12VI L d` (`0 < d < L`) is the linear image `(X, Y, Z) ↦ (X, X + Y, s Z)`,
  `s = L + d`, of the Part IV family member `beefPrism r`, `r = (L - d) / (L + d)`, whose tiling the library proves for every
  `0 < r < 1` and every invertible linear image (`beef_image`). So every 12-VI and every linear image of it fills space.
* `goldberg12VI0_image`: the reduced cell `goldberg12VI0 L` (`L ≠ 0`) is the linear image of the Part VI cell `rbee`
  (`P6Bee0.lean`, copied unchanged from the Part VI entry), whose tiling uses the cell and its point reflection; the point
  reflection commutes with every linear map, so every invertible linear image of `rbee` fills space (`rbee_image`).
-/

namespace GoldbergRevisited

open Set Dodecahedra

section P7Bee

/-- picks the listed point equal to the goal's point -/
macro "bpick" : tactic => `(tactic| (
  repeat (first | (left; ext c; fin_cases c <;> simp <;> ring1) | right)
  all_goals (ext c; fin_cases c <;> simp <;> ring1)))

/-! ## 12-VI -/

theorem beeB_det {s : ℝ} (hs : s ≠ 0) : rdet !₂[1, 1, 0] !₂[0, 1, 0] !₂[0, 0, s] ≠ 0 := by
  simp [rdet]; exact hs

set_option maxHeartbeats 8000000 in
theorem beeCell_eq {s : ℝ} (hs : s ≠ 0) (r : ℝ) :
    goldberg12VI (s * (1 + r) / 2) (s * (1 - r) / 2) = colE _ _ _ (beeB_det hs) '' beefPrism r := by
  rw [beefPrism, colE_hull, goldberg12VI]
  congr 1
  simp only [beefPts, beeCellPts, Dodecahedra.pt, image_insert_eq, image_singleton, colE_apply]
  apply Set.Subset.antisymm
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> bpick
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> bpick

/-- **12-VI: every double bee-cell (`0 < d < L`) and every invertible linear image of it fills space** -/
theorem goldberg12VI_image {L d : ℝ} (hd : 0 < d) (hdL : d < L) (A : Space ≃L[ℝ] Space) :
    FillsSpace (A '' goldberg12VI L d) := by
  have hs : L + d ≠ 0 := by linarith
  have hs' : 0 < L + d := by linarith
  set r := (L - d) / (L + d) with hr
  have hL : L = (L + d) * (1 + r) / 2 := by rw [hr]; field_simp; ring
  have hD : d = (L + d) * (1 - r) / 2 := by rw [hr]; field_simp; ring
  have r0 : 0 < r := div_pos (by linarith) hs'
  have r1 : r < 1 := by rw [hr, div_lt_one hs']; linarith
  rw [show goldberg12VI L d = goldberg12VI ((L + d) * (1 + r) / 2) ((L + d) * (1 - r) / 2) by rw [← hL, ← hD],
    beeCell_eq hs r, image_image]
  have h := beef_image r r0 r1 ((hexF.toContinuousLinearEquiv.symm.trans (colE _ _ _ (beeB_det hs))).trans A)
  rw [image_image] at h
  convert h using 2
  ext z
  simp

theorem goldberg12VI_fillsSpace {L d : ℝ} (hd : 0 < d) (hdL : d < L) : FillsSpace (goldberg12VI L d) := by
  simpa using goldberg12VI_image hd hdL (ContinuousLinearEquiv.refl ℝ Space)

/-! ## 12-VI-0 -/

/-- **every invertible linear image of the reduced double bee-cell `rbee` fills space** (its motions are the identity and a
point reflection, which commute with linear maps) -/
theorem rbee_image (A : Space ≃L[ℝ] Space) : FillsSpace (A '' rbee) := by
  refine fillsSpace_image_of_conj rbeeFam ![isoR rbeeM0 rbeeM0_ortho (A (rbeeG0 0)), isoR rbeeM1 rbeeM1_ortho (A (rbeeG1 0))]
    rbeeB A rbee_isTiling ?_
  intro k z
  fin_cases k
  · exact isoR_conj _ rbeeM0 rbeeM0_ortho _ z (fun w => by
      have e : ∀ u : Space, matL rbeeM0 u = u := fun u => by ext i; fin_cases i <;> simp [matL_apply, rbeeM0]
      rw [e, e])
  · exact isoR_conj _ rbeeM1 rbeeM1_ortho _ z (fun w => by
      have e : ∀ u : Space, matL rbeeM1 u = -u := fun u => by ext i; fin_cases i <;> simp [matL_apply, rbeeM1]
      rw [e, e, map_neg])

theorem rbeeC_det {L : ℝ} (hL : L ≠ 0) : rdet !₂[0, -1, 2 * L] !₂[1, 1, 2 * L] !₂[-1, 0, 2 * L] ≠ 0 := by
  have : rdet !₂[0, -1, 2 * L] !₂[1, 1, 2 * L] !₂[-1, 0, 2 * L] = 6 * L := by simp [rdet]; ring
  rw [this]; exact mul_ne_zero (by norm_num) hL

set_option maxHeartbeats 8000000 in
/-- the reduced cell is the image of `rbee` by `(x, y, z) ↦ (y - z, y - x, 2 L (x + y + z))` -/
theorem reducedBee_eq {L : ℝ} (hL : L ≠ 0) : goldberg12VI0 L = colE _ _ _ (rbeeC_det hL) '' rbee := by
  rw [rbee, colE_hull, goldberg12VI0]
  congr 1
  simp only [rbeePts, reducedBeePts, Dodecahedra.pt, image_insert_eq, image_singleton, colE_apply]
  apply Set.Subset.antisymm
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> bpick
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> bpick

/-- **12-VI-0: every reduced double bee-cell (`L ≠ 0`) and every invertible linear image of it fills space** -/
theorem goldberg12VI0_image {L : ℝ} (hL : L ≠ 0) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' goldberg12VI0 L) := by
  rw [reducedBee_eq hL, image_image]
  exact rbee_image ((colE _ _ _ (rbeeC_det hL)).trans A)

theorem goldberg12VI0_fillsSpace {L : ℝ} (hL : L ≠ 0) : FillsSpace (goldberg12VI0 L) := by
  simpa using goldberg12VI0_image hL (ContinuousLinearEquiv.refl ℝ Space)

end P7Bee

end GoldbergRevisited
