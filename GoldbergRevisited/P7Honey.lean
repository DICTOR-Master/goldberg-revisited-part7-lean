module

public import GoldbergRevisited.P7Zono
public import GoldbergRevisited.P7Halves
public import GoldbergRevisited.P4Cell12aFam
public import GoldbergRevisited.P4Trap12VFam

@[expose] public section

/-!
# Goldberg's honeycomb cells 12-II, 12-III, 12-VII (and -0 forms) and 12-V (Part VII)

M. Goldberg, "On the dodecahedral space-fillers", Geom. Dedicata 10 (1981) 79-89.

* `goldberg12Honey_eqCaps_image`: the honeycomb cell over any parallelogram `±u ± v`, centred caps of equal rise `r > 0`, any
  half-height `H ≥ 0` (so 12-II, 12-III, 12-VII with equal caps and their -0 forms) is the image of the library's rectangular
  cell `cell12 1 1 r r H` by the plan map `(x, y, z) ↦ (x u + y v, z)`; `cell12` tiles by translations alone
  (`cell12_isTiling`), so every invertible linear image of the cell fills space.
* `goldberg12Honey_fillsSpace`: centred caps of different rises `rt, rb > 0`, `H > 0`: the image of the Part IV family member
  `c12fPrism` (unequal caps) by an affine map. Its tiling uses the identity and a half-turn about a horizontal line; the
  half-turn composed with the mirror `x ↦ -x` of the prism is a point reflection, which commutes with every linear map, so the
  same tiles are reached by motions that do (`p7_c12f_image`).
* `goldberg12Honey_centralHalf`, `p7_cell12_centralHalf`: every half by a plane through the centre of a centred equal-caps
  honeycomb cell, and of every library cell `cell12 a b u w L`, fills space (the point reflection keeps the cell).
* `goldberg12V_fillsSpace`: the trapezoidal honeycomb cell, every member with equal caps (`1 < c < 2`, `T, k > 0`) and every
  plan scale `a > 0`: the image of the Part IV family member `trfPrism c (2 T / k)` by `(x, y, z) ↦ (a x, a y, k z)`.
-/

namespace GoldbergRevisited

open Set Dodecahedra

section P7Honey

/-- picks the listed point equal to the goal's point -/
macro "hpick" : tactic => `(tactic| (
  repeat (first | (left; ext c; fin_cases c <;> simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1) | right)
  all_goals (ext c; fin_cases c <;> simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)))

theorem refl_img (S : Set Space) : (LinearEquiv.refl ℝ Space) '' S = S := by ext; simp

/-- a tiling depends only on its tiles -/
theorem isTiling_of_images {ι : Type} {P : Set Space} {g g' : ι → Space ≃ᵃⁱ[ℝ] Space} (h : ∀ i, g' i '' P = g i '' P)
    (hP : IsTiling P g) : IsTiling P g' := by
  simp only [IsTiling, h]; exact hP

/-! ## equal caps: images of `cell12` -/

theorem honeyPlan_det {u₀ u₁ v₀ v₁ : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) : rdet !₂[u₀, u₁, 0] !₂[v₀, v₁, 0] !₂[0, 0, 1] ≠ 0 := by
  simp [rdet]; intro h'; apply h; linarith

theorem cell12_image {a b u w L : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L)
    (A : Space ≃L[ℝ] Space) : FillsSpace (A '' cell12 a b u w L) :=
  fillsSpace_image_of_conj (fun _ => AffineIsometryEquiv.refl ℝ Space) (fun _ => AffineIsometryEquiv.refl ℝ Space)
    (c12B a b u w L) A (cell12_isTiling ha hb hu hw hL) (fun _ _ => rfl)

set_option maxHeartbeats 8000000 in
theorem honey_eq_cell12 {u₀ u₁ v₀ v₁ : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (H r : ℝ) :
    goldberg12Honey u₀ u₁ v₀ v₁ H r r 0 0 0 0 = colE _ _ _ (honeyPlan_det h) '' cell12 1 1 r r H := by
  rw [cell12, colE_hull, goldberg12Honey]
  congr 1
  simp only [c12Pts, honeyPts, planPt, Dodecahedra.pt, image_insert_eq, image_singleton, colE_apply]
  apply Set.Subset.antisymm
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> hpick
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> hpick

/-- **12-II, 12-III, 12-VII with centred equal caps, and their -0 forms (`H = 0`): every such honeycomb cell over a
parallelogram, and every invertible linear image of it, fills space** -/
theorem goldberg12Honey_eqCaps_image {u₀ u₁ v₀ v₁ H r : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 ≤ H) (hr : 0 < r)
    (A : Space ≃L[ℝ] Space) : FillsSpace (A '' goldberg12Honey u₀ u₁ v₀ v₁ H r r 0 0 0 0) := by
  rw [honey_eq_cell12 h, image_image]
  exact cell12_image one_pos one_pos hr hr hH ((colE _ _ _ (honeyPlan_det h)).trans A)

theorem goldberg12Honey_eqCaps_fillsSpace {u₀ u₁ v₀ v₁ H r : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 ≤ H) (hr : 0 < r) :
    FillsSpace (goldberg12Honey u₀ u₁ v₀ v₁ H r r 0 0 0 0) := by
  simpa using goldberg12Honey_eqCaps_image h hH hr (ContinuousLinearEquiv.refl ℝ Space)

/-! ## central halves -/

set_option maxHeartbeats 8000000 in
theorem neg_honey {u₀ u₁ v₀ v₁ H r : ℝ} :
    isoR p4XVIIIm5 p4XVIIIm5_ortho 0 '' goldberg12Honey u₀ u₁ v₀ v₁ H r r 0 0 0 0 ⊆ goldberg12Honey u₀ u₁ v₀ v₁ H r r 0 0 0 0 := by
  rw [goldberg12Honey, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  rw [p7Neg_apply]
  simp only [honeyPts, planPt, Dodecahedra.pt, mem_insert_iff, mem_singleton_iff] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    hpick

set_option maxHeartbeats 8000000 in
theorem neg_cell12 {a b u w L : ℝ} :
    isoR p4XVIIIm5 p4XVIIIm5_ortho 0 '' cell12 a b u w L ⊆ cell12 a b u w L := by
  rw [cell12, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  rw [p7Neg_apply]
  simp only [c12Pts, mem_insert_iff, mem_singleton_iff] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    hpick

/-- every half of a centrally symmetric space-filler by a plane through its centre fills space -/
theorem p7_half_of_neg {Q : Set Space} (hQ : FillsSpace Q) (hQc : IsCompact Q) (hQv : Convex ℝ Q)
    (hs : isoR p4XVIIIm5 p4XVIIIm5_ortho 0 '' Q ⊆ Q) {n : Space} (hn : n ≠ 0) : FillsSpace (Q ∩ {z | inner ℝ n z ≤ 0}) :=
  fillsSpace_half hQ hQc hQv (isoR p4XVIIIm5 p4XVIIIm5_ortho 0) (image_eq_of_invol p7Neg_invol hs) p7Neg_invol hn 0
    (fun z => by rw [p7Neg_apply, inner_neg_right]; ring)

/-- **every half of every rectangular honeycomb cell `cell12 a b u w L` (12-II, 12-II-0) by a plane through its centre fills
space** -/
theorem p7_cell12_centralHalf {a b u w L : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L)
    {n : Space} (hn : n ≠ 0) : FillsSpace (cell12 a b u w L ∩ {z | inner ℝ n z ≤ 0}) :=
  p7_half_of_neg (cell12_fillsSpace ha hb hu hw hL) (isCompact_cell12 a b u w L) (convex_cell12 a b u w L) neg_cell12 hn

/-- **every half of a centred equal-caps honeycomb cell over a parallelogram by a plane through its centre fills space** -/
theorem goldberg12Honey_centralHalf {u₀ u₁ v₀ v₁ H r : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 ≤ H) (hr : 0 < r)
    {n : Space} (hn : n ≠ 0) : FillsSpace (goldberg12Honey u₀ u₁ v₀ v₁ H r r 0 0 0 0 ∩ {z | inner ℝ n z ≤ 0}) :=
  p7_half_of_neg (goldberg12Honey_eqCaps_fillsSpace h hH hr)
    (by unfold goldberg12Honey honeyPts; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _)
    neg_honey hn

/-! ## unequal caps: images of `c12fPrism` -/

/-- the half-turn of the `c12f` tiling composed with the mirror `x ↦ -x`: a point reflection -/
noncomputable def c12fP (p2 q2 : ℝ) : Space ≃ᵃⁱ[ℝ] Space := isoR negI negI_ortho !₂[1, 1, 2 + q2 + p2]

theorem c12fP_eq (p1 q1 p2 q2 : ℝ) (z : Space) : c12fP p2 q2 z = c12fR1 p1 q1 p2 q2 (c12fSX z) := by
  rw [c12fSX_apply]; ext i; fin_cases i <;> simp [c12fP, c12fR1, isoR_coord, negI, c12fRM1] <;> ring

theorem p7_c12f_isTiling {p1 q1 p2 q2 : ℝ} (h1 : 0 < p1) (h2 : 0 < q1) (h3 : 0 < p2) (h4 : 0 < q2) :
    IsTiling ((LinearEquiv.refl ℝ Space) '' c12fPrism p1 q1 p2 q2) (fun ix : Fin 2 × (Fin 3 → ℤ) =>
      ((![c12fR0 p1 q1 p2 q2, c12fP p2 q2] : Fin 2 → Space ≃ᵃⁱ[ℝ] Space) ix.1).trans
        (AffineIsometryEquiv.constVAdd ℝ Space (latR (fun i => (LinearEquiv.refl ℝ Space) (c12fB p1 q1 p2 q2 i)) ix.2))) := by
  refine isTiling_of_images ?_ (c12f_isTiling p1 q1 p2 q2 h1 h2 h3 h4)
  rintro ⟨k, x⟩
  fin_cases k
  · rfl
  · show ((c12fP p2 q2).trans _) '' _ = ((c12fR1 p1 q1 p2 q2).trans _) '' _
    rw [refl_img]
    simp only [AffineIsometryEquiv.coe_trans]
    rw [image_comp, image_comp]
    congr 1
    have hS : c12fSX '' c12fPrism p1 q1 p2 q2 = c12fPrism p1 q1 p2 q2 :=
      image_eq_of_invol c12fSX_invol (c12fSX_sub p1 q1 p2 q2)
    conv_rhs => rw [← hS]
    rw [image_image]
    congr 1
    funext z
    exact c12fP_eq p1 q1 p2 q2 z

/-- every invertible linear image of every member of the unequal-caps family `c12fPrism` fills space -/
theorem p7_c12f_image {p1 q1 p2 q2 : ℝ} (h1 : 0 < p1) (h2 : 0 < q1) (h3 : 0 < p2) (h4 : 0 < q2) (A : Space ≃L[ℝ] Space) :
    FillsSpace (A '' ((LinearEquiv.refl ℝ Space) '' c12fPrism p1 q1 p2 q2)) := by
  refine fillsSpace_image_of_conj ![c12fR0 p1 q1 p2 q2, c12fP p2 q2]
    ![isoR c12fRM0 c12fRM0_ortho (A (c12fR0 p1 q1 p2 q2 0)), isoR negI negI_ortho (A (c12fP p2 q2 0))]
    (fun i => (LinearEquiv.refl ℝ Space) (c12fB p1 q1 p2 q2 i)) A (p7_c12f_isTiling h1 h2 h3 h4) ?_
  intro k z
  fin_cases k
  · exact isoR_conj _ c12fRM0 c12fRM0_ortho _ z (fun w => by
      have e : ∀ u : Space, matL c12fRM0 u = u := fun u => by ext i; fin_cases i <;> simp [matL_apply, c12fRM0]
      rw [e, e])
  · exact isoR_conj _ negI negI_ortho _ z (fun w => by
      have e : ∀ u : Space, matL negI u = -u := fun u => by ext i; fin_cases i <;> simp [matL_apply, negI]
      rw [e, e, map_neg])

theorem honeyF_det {u₀ u₁ v₀ v₁ H : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 < H) :
    rdet !₂[u₀, u₁, 0] !₂[v₀, v₁, 0] !₂[0, 0, 2 * H] ≠ 0 := by
  have : rdet !₂[u₀, u₁, 0] !₂[v₀, v₁, 0] !₂[0, 0, 2 * H] = 2 * H * (u₀ * v₁ - u₁ * v₀) := by simp [rdet]; ring
  rw [this]; exact mul_ne_zero (by positivity) h

set_option maxHeartbeats 8000000 in
theorem honey_eq_c12f {u₀ u₁ v₀ v₁ H : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 < H) (pt pb : ℝ) :
    goldberg12Honey u₀ u₁ v₀ v₁ H (2 * H * pt) (2 * H * pb) 0 0 0 0 =
      AffineIsometryEquiv.constVAdd ℝ Space (!₂[0, 0, -H] : Space) ''
        (colE _ _ _ (honeyF_det h hH) '' ((LinearEquiv.refl ℝ Space) '' c12fPrism pb pb pt pt)) := by
  rw [refl_img, c12fPrism, colE_hull, image_hull, goldberg12Honey]
  congr 1
  simp only [c12fPts, honeyPts, planPt, Dodecahedra.pt, image_insert_eq, image_singleton, colE_apply,
    AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]
  apply Set.Subset.antisymm
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> hpick
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> hpick

/-- **12-II, 12-III, 12-VII with centred caps of any rises `rt, rb > 0` (`H > 0`): every such honeycomb cell over a
parallelogram fills space** -/
theorem goldberg12Honey_fillsSpace {u₀ u₁ v₀ v₁ H rt rb : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 < H) (ht : 0 < rt)
    (hb : 0 < rb) : FillsSpace (goldberg12Honey u₀ u₁ v₀ v₁ H rt rb 0 0 0 0) := by
  have e1 : rt = 2 * H * (rt / (2 * H)) := by field_simp
  have e2 : rb = 2 * H * (rb / (2 * H)) := by field_simp
  rw [e1, e2, honey_eq_c12f h hH]
  have p1 : 0 < rt / (2 * H) := by positivity
  have p2 : 0 < rb / (2 * H) := by positivity
  exact fillsSpace_image _ (p7_c12f_image p2 p2 p1 p1 _)

/-! ## 12-V: the trapezoidal honeycomb cell -/

set_option maxHeartbeats 8000000 in
theorem trap_eq {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) (c L : ℝ) :
    goldberg12V a c (k * L / 2) k = dE ha hk '' ((LinearEquiv.refl ℝ Space) '' trfPrism c L) := by
  rw [refl_img, trfPrism, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, goldberg12V]
  congr 1
  simp only [trfPts, Dodecahedra.trapPts, Dodecahedra.pt, Dodecahedra.nr, Nat.cast_ofNat, image_insert_eq, image_singleton, LinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_toLinearEquiv, dE_apply]
  apply Set.Subset.antisymm
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> hpick
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> hpick

/-- **12-V: every trapezoidal honeycomb cell with equal caps (`1 < c < 2`, `T > 0`, `k > 0`, plan scale `a ≠ 0`) fills
space** -/
theorem goldberg12V_fillsSpace {a c T k : ℝ} (ha : a ≠ 0) (hc1 : 1 < c) (hc2 : c < 2) (hT : 0 < T) (hk : 0 < k) :
    FillsSpace (goldberg12V a c T k) := by
  have e : T = k * (2 * T / k) / 2 := by field_simp
  rw [e, trap_eq ha hk.ne']
  exact trf_image c (2 * T / k) hc1 hc2 (by positivity) ha hk.ne'

end P7Honey

end GoldbergRevisited
