module

public import GoldbergRevisited.Statement7
public import GoldbergRevisited.P4TruncOct
public import GoldbergRevisited.P4Cell16
public import GoldbergRevisited.HeptaHalf
public import GoldbergRevisited.HeptaHex

@[expose] public section

/-!
# Goldberg's 12-VIII and 12-IX (Part VII): a half of the truncated octahedron, a third of 16-I

M. Goldberg, "On the dodecahedral space-fillers", Geom. Dedicata 10 (1981) 79-89.

* 12-VIII: the truncated octahedron is centrally symmetric, so every half cut off by a plane through its centre fills space
  (`fillsSpace_half` with the point reflection). Goldberg's 12-VIII is the half by a plane through the 4-fold axis with normal
  `(-t, 1, 0)`, `0 < t < 1/2` (`p7_viii.py`); the theorem holds for every `t`.
* 12-IX: 16-I is kept by the turns about its 3-fold axis `(1, 1, 1)` (the cyclic permutations of the coordinates), so the wedge
  between two half-planes from the axis at 120 degrees cuts a third that fills space (`fillsSpace_inter_of_cover`). Goldberg's
  12-IX is the wedge through `d = (1 + t, t - 1, -2 t)` (`p7_ix.py`, open ranges around `t = 1/6`, `t = 2/3` and `t < -1`); the
  theorem holds for every `t`.
-/

namespace GoldbergRevisited

open Set

section P7Halves

/-! ## 12-VIII -/

theorem p7Neg_apply (z : Space) : isoR p4XVIIIm5 p4XVIIIm5_ortho 0 z = -z := by
  rw [p4XVIIIm5_apply]; ext i; fin_cases i <;> simp

theorem p7Neg_invol (z : Space) : isoR p4XVIIIm5 p4XVIIIm5_ortho 0 (isoR p4XVIIIm5 p4XVIIIm5_ortho 0 z) = z := by
  simp [p7Neg_apply]

theorem isCompact_truncOct7 : IsCompact truncOct := by
  rw [truncOct, toPts]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

/-- every half of the truncated octahedron by a plane through its centre fills space -/
theorem p7_toHalf {n : Space} (hn : n ≠ 0) : FillsSpace (truncOct ∩ {z | inner ℝ n z ≤ 0}) :=
  fillsSpace_half truncOct_fillsSpace isCompact_truncOct7 (convex_convexHull ℝ _) (isoR p4XVIIIm5 p4XVIIIm5_ortho 0)
    (image_eq_of_invol p7Neg_invol p4XVIIIm5_sub) p7Neg_invol hn 0
    (fun z => by rw [p7Neg_apply, inner_neg_right]; ring)

/-- **12-VIII: the half of the truncated octahedron by the plane through the 4-fold axis with normal `(-t, 1, 0)` fills
space**, for every `t` (Goldberg's row: `0 < t < 1/2`) -/
theorem goldberg12VIII_fillsSpace (t : ℝ) : FillsSpace (Dodecahedra.goldberg12VIII t) := by
  have hn : (!₂[t, -1, 0] : Space) ≠ 0 := ne_zero_of_coord 1 (by simp)
  have e : Dodecahedra.goldberg12VIII t = truncOct ∩ {z | inner ℝ (!₂[t, -1, 0] : Space) z ≤ 0} := by
    ext z
    simp only [Dodecahedra.goldberg12VIII, mem_inter_iff, mem_setOf_eq, inner3]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨h0, by linarith⟩
    · rintro ⟨h0, h1⟩; exact ⟨h0, by linarith⟩
  rw [e]
  exact p7_toHalf hn

/-! ## 12-IX -/

/-- the cyclic permutations of the coordinates (turns about the 3-fold axis `(1, 1, 1)`) -/
def p7RM : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]]
theorem p7RM_ortho (j : Fin 3) : OrthoR (p7RM j) := by
  fin_cases j <;> simp [OrthoR, p7RM]
noncomputable def p7R (j : Fin 3) : Space ≃ᵃⁱ[ℝ] Space := isoR (p7RM j) (p7RM_ortho j) 0
theorem p7R0 (z : Space) : p7R 0 z = !₂[z 0, z 1, z 2] := by ext i; fin_cases i <;> simp [p7R, isoR_coord, p7RM]
theorem p7R1 (z : Space) : p7R 1 z = !₂[z 2, z 0, z 1] := by ext i; fin_cases i <;> simp [p7R, isoR_coord, p7RM]
theorem p7R2 (z : Space) : p7R 2 z = !₂[z 1, z 2, z 0] := by ext i; fin_cases i <;> simp [p7R, isoR_coord, p7RM]

set_option maxHeartbeats 8000000 in
theorem p7R_cell16 (j : Fin 3) : p7R j '' cell16 ⊆ cell16 := by
  rw [cell16, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [cell16Pts, mem_insert_iff, mem_singleton_iff] at hv
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p7R0, p7R1, p7R2] <;>
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [cell16Pts] <;> norm_num

/-- the wedge `0 ≤ ⟪N, z⟫`, `⟪turn N, z⟫ ≤ 0` (`N = (a, b, c)`, turn `N = (b, c, a)`) -/
def p7cone (a b c : ℝ) : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[a, b, c] : Space) z} ∩ {z | inner ℝ (!₂[b, c, a] : Space) z ≤ 0}

theorem isClosed_p7cone (a b c : ℝ) : IsClosed (p7cone a b c) :=
  (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)

theorem convex_p7cone (a b c : ℝ) : Convex ℝ (p7cone a b c) :=
  (convex_halfSpace_ge (isLinearMap_inner _) 0).inter (convex_halfSpace_le (isLinearMap_inner _) 0)

theorem p7_cover {Q : Set Space} (hR : ∀ j, p7R j '' Q ⊆ Q) {a b c : ℝ} (hs : a + b + c = 0) :
    ∀ z ∈ Q, ∃ j, ∃ x ∈ Q ∩ p7cone a b c, p7R j x = z := by
  intro z hz
  set s0 := a * z 0 + b * z 1 + c * z 2
  set s1 := b * z 0 + c * z 1 + a * z 2
  set s2 := c * z 0 + a * z 1 + b * z 2
  have hsum : s0 + s1 + s2 = 0 := by
    have : s0 + s1 + s2 = (a + b + c) * (z 0 + z 1 + z 2) := by simp only [s0, s1, s2]; ring
    rw [this, hs, zero_mul]
  have k0 : 0 ≤ s0 → s1 ≤ 0 → ∃ j, ∃ x ∈ Q ∩ p7cone a b c, p7R j x = z := fun h1 h2 =>
    ⟨0, p7R 0 z, ⟨hR 0 ⟨z, hz, rfl⟩, by simp only [p7cone, mem_inter_iff, mem_setOf_eq, p7R0, inner3]; simp; exact ⟨h1, h2⟩⟩,
      by rw [p7R0, p7R0]; ext i; fin_cases i <;> simp⟩
  have k1 : 0 ≤ s1 → s2 ≤ 0 → ∃ j, ∃ x ∈ Q ∩ p7cone a b c, p7R j x = z := fun h1 h2 =>
    ⟨2, p7R 1 z, ⟨hR 1 ⟨z, hz, rfl⟩, by
        simp only [p7cone, mem_inter_iff, mem_setOf_eq, p7R1, inner3]; simp; constructor <;> linarith⟩,
      by rw [p7R1, p7R2]; ext i; fin_cases i <;> simp⟩
  have k2 : 0 ≤ s2 → s0 ≤ 0 → ∃ j, ∃ x ∈ Q ∩ p7cone a b c, p7R j x = z := fun h1 h2 =>
    ⟨1, p7R 2 z, ⟨hR 2 ⟨z, hz, rfl⟩, by
        simp only [p7cone, mem_inter_iff, mem_setOf_eq, p7R2, inner3]; simp; constructor <;> linarith⟩,
      by rw [p7R2, p7R1]; ext i; fin_cases i <;> simp⟩
  rcases le_total 0 s0 with h0 | h0 <;> rcases le_total 0 s1 with h1 | h1 <;> rcases le_total 0 s2 with h2 | h2
  · exact k0 h0 (by linarith)
  · exact k1 h1 h2
  · exact k0 h0 h1
  · exact k0 h0 h1
  · exact k2 h2 h0
  · exact k1 h1 h2
  · exact k2 h2 h0
  · exact k0 (by linarith) h1

theorem p7_vec_ne {a b c : ℝ} (hs : a + b + c = 0) (hn : ¬ (a = 0 ∧ b = 0)) : (!₂[a, b, c] : Space) ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : Space => z 0) h; have h1 := congrArg (fun z : Space => z 1) h
  simp at h0 h1; exact hn ⟨h0, h1⟩

theorem p7_disj {a b c : ℝ} (hs : a + b + c = 0) (hn : ¬ (a = 0 ∧ b = 0)) :
    Pairwise fun j k => Disjoint (interior (p7R j '' p7cone a b c)) (interior (p7R k '' p7cone a b c)) := by
  have hn1 : ¬ (b = 0 ∧ c = 0) := fun h => hn ⟨by linarith [h.1, h.2], h.1⟩
  have hn2 : ¬ (c = 0 ∧ a = 0) := fun h => hn ⟨h.2, by linarith [h.1, h.2]⟩
  -- the piece `p7R 0`: `s0 ≥ 0 ≥ s1`; `p7R 2` (`z = p7R 2 x`, `x = p7R 1 z`): `s1 ≥ 0 ≥ s2`; `p7R 1`: `s2 ≥ 0 ≥ s0`
  have d02 : Disjoint (interior (p7R 0 '' p7cone a b c)) (interior (p7R 2 '' p7cone a b c)) := by
    refine disjoint_interior_of_sides (N := !₂[b, c, a]) (p7_vec_ne (by linarith) hn1) (c := 0) ?_ ?_
    · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩; simp only [mem_setOf_eq, inner3] at h1 h2; rw [p7R0, inner3]; simp at h1 h2 ⊢; linarith
    · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩; simp only [mem_setOf_eq, inner3] at h1 h2; rw [p7R2, inner3]; simp at h1 h2 ⊢; linarith
  have d10 : Disjoint (interior (p7R 1 '' p7cone a b c)) (interior (p7R 0 '' p7cone a b c)) := by
    refine disjoint_interior_of_sides (N := !₂[a, b, c]) (p7_vec_ne hs hn) (c := 0) ?_ ?_
    · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩; simp only [mem_setOf_eq, inner3] at h1 h2; rw [p7R1, inner3]; simp at h1 h2 ⊢; linarith
    · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩; simp only [mem_setOf_eq, inner3] at h1 h2; rw [p7R0, inner3]; simp at h1 h2 ⊢; linarith
  have d21 : Disjoint (interior (p7R 2 '' p7cone a b c)) (interior (p7R 1 '' p7cone a b c)) := by
    refine disjoint_interior_of_sides (N := !₂[c, a, b]) (p7_vec_ne (by linarith) hn2) (c := 0) ?_ ?_
    · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩; simp only [mem_setOf_eq, inner3] at h1 h2; rw [p7R2, inner3]; simp at h1 h2 ⊢; linarith
    · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩; simp only [mem_setOf_eq, inner3] at h1 h2; rw [p7R1, inner3]; simp at h1 h2 ⊢; linarith
  intro j k hjk
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact d10.symm
  · exact d02
  · exact d10
  · exact absurd rfl hjk
  · exact d21.symm
  · exact d02.symm
  · exact d21
  · exact absurd rfl hjk

/-- the third between two half-planes at 120 degrees from the axis `(1, 1, 1)` of a space-filler kept by the turns about
that axis fills space -/
theorem p7_third {Q : Set Space} (hQ : FillsSpace Q) (hQc : IsCompact Q) (hQv : Convex ℝ Q) (hR : ∀ j, p7R j '' Q ⊆ Q)
    {a b c : ℝ} (hs : a + b + c = 0) (hn : ¬ (a = 0 ∧ b = 0)) : FillsSpace (Q ∩ p7cone a b c) :=
  fillsSpace_inter_of_cover hQ hQc hQv (isClosed_p7cone a b c) (convex_p7cone a b c) p7R hR (p7_cover hR hs)
    (p7_disj hs hn)

theorem goldberg12IX_eq (t : ℝ) : Dodecahedra.goldberg12IX t =
    cell16 ∩ p7cone (3 * t - 1) (-(3 * t) - 1) 2 := by
  ext z
  simp only [Dodecahedra.goldberg12IX, Dodecahedra.nr, p7cone, mem_inter_iff, mem_setOf_eq, inner3]
  simp only [Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, by linarith⟩, by linarith⟩

/-- **12-IX: the third of 16-I between the half-planes from the 3-fold axis `(1, 1, 1)` through `d = (1 + t, t - 1, -2 t)`
and its turn fills space**, for every `t` (Goldberg's row: open ranges around `t = 1/6`, `t = 2/3` and `t < -1`) -/
theorem goldberg12IX_fillsSpace (t : ℝ) : FillsSpace (Dodecahedra.goldberg12IX t) := by
  rw [goldberg12IX_eq]
  exact p7_third cell16_fillsSpace isCompact_cell16 convex_cell16 p7R_cell16 (by ring)
    (fun h => by have := h.1; have := h.2; linarith)

end P7Halves

end GoldbergRevisited
