module

public import GoldbergRevisited.P7XMedCut

@[expose] public section

/-!
# 12-X and 12-X-0 on the median (Part VII): the union tiles space, in the frame of the statements

* `mx_group_eq`: the six motions `hex6 k` of the piece in its prism, applied to the four pieces `quadMots j` of the union,
  give pieces of the mirrored-layer tiling (`P7XMedTile.lean`): `hex6 k ∘ quadMots j = τ ∘ quadMots j ∘ hex6 (mxPi k j)`, with
  `τ` the lattice translation `mxDel k j`; for each `j` the map `k ↦ mxPi k j` is a permutation. So the 24 pieces of the box
  fall into six groups of four, each group a copy `hex6 k '' mxK` of the union, and the union tiles space
  (`mxK_isTiling`; `isTiling_of_groups`, `P7XMedGen.lean`). The table is from `studies/2026-12-27-goldberg-part7-dodecahedra`
  (exact arithmetic in `ℚ(√3)`); Lean checks every entry.
* The frame of the statements: the stretch `z6E d` along the axis and the raise by `L` carry `mxK f ((L - d)/d)` onto
  `goldberg12X (1 - 2 f) f L d` (`mx_stmt`), the inner point `P = (f, 1 - 2f, f)` on the median from `E₂`, and Part IV's
  piece onto `pinTri f (L - d) d`.
-/

namespace GoldbergRevisited

open Set MeasureTheory Dodecahedra

section P7XMedFill

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

variable {f g : ℝ}

/-- the hexad index of the member `j` of the group `k` -/
def mxPi : Fin 6 → Fin 4 → Fin 6 :=
  ![![0, 0, 0, 0], ![1, 1, 2, 2], ![2, 2, 1, 1], ![3, 3, 5, 5], ![4, 4, 4, 4], ![5, 5, 3, 3]]

/-- the lattice translation of the member `j` of the group `k` -/
def mxDel : Fin 6 → Fin 4 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 1, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![-1, 0, 0], ![-1, 0, 0]],
    ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1]],
    ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0], ![0, 0, 1]],
    ![![0, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![-1, 0, 1]]]

theorem mxPi_inj : ∀ j k k', mxPi k j = mxPi k' j → k = k' := by decide
theorem mxPi_surj : ∀ j p, ∃ k, mxPi k j = p := by decide

set_option maxHeartbeats 16000000 in
/-- **the grouping table**: `hex6 k ∘ quadMots j = τ_(mxDel k j) ∘ quadMots j ∘ hex6 (mxPi k j)` -/
theorem mx_group_eq (k : Fin 6) (j : Fin 4) (z : Space) :
    hex6 k (quadMots (mxS1 g) mxS2 j z) =
      latR (mxB g) (mxDel k j) + quadMots (mxS1 g) mxS2 j (hex6 (mxPi k j) z) := by
  fin_cases k <;> fin_cases j <;> ext c <;> fin_cases c <;>
    simp [hex6, mxPi, mxDel, quadMots, tr0_apply, tr1_apply, tr2_apply, tr3_apply, tr4_apply, tr5_apply, mxS1_apply,
      mxS2_apply, latR_mxB] <;> mxr

theorem latR_add' (b : Fin 3 → Space) (x y : Fin 3 → ℤ) : latR b (x + y) = latR b x + latR b y := by
  simp only [latR, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

/-- the grouping map: the member `j` of the group `(k, x)` is the piece `((j, mxPi k j), x + mxDel k j)` -/
def mxE (p : (Fin 6 × (Fin 3 → ℤ)) × Fin 4) : (Fin 4 × Fin 6) × (Fin 3 → ℤ) :=
  ((p.2, mxPi p.1.1 p.2), p.1.2 + mxDel p.1.1 p.2)

theorem mxE_bijective : Function.Bijective mxE := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨k, x⟩, j⟩ ⟨⟨k', x'⟩, j'⟩ h
    simp only [mxE, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h2⟩, h3⟩ := h
    have hk := mxPi_inj j k k' h2
    subst hk
    have : x = x' := by simpa using h3
    rw [this]
  · rintro ⟨⟨j, p⟩, y⟩
    obtain ⟨k, hk⟩ := mxPi_surj j p
    exact ⟨((k, y - mxDel k j), j), by simp [mxE, hk]⟩

theorem pin3_sub_mxK (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) : pin3 f g ⊆ mxK f g := by
  rw [(mx_union hf0 hf1 hg).1]
  refine subset_iUnion_of_subset 0 ?_
  intro z hz
  exact ⟨z, hz, rfl⟩

theorem mxK_body (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) : IsConvexBody (mxK f g) := by
  refine ⟨(Set.finite_range _).isCompact_convexHull (𝕜 := ℝ), convex_convexHull ℝ _, ?_⟩
  obtain ⟨⟨_, _, hint⟩, _⟩ := mx_isTiling hf0.le (by linarith : 0 ≤ 1 - 2 * f) hg
  exact hint.mono (interior_mono (pin3_sub_mxK hf0 hf1 hg))

/-- **the union of four pieces tiles space** (height 1): the six copies `hex6 k '' mxK` and their lattice translates -/
theorem mxK_isTiling (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) :
    IsTiling (mxK f g) (fun p : Fin 6 × (Fin 3 → ℤ) =>
      (hex6 p.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR (mxB g) p.2))) := by
  refine isTiling_of_groups mxE mxE_bijective 0 (mxK_body hf0 hf1 hg) ?_
    (mx_isTiling hf0.le (by linarith : 0 ≤ 1 - 2 * f) hg)
  rintro ⟨k, x⟩
  rw [(mx_union hf0 hf1 hg).1, image_iUnion]
  refine iUnion_congr fun j => ?_
  rw [image_image]
  refine image_congr fun z _ => ?_
  simp only [mxE, mxG, AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.coe_constVAdd,
    vadd_eq_add, mx_group_eq, latR_add']
  abel

/-! ### The frame of the statements -/

/-- the fourteen corners of `goldberg12X b c L d`, in the order of `type3Pts` -/
noncomputable def t3V (b c L d : ℝ) : Fin 14 → Space :=
  ![triPt 0 0 L, triPt 1 0 L, triPt 0 1 L, triPt 0 0 (-L), triPt 1 0 (-L), triPt 0 1 (-L),
    triPt (b + c) (-c) (L - d), triPt (1 - c) (1 - b) (L - d), triPt (-b) (c + b) (L - d),
    triPt (b + c) (-c) (-(L - d)), triPt (1 - c) (1 - b) (-(L - d)), triPt (-b) (c + b) (-(L - d)),
    triPt b c (L + d), triPt b c (-(L + d))]

theorem t3V_range (b c L d : ℝ) : Set.range (t3V b c L d) = type3Pts b c L d := by
  simp only [t3V, type3Pts, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]

theorem range_eq_of_match {n m : ℕ} (A : Fin n → Space) (B : Fin m → Space) (h1 : ∀ i, ∃ j, A i = B j)
    (h2 : ∀ j, ∃ i, A i = B j) : Set.range A = Set.range B := by
  ext v; constructor
  · rintro ⟨i, rfl⟩; obtain ⟨j, hj⟩ := h1 i; exact ⟨j, hj.symm⟩
  · rintro ⟨j, rfl⟩; obtain ⟨i, hi⟩ := h2 j; exact ⟨i, hi⟩

/-- the raise by `L` -/
noncomputable def mxRaise (L : ℝ) : Space ≃ᵃⁱ[ℝ] Space := AffineIsometryEquiv.constVAdd ℝ Space !₂[0, 0, L]

set_option maxHeartbeats 16000000 in
theorem mx_corners {L d : ℝ} (hd : 0 < d) :
    Set.range (fun i => mxRaise L (z6E hd (mxV f ((L - d) / d) i))) = Set.range (t3V (1 - 2 * f) f L d) := by
  have hd' := hd.ne'
  refine range_eq_of_match _ _ ?_ ?_
  · intro i; fin_cases i
    · exact ⟨0, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨1, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨2, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨6, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨8, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨7, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨12, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨3, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨4, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨5, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨9, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨11, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨10, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨13, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
  · intro j; fin_cases j
    · exact ⟨0, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨1, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨2, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨7, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨8, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨9, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨3, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨5, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨4, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨10, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨12, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨11, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨6, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩
    · exact ⟨13, by rw [mxRaise, constVAdd_apply', z6E_apply]; ext c; fin_cases c <;> simp [mxV, t3V, triPt, pt, nr, sq3] <;> field_simp <;> ring⟩

/-- **the frame of the statements**: the stretch and the raise carry `mxK` onto `goldberg12X (1 - 2f) f L d` -/
theorem mx_stmt {L d : ℝ} (hd : 0 < d) :
    mxRaise L '' (z6E hd '' mxK f ((L - d) / d)) = goldberg12X (1 - 2 * f) f L d := by
  rw [mxK, z6E_hull, image_hull, goldberg12X, ← t3V_range, ← mx_corners hd, image_image, ← Set.range_comp]
  rfl

theorem hex6_z6E {H : ℝ} (hH : 0 < H) (k : Fin 6) (z : Space) : hex6 k (z6E hH z) = z6E hH (hex6 k z) := by
  fin_cases k
  · exact tr0_z6E hH z
  · exact tr1_z6E hH z
  · exact tr2_z6E hH z
  · exact tr3_z6E hH z
  · exact tr4_z6E hH z
  · exact tr5_z6E hH z

/-- the mirror in the base plane, stretched -/
noncomputable def mzS1 (c : ℝ) : Space ≃ᵃⁱ[ℝ] Space := isoR mxM1 mxM1_ortho !₂[0, 0, c]

theorem mzS1_conj {H : ℝ} (hH : 0 < H) (z : Space) :
    mzS1 (H * (-2 - 2 * g)) (z6E hH z) = z6E hH (mxS1 g z) := by
  rw [mzS1, isoR_apply, z6E_apply, z6E_apply, mxS1_apply]
  ext c; fin_cases c <;> simp [matL_apply, mxM1] <;> ring

theorem mxS2_conj {H : ℝ} (hH : 0 < H) (z : Space) : mxS2 (z6E hH z) = z6E hH (mxS2 z) := by
  rw [mxS2_apply, z6E_apply, z6E_apply, mxS2_apply]
  ext c; fin_cases c <;> simp

/-- **12-X (`d < L`) and 12-X-0 (`d = L`) with the inner point on the median: the union of four pieces** -/
theorem goldberg12X_median_union {f L d : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hd : 0 < d) (hdL : d ≤ L) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space, goldberg12X (1 - 2 * f) f L d = ⋃ i, g i '' pinTri f (L - d) d ∧
      Pairwise fun i j => Disjoint (interior (g i '' pinTri f (L - d) d)) (interior (g j '' pinTri f (L - d) d)) := by
  have hg : 0 ≤ (L - d) / d := div_nonneg (by linarith) hd.le
  obtain ⟨hU, hD⟩ := mx_union hf0 hf1 hg
  have hP : z6E hd '' pin3 f ((L - d) / d) = (AffineIsometryEquiv.refl ℝ Space) '' pinTri f (L - d) d := by
    rw [pin3H_eq hd, pinTri_eq_pin3H, AffineIsometryEquiv.coe_refl, image_id]
  obtain ⟨hU', hD'⟩ := union_transfer (z6E hd) (quadMots (mxS1 ((L - d) / d)) mxS2)
    (quadMots (mzS1 (d * (-2 - 2 * ((L - d) / d)))) mxS2) (AffineIsometryEquiv.refl ℝ Space) hU hD
    (quad_conj _ _ _ _ _ (mzS1_conj hd) (mxS2_conj hd)) hP
  refine ⟨fun i => ((AffineIsometryEquiv.refl ℝ Space).trans
    (quadMots (mzS1 (d * (-2 - 2 * ((L - d) / d)))) mxS2 i)).trans (mxRaise L), ?_, ?_⟩
  · rw [← mx_stmt hd, hU', image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [AffineIsometryEquiv.coe_trans (e₁ := (AffineIsometryEquiv.refl ℝ Space).trans _), image_comp]
  · intro i j hij
    have e : ∀ (F : Space ≃ᵃⁱ[ℝ] Space) (X : Set Space),
        interior (⇑(F.trans (mxRaise L)) '' X) = mxRaise L '' interior (F '' X) := fun F X => by
      rw [AffineIsometryEquiv.coe_trans, image_comp]; exact interior_isometry_image _ _
    rw [e, e]
    exact (Set.disjoint_image_iff (mxRaise L).injective).2 (hD' hij)

/-- **12-X (`d < L`) and 12-X-0 (`d = L`) with the inner point on the median fill space** -/
theorem goldberg12X_median_fillsSpace {f L d : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hd : 0 < d) (hdL : d ≤ L) :
    FillsSpace (goldberg12X (1 - 2 * f) f L d) := by
  have hg : 0 ≤ (L - d) / d := div_nonneg (by linarith) hd.le
  rw [← mx_stmt hd]
  refine fillsSpace_image _ ⟨_, fun p : Fin 6 × (Fin 3 → ℤ) => (hex6 p.1).trans
      (AffineIsometryEquiv.constVAdd ℝ Space (z6E hd (latR (mxB ((L - d) / d)) p.2))),
    tiles_map (z6E hd) ?_ (mxK_isTiling hf0 hf1 hg)⟩
  rintro ⟨k, x⟩ z
  simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add,
    map_add, hex6_z6E hd]

end P7XMedFill

end GoldbergRevisited
