module

public import GoldbergRevisited.P7XFrame
public import GoldbergRevisited.P7XFace0
public import GoldbergRevisited.P7XCert0

@[expose] public section

/-!
# 12-X-0: the union of four Part IV pieces, its faces, and the tiling

`p7xT H` (`P7XFrame.lean`) carries the cube-frame union `x0K` onto `goldberg12X (1 / 2) (1 / 4) H H` (`x0_image`) and the cube-frame piece onto Part IV's
piece `pinTri (1 / 4) 0 H` raised by `H` (`x0_piece`). The mirrors and the tiling motions move with it (`conj_of_lin`, the orthogonal
matrices `p7xN…` in `ℚ(√3)`), so the union (`P7XCut0.lean`), the face data (`P7XFace0.lean`, `faceData_image`) and the
tiling (`P7XCert0.lean`, `tiles_map`) hold in the frame of the statements, for every height `H > 0`.
-/

namespace GoldbergRevisited

open Set MeasureTheory Dodecahedra

section P7X0

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 8000000 in
theorem x0_image {H : ℝ} (hH : H ≠ 0) : p7xT H hH '' x0K = goldberg12X (1 / 2) (1 / 4) H H := by
  rw [x0K, lin_image_hull, goldberg12X]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp only [type3Pts, mem_insert_iff, mem_singleton_iff]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)))))))))
    · exact Or.inl (by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp))
    · exact Or.inr (Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp))))
    · exact Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp))))))))))))))
  · intro hv
    simp only [type3Pts, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨7, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨9, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨8, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨1, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨3, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨2, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨5, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨6, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨4, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨5, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨6, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨4, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨10, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨0, by beta_reduce; rw [p7xT_apply]; ext c; fin_cases c <;> simp [x0V, triPt, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩

/-- the raise of the piece -/
noncomputable def x0S (H : ℝ) : Space ≃ᵃⁱ[ℝ] Space := AffineIsometryEquiv.constVAdd ℝ Space !₂[0, 0, H]

set_option maxHeartbeats 8000000 in
theorem x0_piece {H : ℝ} (hH : H ≠ 0) :
    p7xT H hH '' convexHull ℝ (Set.range x0P) = x0S H '' pinTri (1 / 4) 0 H := by
  rw [lin_image_hull, pinTri, image_hull, pinTriPts]
  simp only [image_insert_eq, image_singleton]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp only [mem_insert_iff, mem_singleton_iff]
    · exact Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp))))))))))
    · exact Or.inl (by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)))))))
    · exact Or.inr (Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp))))))
  · intro hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨0, by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨4, by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨5, by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨6, by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨3, by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨2, by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨0, by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩
    · exact ⟨1, by beta_reduce; rw [p7xT_apply, x0S, constVAdd_apply']; ext c; fin_cases c <;> simp [x0P, pt, nr, sq3] <;> first | ring1 | (ring_nf <;> simp)⟩

/-- the mirrors in the frame of the statements -/
noncomputable def x0m1 {H : ℝ} (hH : H ≠ 0) : Space ≃ᵃⁱ[ℝ] Space :=
  isoR p7xN6 p7xN6_ortho (p7xT H hH (toSp x0s1M.t + 0))
noncomputable def x0m2 {H : ℝ} (hH : H ≠ 0) : Space ≃ᵃⁱ[ℝ] Space :=
  isoR p7xN7 p7xN7_ortho (p7xT H hH (toSp x0s2M.t + 0))

theorem x0union {H : ℝ} (hH : H ≠ 0) :
    p7xT H hH '' x0K = ⋃ i, ((x0S H).trans (quadMots (x0m1 hH) (x0m2 hH) i)) '' pinTri (1 / 4) 0 H ∧
      Pairwise fun i j => Disjoint (interior (((x0S H).trans (quadMots (x0m1 hH) (x0m2 hH) i)) '' pinTri (1 / 4) 0 H))
        (interior (((x0S H).trans (quadMots (x0m1 hH) (x0m2 hH) j)) '' pinTri (1 / 4) 0 H)) :=
  union_transfer (p7xT H hH) (quadMots x0s1 x0s2) (quadMots (x0m1 hH) (x0m2 hH)) (x0S H) x0K_union.1 x0K_union.2
    (quad_conj _ _ _ _ _
      (fun z => conj_of_lin _ x0s1M x0s1M_ortho _ _ 0 (fun w => p7xN6_lin hH x0s1M rfl w) z)
      (fun z => conj_of_lin _ x0s2M x0s2M_ortho _ _ 0 (fun w => p7xN7_lin hH x0s2M rfl w) z))
    (x0_piece hH)

set_option maxHeartbeats 4000000 in
theorem x0Cert_piece : x0Cert.piece = x0K := by
  rw [Cert.piece, hullL, x0K]
  congr 1
  simp only [x0Cert, x0Corners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit, x0V, Matrix.range_cons,
    Matrix.range_empty, Set.union_empty, Set.singleton_union]
  norm_num

/-- the linear parts of the tiling motions in the frame of the statements -/
noncomputable def x0Nk : Fin x0Cert.m → Fin 3 → Fin 3 → ℝ := ![p7xN0, p7xN1, p7xN2, p7xN3, p7xN4, p7xN5]

theorem x0Nk_ortho : ∀ k, OrthoR (x0Nk k) := by
  intro k; fin_cases k
  exacts [p7xN0_ortho, p7xN1_ortho, p7xN2_ortho, p7xN3_ortho, p7xN4_ortho, p7xN5_ortho]

theorem x0Nk_lin {H : ℝ} (hH : H ≠ 0) : ∀ k z, matL (x0Nk k) (p7xT H hH z) = p7xT H hH ((x0Cert.mot k).linR z) := by
  intro k z; fin_cases k
  · exact p7xN0_lin hH _ rfl z
  · exact p7xN1_lin hH _ rfl z
  · exact p7xN2_lin hH _ rfl z
  · exact p7xN3_lin hH _ rfl z
  · exact p7xN4_lin hH _ rfl z
  · exact p7xN5_lin hH _ rfl z

theorem x0_conj {H : ℝ} (hH : H ≠ 0) (q : Fin x0Cert.m × (Fin 3 → ℤ)) (z : Space) :
    isoR (x0Nk q.1) (x0Nk_ortho q.1) (p7xT H hH (toSp (x0Cert.mot q.1).t + x0Cert.lat q.2)) (p7xT H hH z) =
      p7xT H hH (x0Cert.motion x0Cert_check q.1 q.2 z) :=
  conj_of_lin (p7xT H hH) (x0Cert.mot q.1) (Cert.ortho_of x0Cert_check q.1) (x0Nk q.1) (x0Nk_ortho q.1)
    (x0Cert.lat q.2) (x0Nk_lin hH q.1) z

theorem x0_fills {H : ℝ} (hH : H ≠ 0) : FillsSpace (p7xT H hH '' x0K) := by
  rw [← x0Cert_piece]
  exact ⟨_, _, tiles_map (p7xT H hH) (x0_conj hH) (Cert.tiles x0Cert_check)⟩

/-- **12-X-0** (Goldberg's reduced modified type-3 hexagonal prism, inner point `(1/4, 1/2, 1/4)`):
face data -/
theorem goldberg12X0_faces {H : ℝ} (hH : 0 < H) :
    Dodecahedra.FaceData (goldberg12X (1 / 2) (1 / 4) H H) 11 12 21 [(4, 6), (3, 6)] [(4, 9), (3, 2)] := by
  have h := faceData_image x0K_faces (p7xT H hH.ne')
  rw [x0_image hH.ne'] at h
  exact faceData_dod h

/-- **12-X-0 is the union of four congruent copies of Part IV's 7-XXIX**, with disjoint interiors -/
theorem goldberg12X0_union {H : ℝ} (hH : 0 < H) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space, (goldberg12X (1 / 2) (1 / 4) H H) = ⋃ i, g i '' (pinTri (1 / 4) 0 H) ∧
      Pairwise fun i j => Disjoint (interior (g i '' (pinTri (1 / 4) 0 H))) (interior (g j '' (pinTri (1 / 4) 0 H))) := by
  obtain ⟨h1, h2⟩ := x0union hH.ne'
  rw [x0_image hH.ne'] at h1
  exact ⟨_, h1, h2⟩

/-- **12-X-0 fills space** -/
theorem goldberg12X0_fillsSpace {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg12X (1 / 2) (1 / 4) H H) := by
  rw [← x0_image hH.ne']; exact x0_fills hH.ne'


end P7X0

end GoldbergRevisited
