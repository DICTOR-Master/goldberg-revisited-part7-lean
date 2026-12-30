module

public import GoldbergRevisited.P7XMedFill
public import GoldbergRevisited.P4FaceData

@[expose] public section

/-!
# 12-X (`0 < d < L`) on the median (Part VII): face data for every member

In the barycentric frame of the triangle (`E₁ = (0, 0)`, `E₂ = (1, 0)`, `E₃ = (0, 1)`, inner point `P = (1 - 2f, f)`, the
reflections `O₁₂ = (1 - f, -f)`, `O₂₃ = (1 - f, 2f)`, `O₃₁ = (2f - 1, 1 - f)`) every corner and every face plane is
polynomial in `f`, `L`, `d`: six lateral planes (the sides of the type-3 hexagon) and six kite planes (`P Eᵢ Oᵢⱼ Eⱼ`, top and
bottom). Each corner off a face is strictly inside it for `0 < f < 1/2`, `0 < d < L` (`linarith` with the products of
the bounds). The linear map `mxA` (`(u, v, z) ↦ (u + v/2, -√3 v/2, z)`) carries the solid onto the statement's
`goldberg12X (1 - 2f) f L d` (`faceData_image`, `P4FaceData.lean`).
-/

namespace GoldbergRevisited

open Set MeasureTheory Dodecahedra

section P7XMedFace1

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

theorem mxA_det : rdet !₂[1, 0, 0] !₂[1 / 2, -sq3 / 2, 0] !₂[0, 0, 1] ≠ 0 := by
  have : rdet !₂[1, 0, 0] !₂[1 / 2, -sq3 / 2, 0] !₂[0, 0, 1] = -sq3 / 2 := by simp [rdet]
  rw [this]; have := sq3_pos; intro h; linarith

/-- the barycentric frame to the frame of the statements: `(u, v, z) ↦ (u + v/2, -√3 v/2, z)` -/
noncomputable def mxA : Space ≃L[ℝ] Space := colE _ _ _ mxA_det

/-- two vectors with a non-zero `2 × 2` minor are linearly independent -/
theorem pair_indep (u v : Space) (i j : Fin 3) (h : u i * v j - u j * v i ≠ 0) : LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hi := congrArg (fun z : Space => z i) hst
  have hj := congrArg (fun z : Space => z j) hst
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi hj
  constructor
  · have e : s * (u i * v j - u j * v i) = 0 := by linear_combination v j * hi - v i * hj
    exact (mul_eq_zero.1 e).resolve_right h
  · have e : t * (u i * v j - u j * v i) = 0 := by linear_combination (-u j) * hi + u i * hj
    exact (mul_eq_zero.1 e).resolve_right h

/-- the fourteen corners of 12-X in the barycentric frame, in the order of `type3Pts` -/
noncomputable def wV (f L d : ℝ) : Fin 14 → Space :=
  ![!₂[0, 0, L], !₂[1, 0, L], !₂[0, 1, L], !₂[0, 0, -L], !₂[1, 0, -L], !₂[0, 1, -L],
    !₂[1 - f, -f, L - d], !₂[1 - f, 2 * f, L - d], !₂[2 * f - 1, 1 - f, L - d],
    !₂[1 - f, -f, -(L - d)], !₂[1 - f, 2 * f, -(L - d)], !₂[2 * f - 1, 1 - f, -(L - d)],
    !₂[1 - 2 * f, f, L + d], !₂[1 - 2 * f, f, -(L + d)]]

/-- the twelve face planes of 12-X (barycentric frame) -/
noncomputable def wN (f L d : ℝ) : Fin 12 → Space × ℝ :=
  ![(!₂[-f, -(1 - f), 0], 0), (!₂[1, -1, 0], 1), (!₂[2, 1, 0], 2), (!₂[1 - 2 * f, 1 - f, 0], 1 - f),
    (!₂[-f, 1 - 2 * f, 0], 1 - 2 * f), (!₂[-(1 - f), -(1 - 2 * f), 0], 0),
    (!₂[0, -d, f], f * L), (!₂[d, d, f], d + f * L), (!₂[-d, 0, 1 - 2 * f], (1 - 2 * f) * L),
    (!₂[0, -d, -f], f * L), (!₂[d, d, -f], d + f * L), (!₂[-d, 0, -(1 - 2 * f)], (1 - 2 * f) * L)]

/-- the incidences of corners and faces -/
def wI1 : Fin 14 → Fin 12 → Bool := ![
    
    ![true, false, false, false, false, true, true, false, true, false, false, false],
    ![false, true, true, false, false, false, true, true, false, false, false, false],
    ![false, false, false, true, true, false, false, true, true, false, false, false],
    ![true, false, false, false, false, true, false, false, false, true, false, true],
    ![false, true, true, false, false, false, false, false, false, true, true, false],
    ![false, false, false, true, true, false, false, false, false, false, true, true],
    ![true, true, false, false, false, false, true, false, false, false, false, false],
    ![false, false, true, true, false, false, false, true, false, false, false, false],
    ![false, false, false, false, true, true, false, false, true, false, false, false],
    ![true, true, false, false, false, false, false, false, false, true, false, false],
    ![false, false, true, true, false, false, false, false, false, false, true, false],
    ![false, false, false, false, true, true, false, false, false, false, false, true],
    ![false, false, false, false, false, false, true, true, true, false, false, false],
    ![false, false, false, false, false, false, false, false, false, true, true, true]]

set_option maxHeartbeats 40000000 in
theorem w1_key {f L d : ℝ} (hf0 : 0 < f) (hf1 : f < 1 / 2) (hd : 0 < d) (hdL : d < L) :
    ∀ i j, (wI1 i j = true ∧ inner ℝ (wN f L d j).1 (wV f L d i) = (wN f L d j).2) ∨
      (wI1 i j = false ∧ inner ℝ (wN f L d j).1 (wV f L d i) < (wN f L d j).2) := by
  have h12 : 0 < 1 - 2 * f := by linarith
  have h1f : 0 < 1 - f := by linarith
  have hLd : 0 < L - d := by linarith
  have hL : 0 < L := by linarith
  intro i j
  fin_cases i <;> fin_cases j <;> rw [inner3] <;>
    first
    | (refine Or.inl ⟨rfl, ?_⟩; simp [wV, wN]; done)
    | (refine Or.inl ⟨rfl, ?_⟩; simp [wV, wN]; ring)
    | (refine Or.inr ⟨rfl, ?_⟩; simp [wV, wN]; done)
    | (refine Or.inr ⟨rfl, ?_⟩; simp [wV, wN]; linarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])

set_option maxHeartbeats 40000000 in
theorem w1_faces {f L d : ℝ} (hf0 : 0 < f) (hf1 : f < 1 / 2) (hd : 0 < d) (hdL : d < L) :
    Octahedra.FaceData (convexHull ℝ (Set.range (wV f L d))) 14 12 24 [(4, 12)] [(4, 6), (3, 8)] := by
  have key := w1_key hf0 hf1 hd hdL
  have h12 : 0 < 1 - 2 * f := by linarith
  have h1f : 0 < 1 - f := by linarith
  have hLd : 0 < L - d := by linarith
  have hL : 0 < L := by linarith
  refine ⟨wV f L d, wN f L d, wI1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso
         have h0 := congrArg (fun z : Space => z 0) h
         have h1 := congrArg (fun z : Space => z 1) h
         have h2 := congrArg (fun z : Space => z 2) h
         simp [wV] at h0 h1 h2 <;> linarith)
  · intro i j
    rcases key i j with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.le
    · exact h.le
  · intro i j
    rcases key i j with ⟨hI, h⟩ | ⟨hI, h⟩
    · simp [hI, h]
    · simp [hI, h.ne]
  · intro j; fin_cases j <;> first | (refine ne_zero_of_coord 0 ?_; simp [wN]; done) | (refine ne_zero_of_coord 0 ?_; simp [wN]; intro h; linarith) | (refine ne_zero_of_coord 2 ?_; simp [wN]; done) | (refine ne_zero_of_coord 2 ?_; simp [wN]; intro h; linarith)
  · intro j; fin_cases j
    · refine ⟨0, 3, 6, rfl, rfl, rfl, pair_indep _ _ 2 0 ?_⟩
      simp [wV]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨1, 4, 6, rfl, rfl, rfl, pair_indep _ _ 2 0 ?_⟩
      simp [wV]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨1, 4, 7, rfl, rfl, rfl, pair_indep _ _ 2 0 ?_⟩
      simp [wV]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨2, 5, 7, rfl, rfl, rfl, pair_indep _ _ 2 0 ?_⟩
      simp [wV]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨2, 5, 8, rfl, rfl, rfl, pair_indep _ _ 2 0 ?_⟩
      simp [wV]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨0, 3, 8, rfl, rfl, rfl, pair_indep _ _ 2 0 ?_⟩
      simp [wV]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨0, 1, 12, rfl, rfl, rfl, pair_indep _ _ 0 1 ?_⟩
      simp [wV]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨1, 2, 12, rfl, rfl, rfl, pair_indep _ _ 0 2 ?_⟩
      simp [wV]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨0, 2, 12, rfl, rfl, rfl, pair_indep _ _ 1 2 ?_⟩
      simp [wV]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨3, 4, 13, rfl, rfl, rfl, pair_indep _ _ 0 1 ?_⟩
      simp [wV]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨4, 5, 13, rfl, rfl, rfl, pair_indep _ _ 0 2 ?_⟩
      simp [wV]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨3, 5, 13, rfl, rfl, rfl, pair_indep _ _ 1 2 ?_⟩
      simp [wV]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
  all_goals decide

theorem mxA_wV (f L d : ℝ) : (fun i => mxA (wV f L d i)) = t3V (1 - 2 * f) f L d := by
  funext i; fin_cases i <;> ext c <;> fin_cases c <;> simp [mxA, colE_apply, wV, t3V, triPt, pt, nr, sq3] <;> ring

/-- **12-X with the inner point on the median: face data for every member** (`0 < f < 1/2`, `0 < d < L`) -/
theorem goldberg12X_median_faces {f L d : ℝ} (hf0 : 0 < f) (hf1 : f < 1 / 2) (hd : 0 < d) (hdL : d < L) :
    Dodecahedra.FaceData (goldberg12X (1 - 2 * f) f L d) 14 12 24 [(4, 12)] [(4, 6), (3, 8)] := by
  have h := faceData_image (w1_faces hf0 hf1 hd hdL) mxA
  rw [lin_image_hull, mxA_wV, t3V_range] at h
  exact faceData_dod h

end P7XMedFace1

end GoldbergRevisited
