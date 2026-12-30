module

public import GoldbergRevisited.P7XMedFace1

@[expose] public section

/-!
# 12-X-0 (`d = L`) on the median (Part VII): face data for every member

In the barycentric frame of the triangle (`E₁ = (0, 0)`, `E₂ = (1, 0)`, `E₃ = (0, 1)`, inner point `P = (1 - 2f, f)`, the
reflections `O₁₂ = (1 - f, -f)`, `O₂₃ = (1 - f, 2f)`, `O₃₁ = (2f - 1, 1 - f)`) every corner and every face plane is
polynomial in `f`, `L`: six lateral planes (the sides of the type-3 hexagon) and six kite planes (`P Eᵢ Oᵢⱼ Eⱼ`, top and
bottom). Each corner off a face is strictly inside it for `0 < f < 1/2`, `L > 0` (`linarith` with the products of
the bounds). The linear map `mxA` (`(u, v, z) ↦ (u + v/2, -√3 v/2, z)`) carries the solid onto the statement's
`goldberg12X (1 - 2f) f L L` (`faceData_image`, `P4FaceData.lean`).
-/

namespace GoldbergRevisited

open Set MeasureTheory Dodecahedra

section P7XMedFace0

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- the eleven corners of 12-X-0 in the barycentric frame -/
noncomputable def wV0 (f L : ℝ) : Fin 11 → Space :=
  ![!₂[0, 0, L], !₂[1, 0, L], !₂[0, 1, L], !₂[0, 0, -L], !₂[1, 0, -L], !₂[0, 1, -L],
    !₂[1 - f, -f, 0], !₂[1 - f, 2 * f, 0], !₂[2 * f - 1, 1 - f, 0], !₂[1 - 2 * f, f, 2 * L], !₂[1 - 2 * f, f, -(2 * L)]]

/-- the twelve face planes of 12-X-0 (barycentric frame) -/
noncomputable def wN0 (f L : ℝ) : Fin 12 → Space × ℝ :=
  ![(!₂[-f, -(1 - f), 0], 0), (!₂[1, -1, 0], 1), (!₂[2, 1, 0], 2), (!₂[1 - 2 * f, 1 - f, 0], 1 - f),
    (!₂[-f, 1 - 2 * f, 0], 1 - 2 * f), (!₂[-(1 - f), -(1 - 2 * f), 0], 0),
    (!₂[0, -L, f], f * L), (!₂[L, L, f], L + f * L), (!₂[-L, 0, 1 - 2 * f], (1 - 2 * f) * L),
    (!₂[0, -L, -f], f * L), (!₂[L, L, -f], L + f * L), (!₂[-L, 0, -(1 - 2 * f)], (1 - 2 * f) * L)]

/-- the incidences of corners and faces -/
def wI0 : Fin 11 → Fin 12 → Bool := ![
    
    ![true, false, false, false, false, true, true, false, true, false, false, false],
    ![false, true, true, false, false, false, true, true, false, false, false, false],
    ![false, false, false, true, true, false, false, true, true, false, false, false],
    ![true, false, false, false, false, true, false, false, false, true, false, true],
    ![false, true, true, false, false, false, false, false, false, true, true, false],
    ![false, false, false, true, true, false, false, false, false, false, true, true],
    ![true, true, false, false, false, false, true, false, false, true, false, false],
    ![false, false, true, true, false, false, false, true, false, false, true, false],
    ![false, false, false, false, true, true, false, false, true, false, false, true],
    ![false, false, false, false, false, false, true, true, true, false, false, false],
    ![false, false, false, false, false, false, false, false, false, true, true, true]]

set_option maxHeartbeats 40000000 in
theorem w0_key {f L  : ℝ} (hf0 : 0 < f) (hf1 : f < 1 / 2) (hL : 0 < L) :
    ∀ i j, (wI0 i j = true ∧ inner ℝ (wN0 f L j).1 (wV0 f L i) = (wN0 f L j).2) ∨
      (wI0 i j = false ∧ inner ℝ (wN0 f L j).1 (wV0 f L i) < (wN0 f L j).2) := by
  have h12 : 0 < 1 - 2 * f := by linarith
  have h1f : 0 < 1 - f := by linarith
  have hd : 0 < L := hL
  have hLd : 0 < L := hL
  intro i j
  fin_cases i <;> fin_cases j <;> rw [inner3] <;>
    first
    | (refine Or.inl ⟨rfl, ?_⟩; simp [wV0, wN0]; done)
    | (refine Or.inl ⟨rfl, ?_⟩; simp [wV0, wN0]; ring)
    | (refine Or.inr ⟨rfl, ?_⟩; simp [wV0, wN0]; done)
    | (refine Or.inr ⟨rfl, ?_⟩; simp [wV0, wN0]; linarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])

set_option maxHeartbeats 40000000 in
theorem w0_faces {f L  : ℝ} (hf0 : 0 < f) (hf1 : f < 1 / 2) (hL : 0 < L) :
    Octahedra.FaceData (convexHull ℝ (Set.range (wV0 f L))) 11 12 21 [(4, 6), (3, 6)] [(4, 9), (3, 2)] := by
  have key := w0_key hf0 hf1 hL
  have h12 : 0 < 1 - 2 * f := by linarith
  have h1f : 0 < 1 - f := by linarith
  have hd : 0 < L := hL
  have hLd : 0 < L := hL
  refine ⟨wV0 f L, wN0 f L, wI0, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso
         have h0 := congrArg (fun z : Space => z 0) h
         have h1 := congrArg (fun z : Space => z 1) h
         have h2 := congrArg (fun z : Space => z 2) h
         simp [wV0] at h0 h1 h2 <;> linarith)
  · intro i j
    rcases key i j with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.le
    · exact h.le
  · intro i j
    rcases key i j with ⟨hI, h⟩ | ⟨hI, h⟩
    · simp [hI, h]
    · simp [hI, h.ne]
  · intro j; fin_cases j <;> first | (refine ne_zero_of_coord 0 ?_; simp [wN0]; done) | (refine ne_zero_of_coord 0 ?_; simp [wN0]; intro h; linarith) | (refine ne_zero_of_coord 2 ?_; simp [wN0]; done) | (refine ne_zero_of_coord 2 ?_; simp [wN0]; intro h; linarith)
  · intro j; fin_cases j
    · refine ⟨0, 3, 6, rfl, rfl, rfl, pair_indep _ _ 2 0 ?_⟩
      simp [wV0]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨1, 4, 6, rfl, rfl, rfl, pair_indep _ _ 2 0 ?_⟩
      simp [wV0]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨1, 4, 7, rfl, rfl, rfl, pair_indep _ _ 2 0 ?_⟩
      simp [wV0]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨2, 5, 7, rfl, rfl, rfl, pair_indep _ _ 2 0 ?_⟩
      simp [wV0]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨2, 5, 8, rfl, rfl, rfl, pair_indep _ _ 2 0 ?_⟩
      simp [wV0]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨0, 3, 8, rfl, rfl, rfl, pair_indep _ _ 2 0 ?_⟩
      simp [wV0]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨0, 1, 9, rfl, rfl, rfl, pair_indep _ _ 0 1 ?_⟩
      simp [wV0]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨1, 2, 9, rfl, rfl, rfl, pair_indep _ _ 0 2 ?_⟩
      simp [wV0]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨0, 2, 9, rfl, rfl, rfl, pair_indep _ _ 1 2 ?_⟩
      simp [wV0]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨3, 4, 10, rfl, rfl, rfl, pair_indep _ _ 0 1 ?_⟩
      simp [wV0]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨4, 5, 10, rfl, rfl, rfl, pair_indep _ _ 0 2 ?_⟩
      simp [wV0]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
    · refine ⟨3, 5, 10, rfl, rfl, rfl, pair_indep _ _ 1 2 ?_⟩
      simp [wV0]; first | done | (intro h; nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (constructor <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12]) | (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [mul_pos hf0 hd, mul_pos hf0 hLd, mul_pos hf0 hL, mul_pos h12 hd, mul_pos h12 hLd, mul_pos h12 hL, mul_pos hf0 h12, mul_pos hd hL, mul_pos hd hLd, mul_pos hf0 hf0, mul_pos h1f hf0, mul_pos h1f hd, mul_pos h1f hL, mul_pos h12 h12, mul_pos h1f h1f, mul_pos h1f h12])
  all_goals decide

set_option maxHeartbeats 8000000 in
theorem mxA_wV0 (f L : ℝ) : Set.range (fun i => mxA (wV0 f L i)) = Set.range (t3V (1 - 2 * f) f L L) := by
  refine range_eq_of_match _ _ ?_ ?_
  · intro i; fin_cases i
    · exact ⟨0, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨1, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨2, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨3, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨4, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨5, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨6, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨7, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨8, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨12, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨13, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
  · intro j; fin_cases j
    · exact ⟨0, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨1, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨2, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨3, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨4, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨5, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨6, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨7, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨8, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨6, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨7, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨8, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨9, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩
    · exact ⟨10, by ext c; fin_cases c <;> simp [mxA, colE_apply, wV0, t3V, triPt, pt, nr, sq3] <;> ring⟩

/-- **12-X-0 with the inner point on the median: face data for every member** (`0 < f < 1/2`, `L > 0`) -/
theorem goldberg12X0_median_faces {f L : ℝ} (hf0 : 0 < f) (hf1 : f < 1 / 2) (hL : 0 < L) :
    Dodecahedra.FaceData (goldberg12X (1 - 2 * f) f L L) 11 12 21 [(4, 6), (3, 6)] [(4, 9), (3, 2)] := by
  have h := faceData_image (w0_faces hf0 hf1 hL) mxA
  rw [lin_image_hull, mxA_wV0, t3V_range] at h
  exact faceData_dod h

/-- **12-X-0 with the inner point on the median: the union of four pieces** (`0 < f ≤ 1/2`, `L > 0`) -/
theorem goldberg12X0_median_union {f L : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hL : 0 < L) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space, goldberg12X (1 - 2 * f) f L L = ⋃ i, g i '' pinTri f 0 L ∧
      Pairwise fun i j => Disjoint (interior (g i '' pinTri f 0 L)) (interior (g j '' pinTri f 0 L)) := by
  have h := goldberg12X_median_union hf0 hf1 hL le_rfl
  rwa [sub_self] at h

/-- **12-X-0 with the inner point on the median fills space** (`0 < f ≤ 1/2`, `L > 0`) -/
theorem goldberg12X0_median_fillsSpace {f L : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hL : 0 < L) :
    FillsSpace (goldberg12X (1 - 2 * f) f L L) :=
  goldberg12X_median_fillsSpace hf0 hf1 hL le_rfl

end P7XMedFace0

end GoldbergRevisited
