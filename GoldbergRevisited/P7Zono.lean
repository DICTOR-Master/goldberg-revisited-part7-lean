module

public import GoldbergRevisited.Statement7
public import GoldbergRevisited.P4Images

@[expose] public section

/-!
# Goldberg's 12-IV: every four-zone dodecahedron fills space (Part VII)

M. Goldberg, "On the dodecahedral space-fillers", Geom. Dedicata 10 (1981) 79-89: 12-IV, twelve parallelograms, 24 edges;
"the regular rhombic dodecahedron is a special case of 12-IV". The four-zone dodecahedron is the Minkowski sum of four
segments, no three of them parallel to one plane. It is not in general a linear image of the rhombic dodecahedron: the zone
vectors `g₁, …, g₄` of the rhombic dodecahedron satisfy `g₁ + g₂ + g₃ + g₄ = 0`, a linear map keeps that relation, and
lengthening one zone breaks it. So the tiling is proved for the normal form directly.

**Normal form** `zono p q r` (`p, q, r > 0`): the cube `[-1, 1]³` swept along `w = (p, q, r)` from `-w` to `w`, the zonotope
of `e₀, e₁, e₂, w`. Every four-zone dodecahedron is a linear image of one (map `e₀, e₁, e₂` to three of its zone vectors, and
choose their signs so that the fourth has positive coordinates).

* `zono_isTiling`: the lattice `2 (eᵢ + w)` alone (`tiling_of_cells`). The solid lies in the six slabs `|xᵢ| ≤ 1 + wᵢ` and
  `|wⱼ xᵢ - wᵢ xⱼ| ≤ wᵢ + wⱼ`, and every non-zero lattice vector moves one of them by its full width: if the coordinate sum
  `S` of the integer vector is not zero, a slab `|xᵢ|` with `xᵢ` of the sign of `S`; if `S = 0`, a slab of a pair `i, j`
  with `xᵢ ≥ 1 ≥ -xⱼ`. The volume is at least the covolume `8 (1 + p + q + r)`: the cube moved by `-w` and the three faces
  `xᵢ = 1` swept by `2w`, four parallelepipeds with null overlaps.
* `zono_image`: every invertible linear image (the motions are translations).
* `goldberg12IV_fillsSpace`: Goldberg's drawn member, the rhombic dodecahedron with one zone lengthened by any factor
  `lam > 0`, and every linear image of it; `zono4_fillsSpace`: the zonotope of `g₁, g₂, g₃` (independent) and
  `g₄ = a g₁ + b g₂ + c g₃` with `a, b, c > 0`, and every linear image of it.
-/

namespace GoldbergRevisited

open Set MeasureTheory Dodecahedra
open scoped Pointwise

section Zono

theorem p7inner (a b c x y z : ℝ) :
    inner ℝ (!₂[a, b, c] : Space) (!₂[x, y, z] : Space) = a * x + b * y + c * z := by
  rw [inner3]; simp

variable (p q r : ℝ)

theorem isCompact_zono : IsCompact (zono p q r) := by
  unfold zono zonoPts; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

theorem convex_zono : Convex ℝ (zono p q r) := convex_convexHull ℝ _

/-- the lattice `2 (eᵢ + w)` -/
def zB : Fin 3 → Space := ![!₂[2 + 2 * p, 2 * q, 2 * r], !₂[2 * p, 2 + 2 * q, 2 * r], !₂[2 * p, 2 * q, 2 + 2 * r]]

variable {p q r}

theorem latR_zB (x : Fin 3 → ℤ) :
    latR (zB p q r) x = !₂[2 * x 0 + 2 * p * (x 0 + x 1 + x 2), 2 * x 1 + 2 * q * (x 0 + x 1 + x 2),
      2 * x 2 + 2 * r * (x 0 + x 1 + x 2)] := by
  ext i; fin_cases i <;> simp [latR, zB, Fin.sum_univ_three] <;> ring

/-! ### Slabs and the gap -/

theorem zono_slab {n : Space} {c : ℝ} (hc : 0 < c) (h : ∀ v ∈ zonoPts p q r, |inner ℝ n v| ≤ c) :
    zono p q r ⊆ slab ((1 / (2 * c)) • n) 0 := by
  apply hull_sub_slab
  intro v hv
  rw [real_inner_smul_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * c))]
  have h1 := h v hv
  calc 1 / (2 * c) * |inner ℝ n v| ≤ 1 / (2 * c) * c := by gcongr
    _ = 1 / 2 := by field_simp

theorem gap_scaled {n v : Space} {c : ℝ} (hc : 0 < c) (h : 2 * c ≤ |inner ℝ n v|) :
    1 ≤ |inner ℝ ((1 / (2 * c)) • n) v| := by
  rw [real_inner_smul_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * c))]
  rw [show 1 / (2 * c) * |inner ℝ n v| = |inner ℝ n v| / (2 * c) by ring, le_div_iff₀ (by positivity)]
  linarith

set_option maxHeartbeats 4000000 in
theorem zono_bounds (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) : ∀ v ∈ zonoPts p q r,
    |inner ℝ (!₂[1, 0, 0] : Space) v| ≤ 1 + p ∧ |inner ℝ (!₂[0, 1, 0] : Space) v| ≤ 1 + q ∧
    |inner ℝ (!₂[0, 0, 1] : Space) v| ≤ 1 + r ∧ |inner ℝ (!₂[-q, p, 0] : Space) v| ≤ p + q ∧
    |inner ℝ (!₂[r, 0, -p] : Space) v| ≤ r + p ∧ |inner ℝ (!₂[0, -r, q] : Space) v| ≤ q + r := by
  intro v hv
  simp only [zonoPts, Dodecahedra.pt, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩,
    abs_le.2 ⟨?_, ?_⟩⟩ <;> simp only [p7inner] <;> nlinarith

/-- for every non-zero lattice vector, a slab holding the solid that the vector moves by its full width -/
theorem zono_gap (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) {x : Fin 3 → ℤ} (hx : x ≠ 0) :
    ∃ N : Space, N ≠ 0 ∧ zono p q r ⊆ slab N 0 ∧ 1 ≤ |inner ℝ N (latR (zB p q r) x)| := by
  rw [latR_zB]
  have key : ∀ (n : Space) (c : ℝ), 0 < c → n ≠ 0 → (∀ v ∈ zonoPts p q r, |inner ℝ n v| ≤ c) →
      2 * c ≤ |inner ℝ n (!₂[2 * x 0 + 2 * p * (x 0 + x 1 + x 2), 2 * x 1 + 2 * q * (x 0 + x 1 + x 2),
        2 * x 2 + 2 * r * (x 0 + x 1 + x 2)] : Space)| →
      ∃ N : Space, N ≠ 0 ∧ zono p q r ⊆ slab N 0 ∧ 1 ≤ |inner ℝ N (!₂[2 * x 0 + 2 * p * (x 0 + x 1 + x 2),
        2 * x 1 + 2 * q * (x 0 + x 1 + x 2), 2 * x 2 + 2 * r * (x 0 + x 1 + x 2)] : Space)| :=
    fun n c hc hn hb hv => ⟨(1 / (2 * c)) • n, smul_ne_zero (by positivity) hn, zono_slab hc hb, gap_scaled hc hv⟩
  have hB := zono_bounds hp hq hr
  have n0 : (!₂[1, 0, 0] : Space) ≠ 0 := ne_zero_of_coord 0 (by simp)
  have n1 : (!₂[0, 1, 0] : Space) ≠ 0 := ne_zero_of_coord 1 (by simp)
  have n2 : (!₂[0, 0, 1] : Space) ≠ 0 := ne_zero_of_coord 2 (by simp)
  have n01 : (!₂[-q, p, 0] : Space) ≠ 0 := ne_zero_of_coord 1 (by simp; exact hp.ne')
  have n02 : (!₂[r, 0, -p] : Space) ≠ 0 := ne_zero_of_coord 0 (by simp; exact hr.ne')
  have n12 : (!₂[0, -r, q] : Space) ≠ 0 := ne_zero_of_coord 2 (by simp; exact hq.ne')
  have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h; push_neg at h; apply hx; funext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  have cases : (1 ≤ x 0 + x 1 + x 2 ∧ (1 ≤ x 0 ∨ 1 ≤ x 1 ∨ 1 ≤ x 2)) ∨
      (x 0 + x 1 + x 2 ≤ -1 ∧ (x 0 ≤ -1 ∨ x 1 ≤ -1 ∨ x 2 ≤ -1)) ∨
      (1 ≤ x 0 ∧ x 1 ≤ -1) ∨ (1 ≤ x 1 ∧ x 0 ≤ -1) ∨ (1 ≤ x 0 ∧ x 2 ≤ -1) ∨ (1 ≤ x 2 ∧ x 0 ≤ -1) ∨
      (1 ≤ x 1 ∧ x 2 ≤ -1) ∨ (1 ≤ x 2 ∧ x 1 ≤ -1) := by omega
  rcases cases with ⟨hS, h | h | h⟩ | ⟨hS, h | h | h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hS' : (1 : ℝ) ≤ x 0 + x 1 + x 2 := by exact_mod_cast hS
    have h' : (1 : ℝ) ≤ x 0 := by exact_mod_cast h
    refine key _ (1 + p) (by positivity) n0 (fun v hv => (hB v hv).1) (le_abs.2 (Or.inl ?_))
    simp only [p7inner]; nlinarith
  · have hS' : (1 : ℝ) ≤ x 0 + x 1 + x 2 := by exact_mod_cast hS
    have h' : (1 : ℝ) ≤ x 1 := by exact_mod_cast h
    refine key _ (1 + q) (by positivity) n1 (fun v hv => (hB v hv).2.1) (le_abs.2 (Or.inl ?_))
    simp only [p7inner]; nlinarith
  · have hS' : (1 : ℝ) ≤ x 0 + x 1 + x 2 := by exact_mod_cast hS
    have h' : (1 : ℝ) ≤ x 2 := by exact_mod_cast h
    refine key _ (1 + r) (by positivity) n2 (fun v hv => (hB v hv).2.2.1) (le_abs.2 (Or.inl ?_))
    simp only [p7inner]; nlinarith
  · have hS' : (x 0 + x 1 + x 2 : ℝ) ≤ -1 := by exact_mod_cast hS
    have h' : (x 0 : ℝ) ≤ -1 := by exact_mod_cast h
    refine key _ (1 + p) (by positivity) n0 (fun v hv => (hB v hv).1) (le_abs.2 (Or.inr ?_))
    simp only [p7inner]; nlinarith
  · have hS' : (x 0 + x 1 + x 2 : ℝ) ≤ -1 := by exact_mod_cast hS
    have h' : (x 1 : ℝ) ≤ -1 := by exact_mod_cast h
    refine key _ (1 + q) (by positivity) n1 (fun v hv => (hB v hv).2.1) (le_abs.2 (Or.inr ?_))
    simp only [p7inner]; nlinarith
  · have hS' : (x 0 + x 1 + x 2 : ℝ) ≤ -1 := by exact_mod_cast hS
    have h' : (x 2 : ℝ) ≤ -1 := by exact_mod_cast h
    refine key _ (1 + r) (by positivity) n2 (fun v hv => (hB v hv).2.2.1) (le_abs.2 (Or.inr ?_))
    simp only [p7inner]; nlinarith
  · have a1 : (1 : ℝ) ≤ x 0 := by exact_mod_cast h1
    have a2 : (x 1 : ℝ) ≤ -1 := by exact_mod_cast h2
    refine key _ (p + q) (by positivity) n01 (fun v hv => (hB v hv).2.2.2.1) (le_abs.2 (Or.inr ?_))
    simp only [p7inner]; nlinarith
  · have a1 : (1 : ℝ) ≤ x 1 := by exact_mod_cast h1
    have a2 : (x 0 : ℝ) ≤ -1 := by exact_mod_cast h2
    refine key _ (p + q) (by positivity) n01 (fun v hv => (hB v hv).2.2.2.1) (le_abs.2 (Or.inl ?_))
    simp only [p7inner]; nlinarith
  · have a1 : (1 : ℝ) ≤ x 0 := by exact_mod_cast h1
    have a2 : (x 2 : ℝ) ≤ -1 := by exact_mod_cast h2
    refine key _ (r + p) (by positivity) n02 (fun v hv => (hB v hv).2.2.2.2.1) (le_abs.2 (Or.inl ?_))
    simp only [p7inner]; nlinarith
  · have a1 : (1 : ℝ) ≤ x 2 := by exact_mod_cast h1
    have a2 : (x 0 : ℝ) ≤ -1 := by exact_mod_cast h2
    refine key _ (r + p) (by positivity) n02 (fun v hv => (hB v hv).2.2.2.2.1) (le_abs.2 (Or.inr ?_))
    simp only [p7inner]; nlinarith
  · have a1 : (1 : ℝ) ≤ x 1 := by exact_mod_cast h1
    have a2 : (x 2 : ℝ) ≤ -1 := by exact_mod_cast h2
    refine key _ (q + r) (by positivity) n12 (fun v hv => (hB v hv).2.2.2.2.2) (le_abs.2 (Or.inr ?_))
    simp only [p7inner]; nlinarith
  · have a1 : (1 : ℝ) ≤ x 2 := by exact_mod_cast h1
    have a2 : (x 1 : ℝ) ≤ -1 := by exact_mod_cast h2
    refine key _ (q + r) (by positivity) n12 (fun v hv => (hB v hv).2.2.2.2.2) (le_abs.2 (Or.inl ?_))
    simp only [p7inner]; nlinarith

/-! ### Volume: the moved cube and three swept faces -/

variable (p q r) in
/-- the cube `[-1, 1]³` moved by `-w` -/
def zP0 : Set Space := {!₂[1 - p, 1 - q, 1 - r], !₂[1 - p, 1 - q, -1 - r], !₂[1 - p, -1 - q, 1 - r], !₂[1 - p, -1 - q, -1 - r],
    !₂[-1 - p, 1 - q, 1 - r], !₂[-1 - p, 1 - q, -1 - r], !₂[-1 - p, -1 - q, 1 - r], !₂[-1 - p, -1 - q, -1 - r]}

variable (p q r) in
/-- the face `x₀ = 1` swept from `-w` to `w` -/
def zP1 : Set Space := {!₂[1 + p, 1 + q, 1 + r], !₂[1 + p, 1 + q, -1 + r], !₂[1 + p, -1 + q, 1 + r], !₂[1 + p, -1 + q, -1 + r],
    !₂[1 - p, 1 - q, 1 - r], !₂[1 - p, 1 - q, -1 - r], !₂[1 - p, -1 - q, 1 - r], !₂[1 - p, -1 - q, -1 - r]}

variable (p q r) in
/-- the face `x₁ = 1` swept from `-w` to `w` -/
def zP2 : Set Space := {!₂[1 + p, 1 + q, 1 + r], !₂[1 + p, 1 + q, -1 + r], !₂[-1 + p, 1 + q, 1 + r], !₂[-1 + p, 1 + q, -1 + r],
    !₂[1 - p, 1 - q, 1 - r], !₂[1 - p, 1 - q, -1 - r], !₂[-1 - p, 1 - q, 1 - r], !₂[-1 - p, 1 - q, -1 - r]}

variable (p q r) in
/-- the face `x₂ = 1` swept from `-w` to `w` -/
def zP3 : Set Space := {!₂[1 + p, 1 + q, 1 + r], !₂[1 + p, -1 + q, 1 + r], !₂[-1 + p, 1 + q, 1 + r], !₂[-1 + p, -1 + q, 1 + r],
    !₂[1 - p, 1 - q, 1 - r], !₂[1 - p, -1 - q, 1 - r], !₂[-1 - p, 1 - q, 1 - r], !₂[-1 - p, -1 - q, 1 - r]}

theorem zP_sub {S : Set Space} (h : S ⊆ zonoPts p q r) : convexHull ℝ S ⊆ zono p q r := convexHull_mono h

theorem zP0_sub : zP0 p q r ⊆ zonoPts p q r := by
  intro v hv; simp only [zP0, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [zonoPts, Dodecahedra.pt]

theorem zP1_sub : zP1 p q r ⊆ zonoPts p q r := by
  intro v hv; simp only [zP1, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [zonoPts, Dodecahedra.pt]

theorem zP2_sub : zP2 p q r ⊆ zonoPts p q r := by
  intro v hv; simp only [zP2, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [zonoPts, Dodecahedra.pt]

theorem zP3_sub : zP3 p q r ⊆ zonoPts p q r := by
  intro v hv; simp only [zP3, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [zonoPts, Dodecahedra.pt]

theorem vol_box (o u v w : Space) : volume (o +ᵥ colMap u v w '' cube) = ENNReal.ofReal |rdet u v w| := by
  rw [measure_vadd, volume_colMap_image, volume_cube, mul_one]

/-- picks the listed point equal to the goal's point -/
macro "zpick" : tactic => `(tactic| (
  repeat (first | (left; ext c; fin_cases c <;> simp <;> ring1) | right)
  all_goals (ext c; fin_cases c <;> simp <;> ring1)))

set_option maxHeartbeats 4000000 in
theorem zP0_vol : ENNReal.ofReal 8 ≤ volume (convexHull ℝ (zP0 p q r)) := by
  refine le_trans (le_of_eq ?_) (measure_mono (box_sub (convex_convexHull ℝ _) !₂[-1 - p, -1 - q, -1 - r]
    !₂[2, 0, 0] !₂[0, 2, 0] !₂[0, 0, 2] ?_))
  · rw [vol_box]; congr 1; simp [rdet]; norm_num
  · intro i j k hi hj hk
    apply subset_convexHull
    simp only [zP0, mem_insert_iff, mem_singleton_iff]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> zpick

set_option maxHeartbeats 4000000 in
theorem zP1_vol (hp : 0 < p) : ENNReal.ofReal (8 * p) ≤ volume (convexHull ℝ (zP1 p q r)) := by
  refine le_trans (le_of_eq ?_) (measure_mono (box_sub (convex_convexHull ℝ _) !₂[1 - p, -1 - q, -1 - r]
    !₂[0, 2, 0] !₂[0, 0, 2] !₂[2 * p, 2 * q, 2 * r] ?_))
  · rw [vol_box]; congr 1; simp [rdet]; rw [abs_of_pos (by positivity)]; ring
  · intro i j k hi hj hk
    apply subset_convexHull
    simp only [zP1, mem_insert_iff, mem_singleton_iff]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> zpick

set_option maxHeartbeats 4000000 in
theorem zP2_vol (hq : 0 < q) : ENNReal.ofReal (8 * q) ≤ volume (convexHull ℝ (zP2 p q r)) := by
  refine le_trans (le_of_eq ?_) (measure_mono (box_sub (convex_convexHull ℝ _) !₂[-1 - p, 1 - q, -1 - r]
    !₂[2, 0, 0] !₂[0, 0, 2] !₂[2 * p, 2 * q, 2 * r] ?_))
  · rw [vol_box]; congr 1
    rw [show rdet !₂[2, 0, 0] !₂[0, 0, 2] !₂[2 * p, 2 * q, 2 * r] = -(8 * q) by simp [rdet]; ring, abs_neg,
      abs_of_pos (by positivity)]
  · intro i j k hi hj hk
    apply subset_convexHull
    simp only [zP2, mem_insert_iff, mem_singleton_iff]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> zpick

set_option maxHeartbeats 4000000 in
theorem zP3_vol (hr : 0 < r) : ENNReal.ofReal (8 * r) ≤ volume (convexHull ℝ (zP3 p q r)) := by
  refine le_trans (le_of_eq ?_) (measure_mono (box_sub (convex_convexHull ℝ _) !₂[-1 - p, -1 - q, 1 - r]
    !₂[2, 0, 0] !₂[0, 2, 0] !₂[2 * p, 2 * q, 2 * r] ?_))
  · rw [vol_box]; congr 1; simp [rdet]; rw [abs_of_pos (by positivity)]; ring
  · intro i j k hi hj hk
    apply subset_convexHull
    simp only [zP3, mem_insert_iff, mem_singleton_iff]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> zpick

/-- a linear bound on the eight corners of a piece -/
macro "zside" P:ident : tactic => `(tactic| (
  intro v hv; simp only [$P:ident, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with h | h | h | h | h | h | h | h <;> subst h <;> simp [inner3] <;> nlinarith))

set_option maxHeartbeats 4000000 in
theorem volume_zono (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ENNReal.ofReal (8 * (1 + p + q + r)) ≤ volume (zono p q r) := by
  have m : ∀ S : Set Space, S.Finite → MeasurableSet (convexHull ℝ S) := fun S hS =>
    (hS.isCompact_convexHull (𝕜 := ℝ)).isClosed.measurableSet
  have e0 : (!₂[1, 0, 0] : Space) ≠ 0 := ne_zero_of_coord 0 (by simp)
  have e1 : (!₂[0, 1, 0] : Space) ≠ 0 := ne_zero_of_coord 1 (by simp)
  have e2 : (!₂[0, 0, 1] : Space) ≠ 0 := ne_zero_of_coord 2 (by simp)
  have n01 : (!₂[-q, p, 0] : Space) ≠ 0 := ne_zero_of_coord 1 (by simp; exact hp.ne')
  have n02 : (!₂[r, 0, -p] : Space) ≠ 0 := ne_zero_of_coord 0 (by simp; exact hr.ne')
  have n12 : (!₂[0, -r, q] : Space) ≠ 0 := ne_zero_of_coord 2 (by simp; exact hq.ne')
  have N01 : volume (convexHull ℝ (zP0 p q r) ∩ convexHull ℝ (zP1 p q r)) = 0 :=
    sep_null _ e0 (1 - p) (by zside zP0) (by zside zP1)
  have N02 : volume (convexHull ℝ (zP0 p q r) ∩ convexHull ℝ (zP2 p q r)) = 0 :=
    sep_null _ e1 (1 - q) (by zside zP0) (by zside zP2)
  have N03 : volume (convexHull ℝ (zP0 p q r) ∩ convexHull ℝ (zP3 p q r)) = 0 :=
    sep_null _ e2 (1 - r) (by zside zP0) (by zside zP3)
  have N12 : volume (convexHull ℝ (zP1 p q r) ∩ convexHull ℝ (zP2 p q r)) = 0 :=
    sep_null _ n01 (p - q) (by zside zP1) (by zside zP2)
  have N13 : volume (convexHull ℝ (zP1 p q r) ∩ convexHull ℝ (zP3 p q r)) = 0 := by
    rw [inter_comm]; exact sep_null _ n02 (r - p) (by zside zP3) (by zside zP1)
  have N23 : volume (convexHull ℝ (zP2 p q r) ∩ convexHull ℝ (zP3 p q r)) = 0 :=
    sep_null _ n12 (q - r) (by zside zP2) (by zside zP3)
  calc ENNReal.ofReal (8 * (1 + p + q + r))
      = ENNReal.ofReal 8 + ENNReal.ofReal (8 * p) + ENNReal.ofReal (8 * q) + ENNReal.ofReal (8 * r) := by
        rw [show 8 * (1 + p + q + r) = 8 + 8 * p + 8 * q + 8 * r by ring, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by norm_num) (by positivity)]
    _ ≤ volume (convexHull ℝ (zP0 p q r) ∪ convexHull ℝ (zP1 p q r) ∪ convexHull ℝ (zP2 p q r) ∪
          convexHull ℝ (zP3 p q r)) :=
        union_ge (m _ (by unfold zP3; exact Set.toFinite _)) (null_union (null_union N03 N13) N23)
          (union_ge (m _ (by unfold zP2; exact Set.toFinite _)) (null_union N02 N12)
            (union_ge (m _ (by unfold zP1; exact Set.toFinite _)) N01 zP0_vol (zP1_vol hp)) (zP2_vol hq)) (zP3_vol hr)
    _ ≤ volume (zono p q r) :=
        measure_mono (union_subset (union_subset (union_subset (zP_sub zP0_sub) (zP_sub zP1_sub)) (zP_sub zP2_sub))
          (zP_sub zP3_sub))

/-! ### The tiling -/

/-- **the four-zone dodecahedron tiles space by the lattice `2 (eᵢ + w)` alone** -/
theorem zono_isTiling (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    IsTiling (zono p q r) (fun x : Fin 1 × (Fin 3 → ℤ) =>
      (AffineIsometryEquiv.refl ℝ Space).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR (zB p q r) x.2))) := by
  have hdet : rdet (zB p q r 0) (zB p q r 1) (zB p q r 2) = 8 * (1 + p + q + r) := by simp [zB, rdet]; ring
  have hpos : 0 < 8 * (1 + p + q + r) := by positivity
  refine tiling_of_cells (b := zB p q r) (by rw [hdet]; exact hpos.ne') (isCompact_zono p q r) (convex_zono p q r)
    (fun _ : Fin 1 => AffineIsometryEquiv.refl ℝ Space) ?_ ?_
  · intro k k' x hkx
    have hx : x ≠ 0 := fun hx => hkx ⟨Subsingleton.elim _ _, hx⟩
    simp only [AffineIsometryEquiv.coe_refl, image_id]
    obtain ⟨N, hN, hS, hv⟩ := zono_gap hp hq hr hx
    exact gap_null hN hS hS hv
  · simp only [AffineIsometryEquiv.coe_refl, image_id, Finset.univ_unique, Finset.sum_singleton]
    rw [hdet, abs_of_pos hpos]
    exact volume_zono hp hq hr

/-- **every four-zone dodecahedron in normal form fills space** -/
theorem zono_fillsSpace (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) : FillsSpace (zono p q r) :=
  ⟨_, _, zono_isTiling hp hq hr⟩

/-- **every invertible linear image of every four-zone dodecahedron in normal form fills space** -/
theorem zono_image (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' zono p q r) :=
  fillsSpace_image_of_conj (fun _ => AffineIsometryEquiv.refl ℝ Space) (fun _ => AffineIsometryEquiv.refl ℝ Space)
    (zB p q r) A (zono_isTiling hp hq hr) (fun _ _ => rfl)

/-! ### Goldberg's drawn member and the general zonotope -/

/-- the linear map `x ↦ x₀ u + x₁ v + x₂ w` as an equivalence, when `rdet u v w ≠ 0` -/
noncomputable def colE (u v w : Space) (h : rdet u v w ≠ 0) : Space ≃L[ℝ] Space :=
  (LinearMap.equivOfDetNeZero (colMap u v w) (by rw [det_colMap]; exact h)).toContinuousLinearEquiv

theorem colE_apply (u v w : Space) (h : rdet u v w ≠ 0) (z : Space) : colE u v w h z = z 0 • u + z 1 • v + z 2 • w := rfl

theorem colE_hull (u v w : Space) (h : rdet u v w ≠ 0) (S : Set Space) :
    colE u v w h '' convexHull ℝ S = convexHull ℝ (colE u v w h '' S) := by
  rw [← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap, LinearMap.image_convexHull]

/-- the zone vectors `g₁, g₂, g₃` of the rhombic dodecahedron, halved -/
theorem rd_det : rdet !₂[1 / 2, 1 / 2, 1 / 2] !₂[1 / 2, -1 / 2, -1 / 2] !₂[-1 / 2, 1 / 2, -1 / 2] ≠ 0 := by
  simp [rdet]; norm_num

set_option maxHeartbeats 8000000 in
/-- Goldberg's drawn 12-IV is the image of the swept cube `zono lam lam lam` (`eᵢ ↦ gᵢ / 2`, `w ↦ -lam g₄ / 2`) -/
theorem rdZone_eq (lam : ℝ) : rdZone lam = colE _ _ _ rd_det '' zono lam lam lam := by
  rw [zono, colE_hull, rdZone]
  congr 1
  simp only [zonoPts, rdZonePts, rdPt, Dodecahedra.pt, nr, Nat.cast_ofNat, image_insert_eq, image_singleton, colE_apply]
  apply Set.Subset.antisymm
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> zpick
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> zpick

/-- **Goldberg's 12-IV as drawn: the rhombic dodecahedron with one zone lengthened by any factor `lam > 0` fills space**,
and so does every invertible linear image of it -/
theorem goldberg12IV_image {lam : ℝ} (hl : 0 < lam) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' rdZone lam) := by
  rw [rdZone_eq, image_image]
  exact zono_image hl hl hl ((colE _ _ _ rd_det).trans A)

theorem goldberg12IV_fillsSpace {lam : ℝ} (hl : 0 < lam) : FillsSpace (rdZone lam) := by
  have := goldberg12IV_image hl (ContinuousLinearEquiv.refl ℝ Space)
  simpa using this

set_option maxHeartbeats 8000000 in
/-- the zonotope of `g₁, g₂, g₃` and `g₄ = a g₁ + b g₂ + c g₃` is the image of the swept cube `zono a b c` -/
theorem zono4_eq {g₁ g₂ g₃ : Space} (h : rdet g₁ g₂ g₃ ≠ 0) (a b c : ℝ) :
    zono4 g₁ g₂ g₃ (a • g₁ + b • g₂ + c • g₃) = colE g₁ g₂ g₃ h '' zono a b c := by
  rw [zono, colE_hull, zono4]
  congr 1
  simp only [zonoPts, zono4Pts, Dodecahedra.pt, image_insert_eq, image_singleton, colE_apply]
  apply Set.Subset.antisymm
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> zpick
  · intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert_iff, mem_singleton_iff] <;> zpick

/-- **12-IV, the type: the zonotope of four segments `g₁, g₂, g₃, g₄ = a g₁ + b g₂ + c g₃` (`g₁, g₂, g₃` independent,
`a, b, c > 0`) fills space**, and so does every invertible linear image of it -/
theorem zono4_image {g₁ g₂ g₃ : Space} (h : rdet g₁ g₂ g₃ ≠ 0) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (A : Space ≃L[ℝ] Space) : FillsSpace (A '' zono4 g₁ g₂ g₃ (a • g₁ + b • g₂ + c • g₃)) := by
  rw [zono4_eq h, image_image]
  exact zono_image ha hb hc ((colE g₁ g₂ g₃ h).trans A)

theorem zono4_fillsSpace {g₁ g₂ g₃ : Space} (h : rdet g₁ g₂ g₃ ≠ 0) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    FillsSpace (zono4 g₁ g₂ g₃ (a • g₁ + b • g₂ + c • g₃)) := by
  have := zono4_image h ha hb hc (ContinuousLinearEquiv.refl ℝ Space)
  simpa using this

end Zono

end GoldbergRevisited
