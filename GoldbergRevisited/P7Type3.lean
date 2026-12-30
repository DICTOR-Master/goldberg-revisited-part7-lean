module

public import GoldbergRevisited.P7Bee
public import GoldbergRevisited.P7Honey
public import GoldbergRevisited.P4CutCert
public import GoldbergRevisited.Hepta7XXIX
public import GoldbergRevisited.Transfer

@[expose] public section

/-!
# Goldberg's 12-X and 12-X-0 (Part VII): the general steps

M. Goldberg, "On the dodecahedral space-fillers", Geom. Dedicata 10 (1981) 79-89, p. 86: 12-X and 12-X-0 "can be made also by
combining four seven-faced space-fillers 7-XXIX or 7-XXIX-0 (two pairs of opposite hand)". The pieces are Part III's triangular
pinwheel pieces as Part IV's entry states them (`Hepta7XXIX.lean`, `pin3H f g H`, by DICTO with Claude Code; `pinTri_eq_pin3H`
identifies them with `Dodecahedra.pinTri` of the statements).

* `quad_union`, `quad_disjoint`: a convex body `K` kept by two commuting mirrors `s₁, s₂` in perpendicular planes is the union
  of the four images of its quadrant `Q = K ∩ {l₁ ≤ d₁} ∩ {l₂ ≤ d₂}`, with pairwise disjoint interiors (each two are separated by
  one of the planes).
* `union_transfer`: such a union moved by a linear equivalence `T`, when each mirror has an isometric conjugate `T ∘ sᵢ ∘ T⁻¹`.
* `conj_of_lin`: the conjugate of a rational motion of a certificate (`Mot`) when its linear part has an orthogonal conjugate.
* `faceData_dod`: Part IV's face data in the form of the statements (`Dodecahedra.FaceData`, with `dot3` for the inner product).
-/

namespace GoldbergRevisited

open Set MeasureTheory Dodecahedra

section P7Type3

/-- **the piece of the statements is Part IV's triangular pinwheel piece** (7-XXIX for `g = 0`, 7-XXIX-1 for `g > 0`) -/
theorem pinTri_eq_pin3H (f g H : ℝ) : pinTri f g H = pin3H f g H := by
  simp only [pinTri, pinTriPts, pin3H, pin3HPts, pt, nr, sq3, Nat.cast_ofNat]

theorem sq3_sq : sq3 ^ 2 = 3 := by rw [sq]; exact sq3_mul

/-- Part IV's face data give the face data of the statements -/
theorem faceData_dod {P : Set Space} {nv nf ne : ℕ} {fs vs : List (ℕ × ℕ)} (h : Octahedra.FaceData P nv nf ne fs vs) :
    Dodecahedra.FaceData P nv nf ne fs vs := by
  obtain ⟨V, N, I, h1, h2, h3, h4, rest⟩ := h
  refine ⟨V, N, I, h1, h2, fun i j => ?_, fun i j => ?_, rest⟩
  · have := h3 i j; rw [inner3] at this; exact this
  · have := h4 i j; rw [inner3] at this; exact this

/-- two sets on the two sides of a plane have disjoint interiors -/
theorem disj_sides {X Y : Set Space} (n : Space) (hn : n ≠ 0) (d : ℝ) (hX : ∀ z ∈ X, lin3 n z ≤ d)
    (hY : ∀ z ∈ Y, d ≤ lin3 n z) : Disjoint (interior X) (interior Y) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
  apply interior_eq_empty_of_null
  refine null_of_sides hn (c := d) (fun z hz => ?_) (fun z hz => ?_)
  · have := hX z hz; rw [lin3_apply] at this; rw [inner3]; exact this
  · have := hY z hz; rw [lin3_apply] at this; rw [inner3]; exact this

/-- the four motions of the quadrant: the identity, `s₁`, `s₂`, `s₁ ∘ s₂` -/
noncomputable def quadMots (s1 s2 : Space ≃ᵃⁱ[ℝ] Space) : Fin 4 → Space ≃ᵃⁱ[ℝ] Space :=
  ![AffineIsometryEquiv.refl ℝ Space, s1, s2, s2.trans s1]

/-- **a body kept by two commuting mirrors in perpendicular planes is the union of the four images of its quadrant** -/
theorem quad_union {K : Set Space} (s1 s2 : Space ≃ᵃⁱ[ℝ] Space) (n1 n2 : Space) (d1 d2 : ℝ)
    (hK1 : ∀ z ∈ K, s1 z ∈ K) (hK2 : ∀ z ∈ K, s2 z ∈ K)
    (h1 : ∀ z, lin3 n1 (s1 z) = 2 * d1 - lin3 n1 z) (h2 : ∀ z, lin3 n2 (s2 z) = 2 * d2 - lin3 n2 z)
    (h21 : ∀ z, lin3 n1 (s2 z) = lin3 n1 z) (h12 : ∀ z, lin3 n2 (s1 z) = lin3 n2 z)
    (i1 : ∀ z, s1 (s1 z) = z) (i2 : ∀ z, s2 (s2 z) = z) :
    K = ⋃ i, quadMots s1 s2 i '' (K ∩ {z | lin3 n1 z ≤ d1} ∩ {z | lin3 n2 z ≤ d2}) := by
  ext x
  simp only [mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro hx
    by_cases a : lin3 n1 x ≤ d1 <;> by_cases b : lin3 n2 x ≤ d2
    · exact ⟨0, x, ⟨⟨hx, a⟩, b⟩, rfl⟩
    · refine ⟨2, s2 x, ⟨⟨hK2 x hx, by rw [h21]; exact a⟩, by rw [h2]; linarith⟩, i2 x⟩
    · refine ⟨1, s1 x, ⟨⟨hK1 x hx, by rw [h1]; linarith⟩, by rw [h12]; exact b⟩, i1 x⟩
    · refine ⟨3, s2 (s1 x), ⟨⟨hK2 _ (hK1 x hx), by rw [h21, h1]; linarith⟩, by rw [h2, h12]; linarith⟩, ?_⟩
      simp [quadMots, i2, i1]
  · rintro ⟨i, y, ⟨⟨hy, -⟩, -⟩, rfl⟩
    fin_cases i
    · exact hy
    · exact hK1 y hy
    · exact hK2 y hy
    · exact hK1 _ (hK2 y hy)

/-- **the four images of the quadrant have pairwise disjoint interiors** -/
theorem quad_disjoint {Q : Set Space} (s1 s2 : Space ≃ᵃⁱ[ℝ] Space) (n1 n2 : Space) (hn1 : n1 ≠ 0) (hn2 : n2 ≠ 0)
    (d1 d2 : ℝ) (hQ1 : ∀ z ∈ Q, lin3 n1 z ≤ d1) (hQ2 : ∀ z ∈ Q, lin3 n2 z ≤ d2)
    (h1 : ∀ z, lin3 n1 (s1 z) = 2 * d1 - lin3 n1 z) (h2 : ∀ z, lin3 n2 (s2 z) = 2 * d2 - lin3 n2 z)
    (h21 : ∀ z, lin3 n1 (s2 z) = lin3 n1 z) (h12 : ∀ z, lin3 n2 (s1 z) = lin3 n2 z) :
    Pairwise fun i j => Disjoint (interior (quadMots s1 s2 i '' Q)) (interior (quadMots s1 s2 j '' Q)) := by
  have A0 : ∀ z ∈ quadMots s1 s2 0 '' Q, lin3 n1 z ≤ d1 ∧ lin3 n2 z ≤ d2 := by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨hQ1 y hy, hQ2 y hy⟩
  have A1 : ∀ z ∈ quadMots s1 s2 1 '' Q, d1 ≤ lin3 n1 z ∧ lin3 n2 z ≤ d2 := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [quadMots, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h1, h12]; exact ⟨by linarith [hQ1 y hy], hQ2 y hy⟩
  have A2 : ∀ z ∈ quadMots s1 s2 2 '' Q, lin3 n1 z ≤ d1 ∧ d2 ≤ lin3 n2 z := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [quadMots, Matrix.cons_val]
    rw [h21, h2]; exact ⟨hQ1 y hy, by linarith [hQ2 y hy]⟩
  have A3 : ∀ z ∈ quadMots s1 s2 3 '' Q, d1 ≤ lin3 n1 z ∧ d2 ≤ lin3 n2 z := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [quadMots, Matrix.cons_val, AffineIsometryEquiv.coe_trans, Function.comp_apply]
    rw [h1, h21, h12, h2]; exact ⟨by linarith [hQ1 y hy], by linarith [hQ2 y hy]⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact disj_sides n1 hn1 d1 (fun z hz => (A0 z hz).1) (fun z hz => (A1 z hz).1)
    | exact (disj_sides n1 hn1 d1 (fun z hz => (A0 z hz).1) (fun z hz => (A1 z hz).1)).symm
    | exact disj_sides n2 hn2 d2 (fun z hz => (A0 z hz).2) (fun z hz => (A2 z hz).2)
    | exact (disj_sides n2 hn2 d2 (fun z hz => (A0 z hz).2) (fun z hz => (A2 z hz).2)).symm
    | exact disj_sides n1 hn1 d1 (fun z hz => (A0 z hz).1) (fun z hz => (A3 z hz).1)
    | exact (disj_sides n1 hn1 d1 (fun z hz => (A0 z hz).1) (fun z hz => (A3 z hz).1)).symm
    | exact disj_sides n1 hn1 d1 (fun z hz => (A2 z hz).1) (fun z hz => (A1 z hz).1)
    | exact (disj_sides n1 hn1 d1 (fun z hz => (A2 z hz).1) (fun z hz => (A1 z hz).1)).symm
    | exact disj_sides n2 hn2 d2 (fun z hz => (A1 z hz).2) (fun z hz => (A3 z hz).2)
    | exact (disj_sides n2 hn2 d2 (fun z hz => (A1 z hz).2) (fun z hz => (A3 z hz).2)).symm
    | exact disj_sides n1 hn1 d1 (fun z hz => (A2 z hz).1) (fun z hz => (A3 z hz).1)
    | exact (disj_sides n1 hn1 d1 (fun z hz => (A2 z hz).1) (fun z hz => (A3 z hz).1)).symm

/-- **a union of isometric copies moved by a linear equivalence**: if `h i ∘ T = T ∘ m i` and `T '' Q = S '' P`, the image of
`K = ⋃ m i '' Q` is the union of the isometric copies `(h i ∘ S) '' P`, with disjoint interiors when the `m i '' Q` have them -/
theorem union_transfer (T : Space ≃L[ℝ] Space) {K Q P : Set Space} {ι : Type} (m h : ι → Space ≃ᵃⁱ[ℝ] Space)
    (S : Space ≃ᵃⁱ[ℝ] Space) (hK : K = ⋃ i, m i '' Q)
    (hd : Pairwise fun i j => Disjoint (interior (m i '' Q)) (interior (m j '' Q)))
    (hc : ∀ i z, h i (T z) = T (m i z)) (hQ : T '' Q = S '' P) :
    T '' K = ⋃ i, (S.trans (h i)) '' P ∧
      Pairwise fun i j => Disjoint (interior ((S.trans (h i)) '' P)) (interior ((S.trans (h j)) '' P)) := by
  have e : ∀ i, (S.trans (h i)) '' P = T '' (m i '' Q) := by
    intro i
    rw [AffineIsometryEquiv.coe_trans, image_comp, ← hQ, image_image, image_image]
    exact image_congr fun z _ => hc i z
  have hint : ∀ X : Set Space, interior (T '' X) = T '' interior X :=
    fun X => (T.toHomeomorph.image_interior X).symm
  refine ⟨?_, ?_⟩
  · simp only [e, hK, image_iUnion]
  · intro i j hij
    rw [e, e, hint, hint, Set.disjoint_image_iff T.injective]
    exact hd hij

/-- the conjugate of a certificate motion by `T`: the same translation moved by `T`, the linear part `N` -/
theorem conj_of_lin (T : Space ≃L[ℝ] Space) (M : Mot) (hM : M.ortho = true) (N : Fin 3 → Fin 3 → ℝ) (hN : OrthoR N)
    (s : Space) (hlin : ∀ z, matL N (T z) = T (M.linR z)) (z : Space) :
    isoR N hN (T (toSp M.t + s)) (T z) = T (M.motion hM s z) := by
  rw [isoR_apply, Mot.motion_apply, map_add T, hlin, map_add T, map_add T]


/-- a motion permuting the corners keeps their hull -/
theorem maps_hull {n : ℕ} (g : Space ≃ᵃⁱ[ℝ] Space) (V : Fin n → Space) (h : ∀ i, ∃ j, g (V i) = V j) :
    ∀ z ∈ convexHull ℝ (range V), g z ∈ convexHull ℝ (range V) := by
  intro z hz
  have : g '' convexHull ℝ (range V) ⊆ convexHull ℝ (range V) := by
    rw [image_hull]
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := h i
    rw [hj]; exact subset_convexHull ℝ _ ⟨j, rfl⟩
  exact this ⟨z, hz, rfl⟩

/-- the four motions of the quadrant moved by `T` -/
theorem quad_conj (T : Space ≃L[ℝ] Space) (s1 s2 h1 h2 : Space ≃ᵃⁱ[ℝ] Space) (hc1 : ∀ z, h1 (T z) = T (s1 z))
    (hc2 : ∀ z, h2 (T z) = T (s2 z)) : ∀ i z, quadMots h1 h2 i (T z) = T (quadMots s1 s2 i z) := by
  intro i z
  fin_cases i
  · rfl
  · exact hc1 z
  · exact hc2 z
  · show h1 (h2 (T z)) = T (s1 (s2 z))
    rw [hc2, hc1]

/-- a linear equivalence carries the hull of finitely many corners to the hull of their images -/
theorem lin_image_hull {n : ℕ} (T : Space ≃L[ℝ] Space) (V : Fin n → Space) :
    T '' convexHull ℝ (range V) = convexHull ℝ (range fun i => T (V i)) := by
  rw [show (⇑T : Space → Space) = ⇑(T.toLinearEquiv.toLinearMap) from rfl, LinearMap.image_convexHull, ← Set.range_comp]
  rfl

/-- the translation by `v`, applied -/
theorem constVAdd_apply' (v z : Space) : AffineIsometryEquiv.constVAdd ℝ Space v z = v + z := rfl

end P7Type3

end GoldbergRevisited
