module

public import Mathlib
public import GoldbergRevisited.Statement
public import GoldbergRevisited.Statement7
public import GoldbergRevisited.P7Zono
public import GoldbergRevisited.P7Halves
public import GoldbergRevisited.P7Bee
public import GoldbergRevisited.P7Honey
public import GoldbergRevisited.P7X0
public import GoldbergRevisited.P7X1
public import GoldbergRevisited.P7XMedFace0

@[expose] public section

/-!
# Goldberg Revisited, Part VII: Goldberg's space-filling dodecahedra fill space (proofs)

Each theorem of `Challenge.lean`, stated word for word, proved from the library (`GoldbergRevisited/P7Zono.lean`,
`P7Halves.lean`, `P7Bee.lean`, `P7Honey.lean`, `P7X0.lean`, `P7X1.lean`, `P7XMedGen.lean` to `P7XMedFace0.lean`, the Part VI module `P6Bee0.lean` and the Part IV modules they import). The
definitions of `Challenge.lean` are those of `GoldbergRevisited/Statement.lean` (Parts I and II) and
`GoldbergRevisited/Statement7.lean` (Part VII), word for word.
-/

namespace GoldbergRevisited

open Set

namespace Dodecahedra

theorem goldberg12Honey_eqCaps_fillsSpace {u₀ u₁ v₀ v₁ H r : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 ≤ H) (hr : 0 < r) :
    FillsSpace (goldberg12Honey u₀ u₁ v₀ v₁ H r r 0 0 0 0) := by
  exact _root_.GoldbergRevisited.goldberg12Honey_eqCaps_fillsSpace h hH hr

theorem goldberg12Honey_eqCaps_image {u₀ u₁ v₀ v₁ H r : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 ≤ H) (hr : 0 < r)
    (A : Space ≃L[ℝ] Space) : FillsSpace (A '' goldberg12Honey u₀ u₁ v₀ v₁ H r r 0 0 0 0) := by
  exact _root_.GoldbergRevisited.goldberg12Honey_eqCaps_image h hH hr A

theorem goldberg12Honey_fillsSpace {u₀ u₁ v₀ v₁ H rt rb : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 < H) (ht : 0 < rt)
    (hb : 0 < rb) : FillsSpace (goldberg12Honey u₀ u₁ v₀ v₁ H rt rb 0 0 0 0) := by
  exact _root_.GoldbergRevisited.goldberg12Honey_fillsSpace h hH ht hb

theorem goldberg12Honey_centralHalf {u₀ u₁ v₀ v₁ H r : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 ≤ H) (hr : 0 < r)
    {n : Space} (hn : n ≠ 0) : FillsSpace (goldberg12Honey u₀ u₁ v₀ v₁ H r r 0 0 0 0 ∩ {z | inner ℝ n z ≤ 0}) := by
  exact _root_.GoldbergRevisited.goldberg12Honey_centralHalf h hH hr hn

theorem goldberg12IV_fillsSpace {lam : ℝ} (hl : 0 < lam) : FillsSpace (rdZone lam) := by
  exact _root_.GoldbergRevisited.goldberg12IV_fillsSpace hl

theorem goldberg12IV_image {lam : ℝ} (hl : 0 < lam) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' rdZone lam) := by
  exact _root_.GoldbergRevisited.goldberg12IV_image hl A

theorem goldberg12IV_zono_fillsSpace {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) : FillsSpace (zono p q r) := by
  exact _root_.GoldbergRevisited.zono_fillsSpace hp hq hr

theorem goldberg12IV_zono4_image {g₁ g₂ g₃ : Space}
    (h : g₁ 0 * (g₂ 1 * g₃ 2 - g₂ 2 * g₃ 1) - g₁ 1 * (g₂ 0 * g₃ 2 - g₂ 2 * g₃ 0) + g₁ 2 * (g₂ 0 * g₃ 1 - g₂ 1 * g₃ 0) ≠ 0)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (A : Space ≃L[ℝ] Space) :
    FillsSpace (A '' zono4 g₁ g₂ g₃ (a • g₁ + b • g₂ + c • g₃)) := by
  exact _root_.GoldbergRevisited.zono4_image h ha hb hc A

theorem goldberg12V_fillsSpace {a c T k : ℝ} (ha : a ≠ 0) (hc1 : 1 < c) (hc2 : c < 2) (hT : 0 < T) (hk : 0 < k) :
    FillsSpace (goldberg12V a c T k) := by
  exact _root_.GoldbergRevisited.goldberg12V_fillsSpace ha hc1 hc2 hT hk

theorem goldberg12VI_fillsSpace {L d : ℝ} (hd : 0 < d) (hdL : d < L) : FillsSpace (goldberg12VI L d) := by
  exact _root_.GoldbergRevisited.goldberg12VI_fillsSpace hd hdL

theorem goldberg12VI_image {L d : ℝ} (hd : 0 < d) (hdL : d < L) (A : Space ≃L[ℝ] Space) :
    FillsSpace (A '' goldberg12VI L d) := by
  exact _root_.GoldbergRevisited.goldberg12VI_image hd hdL A

theorem goldberg12VI0_fillsSpace {L : ℝ} (hL : L ≠ 0) : FillsSpace (goldberg12VI0 L) := by
  exact _root_.GoldbergRevisited.goldberg12VI0_fillsSpace hL

theorem goldberg12VI0_image {L : ℝ} (hL : L ≠ 0) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' goldberg12VI0 L) := by
  exact _root_.GoldbergRevisited.goldberg12VI0_image hL A

theorem goldberg12VIII_fillsSpace (t : ℝ) : FillsSpace (goldberg12VIII t) := by
  exact _root_.GoldbergRevisited.goldberg12VIII_fillsSpace t

theorem goldberg12IX_fillsSpace (t : ℝ) : FillsSpace (goldberg12IX t) := by
  exact _root_.GoldbergRevisited.goldberg12IX_fillsSpace t

theorem goldberg12X0_faces {H : ℝ} (hH : 0 < H) :
    FaceData (goldberg12X (1 / 2) (1 / 4) H H) 11 12 21 [(4, 6), (3, 6)] [(4, 9), (3, 2)] := by
  exact _root_.GoldbergRevisited.goldberg12X0_faces hH

theorem goldberg12X0_union {H : ℝ} (hH : 0 < H) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space, goldberg12X (1 / 2) (1 / 4) H H = ⋃ i, g i '' pinTri (1 / 4) 0 H ∧
      Pairwise fun i j => Disjoint (interior (g i '' pinTri (1 / 4) 0 H)) (interior (g j '' pinTri (1 / 4) 0 H)) := by
  exact _root_.GoldbergRevisited.goldberg12X0_union hH

theorem goldberg12X0_fillsSpace {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg12X (1 / 2) (1 / 4) H H) := by
  exact _root_.GoldbergRevisited.goldberg12X0_fillsSpace hH

theorem goldberg12X_faces {H : ℝ} (hH : 0 < H) :
    FaceData (goldberg12X (1 / 2) (1 / 4) (3 * H / 2) H) 14 12 24 [(4, 12)] [(4, 6), (3, 8)] := by
  exact _root_.GoldbergRevisited.goldberg12X_faces hH

theorem goldberg12X_union {H : ℝ} (hH : 0 < H) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space, goldberg12X (1 / 2) (1 / 4) (3 * H / 2) H = ⋃ i, g i '' pinTri (1 / 4) (H / 2) H ∧
      Pairwise fun i j => Disjoint (interior (g i '' pinTri (1 / 4) (H / 2) H))
        (interior (g j '' pinTri (1 / 4) (H / 2) H)) := by
  exact _root_.GoldbergRevisited.goldberg12X_union hH

theorem goldberg12X_fillsSpace {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg12X (1 / 2) (1 / 4) (3 * H / 2) H) := by
  exact _root_.GoldbergRevisited.goldberg12X_fillsSpace hH

theorem goldberg12X0_median_faces {f L : ℝ} (hf0 : 0 < f) (hf1 : f < 1 / 2) (hL : 0 < L) :
    FaceData (goldberg12X (1 - 2 * f) f L L) 11 12 21 [(4, 6), (3, 6)] [(4, 9), (3, 2)] := by
  exact _root_.GoldbergRevisited.goldberg12X0_median_faces hf0 hf1 hL

theorem goldberg12X0_median_union {f L : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hL : 0 < L) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space, goldberg12X (1 - 2 * f) f L L = ⋃ i, g i '' pinTri f 0 L ∧
      Pairwise fun i j => Disjoint (interior (g i '' pinTri f 0 L)) (interior (g j '' pinTri f 0 L)) := by
  exact _root_.GoldbergRevisited.goldberg12X0_median_union hf0 hf1 hL

theorem goldberg12X0_median_fillsSpace {f L : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hL : 0 < L) :
    FillsSpace (goldberg12X (1 - 2 * f) f L L) := by
  exact _root_.GoldbergRevisited.goldberg12X0_median_fillsSpace hf0 hf1 hL

theorem goldberg12X_median_faces {f L d : ℝ} (hf0 : 0 < f) (hf1 : f < 1 / 2) (hd : 0 < d) (hdL : d < L) :
    FaceData (goldberg12X (1 - 2 * f) f L d) 14 12 24 [(4, 12)] [(4, 6), (3, 8)] := by
  exact _root_.GoldbergRevisited.goldberg12X_median_faces hf0 hf1 hd hdL

theorem goldberg12X_median_union {f L d : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hd : 0 < d) (hdL : d < L) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space, goldberg12X (1 - 2 * f) f L d = ⋃ i, g i '' pinTri f (L - d) d ∧
      Pairwise fun i j => Disjoint (interior (g i '' pinTri f (L - d) d)) (interior (g j '' pinTri f (L - d) d)) := by
  exact _root_.GoldbergRevisited.goldberg12X_median_union hf0 hf1 hd hdL.le

theorem goldberg12X_median_fillsSpace {f L d : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hd : 0 < d) (hdL : d < L) :
    FillsSpace (goldberg12X (1 - 2 * f) f L d) := by
  exact _root_.GoldbergRevisited.goldberg12X_median_fillsSpace hf0 hf1 hd hdL.le

end Dodecahedra

end GoldbergRevisited
