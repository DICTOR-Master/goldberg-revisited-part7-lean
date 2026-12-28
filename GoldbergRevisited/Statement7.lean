module

public import GoldbergRevisited.Statement

@[expose] public section

/-!
# Goldberg Revisited, Part VII: the definitions of the statements (the dodecahedra)

M. Goldberg, "On the dodecahedral space-fillers", Geom. Dedicata 10 (1981) 79-89 (table p. 88, Figs. 1-11). The same text
stands in the definitions block of `Challenge.lean`, after the Part I, II and IV block. Real numerals of two or more are
written `nr k` (as in the Part VI entry) and points `pt ![x, y, z]`, so no definition needs an auxiliary proof term.

Each solid is rebuilt from Goldberg's construction with the coordinates of the Part VII study
(`studies/2026-12-27-goldberg-part7-dodecahedra/scripts`):

* `goldberg12Honey` (`p7_honeycomb.py`, `cell`): the honeycomb cells 12-II, 12-II-0, 12-III, 12-III-0, 12-VII, 12-VII-0. A prism
  over the parallelogram `±u ± v` with lateral edges from `z = -H` to `z = H`, capped at each end by four quadrilaterals
  meeting over the point `e = e₀ u + e₁ v` (the centre, or not); the ridge points `u + e₁ v`, `-u + e₁ v`, `e₀ u + v`,
  `e₀ u - v` at height `H + r`, the apex at `H + 2r` (each cap face planar: apex + corner = ridge + ridge). Top rise `rt`,
  crossing point `(et₀, et₁)`; bottom rise `rb`, crossing point `(eb₀, eb₁)`. `H = 0`: the -0 forms. Rectangle `u = (a, 0)`,
  `v = (0, b)`: 12-II; rhomb: 12-III; general parallelogram: 12-VII.
* `rdZone lam` (README, "12-IV MATCHED"): the rhombic dodecahedron (zone vectors `g₁ = (1, 1, 1)`, `g₂ = (1, -1, -1)`,
  `g₃ = (-1, 1, -1)`, `g₄ = (-1, -1, 1)`, corners `(±1, ±1, ±1)` and the permutations of `(±2, 0, 0)` at `lam = 1`) with the
  zone `g₄` lengthened by the factor `lam`: the sixteen sums `(±g₁ ± g₂ ± g₃ ± lam g₄)/2`; Goldberg's drawn 12-IV.
  `zono p q r`: the cube `[-1, 1]³` swept along `w = (p, q, r)` from `-w` to `w`, the normal form of a four-zone
  dodecahedron; `zono4 g₁ g₂ g₃ g₄`: the sixteen sums `±g₁ ± g₂ ± g₃ ± g₄` (the zonotope of four segments).
* `goldberg12V a c T k` (`p7_v.py`, Part IV `exact_xx.cell`): the trapezoidal honeycomb cell over the isosceles trapezoid
  `(±a c, a)`, `(±a (2 - c), -a)` (height = median, the cells that tile), lateral edges from `-T` to `T`, four cap faces of
  equal slope `k / a²` through the corners towards the circumcentre `(0, a (c - 1))`, the bottom the mirror image.
* `goldberg12VI L d` (`p7_vi.py`, `solid(L, d)`): the trapezo-rhombic dodecahedron (double bee-cell) over the affine-regular
  hexagon `(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)`: even corners at `±L`, odd corners at `±(L - d)`, apexes at
  `±(L + d)`. `goldberg12VI0 L`: the same with `d = L` (12-VI-0; the odd corners at height 0 coincide).
* `goldberg12VIII t` (`p7_viii.py`): the half of the truncated octahedron (corners the permutations of `(0, ±1, ±2)`) kept by
  the plane through the 4-fold axis `z` with normal `(-t, 1, 0)` (`half(n)` keeps `n · p ≥ 0`).
* `goldberg12IX t` (`p7_ix.py`, Part IV `exact_16i.py`, `wedge(t)`): the part of 16-I between the half-planes from the
  3-fold axis `(1, 1, 1)` through `d = (1, -1, 0) + t (1, 1, -2)` and its turn `(d₁, d₂, d₀)`.
-/

namespace GoldbergRevisited

namespace Dodecahedra

open Set

/-- the natural number `k` as a real number (real numerals of two or more are written `nr k`) -/
def nr (k : ℕ) : ℝ := k

/-- the point of space with coordinates `v` (written `pt ![x, y, z]`; the exponent `2` is found by unification, so no
definition elaborates a numeral of `ℝ≥0∞`) -/
def pt (v : Fin 3 → ℝ) : Space := WithLp.toLp _ v

/-! ## 12-II, 12-III, 12-VII and their -0 forms: the honeycomb cells -/

/-- the point `s u + t v` of the plan, at height `z` (`u = (u₀, u₁)`, `v = (v₀, v₁)`) -/
def planPt (u₀ u₁ v₀ v₁ s t z : ℝ) : Space := pt ![s * u₀ + t * v₀, s * u₁ + t * v₁, z]

/-- the eighteen corners of the honeycomb cell (`p7_honeycomb.py`, `cell(u, v, H, rt, rb, et, eb)`) -/
def honeyPts (u₀ u₁ v₀ v₁ H rt rb et₀ et₁ eb₀ eb₁ : ℝ) : Set Space :=
  {planPt u₀ u₁ v₀ v₁ (-1) (-1) H, planPt u₀ u₁ v₀ v₁ (-1) (-1) (-H),
    planPt u₀ u₁ v₀ v₁ (-1) et₁ (H + rt), planPt u₀ u₁ v₀ v₁ (-1) eb₁ (-H - rb),
    planPt u₀ u₁ v₀ v₁ (-1) 1 H, planPt u₀ u₁ v₀ v₁ (-1) 1 (-H),
    planPt u₀ u₁ v₀ v₁ et₀ (-1) (H + rt), planPt u₀ u₁ v₀ v₁ eb₀ (-1) (-H - rb),
    planPt u₀ u₁ v₀ v₁ et₀ et₁ (H + rt + rt), planPt u₀ u₁ v₀ v₁ eb₀ eb₁ (-H - rb - rb),
    planPt u₀ u₁ v₀ v₁ et₀ 1 (H + rt), planPt u₀ u₁ v₀ v₁ eb₀ 1 (-H - rb),
    planPt u₀ u₁ v₀ v₁ 1 (-1) H, planPt u₀ u₁ v₀ v₁ 1 (-1) (-H),
    planPt u₀ u₁ v₀ v₁ 1 et₁ (H + rt), planPt u₀ u₁ v₀ v₁ 1 eb₁ (-H - rb),
    planPt u₀ u₁ v₀ v₁ 1 1 H, planPt u₀ u₁ v₀ v₁ 1 1 (-H)}

/-- **Goldberg's honeycomb cells 12-II, 12-III, 12-VII** (`H > 0`) **and 12-II-0, 12-III-0, 12-VII-0** (`H = 0`) -/
def goldberg12Honey (u₀ u₁ v₀ v₁ H rt rb et₀ et₁ eb₀ eb₁ : ℝ) : Set Space :=
  convexHull ℝ (honeyPts u₀ u₁ v₀ v₁ H rt rb et₀ et₁ eb₀ eb₁)

/-! ## 12-IV: the four-zone dodecahedra -/

/-- the point `(a g₁ + b g₂ + c g₃ + d lam g₄) / 2` for the zone vectors of the rhombic dodecahedron -/
noncomputable def rdPt (a b c d lam : ℝ) : Space :=
  pt ![(a + b - c - d * lam) / nr 2, (a - b + c - d * lam) / nr 2, (a - b - c + d * lam) / nr 2]

/-- the sixteen sums `(±g₁ ± g₂ ± g₃ ± lam g₄) / 2` -/
def rdZonePts (lam : ℝ) : Set Space :=
  {rdPt 1 1 1 1 lam, rdPt 1 1 1 (-1) lam, rdPt 1 1 (-1) 1 lam, rdPt 1 1 (-1) (-1) lam,
    rdPt 1 (-1) 1 1 lam, rdPt 1 (-1) 1 (-1) lam, rdPt 1 (-1) (-1) 1 lam, rdPt 1 (-1) (-1) (-1) lam,
    rdPt (-1) 1 1 1 lam, rdPt (-1) 1 1 (-1) lam, rdPt (-1) 1 (-1) 1 lam, rdPt (-1) 1 (-1) (-1) lam,
    rdPt (-1) (-1) 1 1 lam, rdPt (-1) (-1) 1 (-1) lam, rdPt (-1) (-1) (-1) 1 lam, rdPt (-1) (-1) (-1) (-1) lam}

/-- **Goldberg's 12-IV as drawn**: the rhombic dodecahedron with the zone `g₄` lengthened by the factor `lam` (`lam = 1`: the
rhombic dodecahedron) -/
def rdZone (lam : ℝ) : Set Space := convexHull ℝ (rdZonePts lam)

/-- the sixteen corners `±e₀ ± e₁ ± e₂ ± w` of the swept cube, `w = (p, q, r)` -/
def zonoPts (p q r : ℝ) : Set Space :=
  {pt ![1 + p, 1 + q, 1 + r], pt ![1 + p, 1 + q, -1 + r], pt ![1 + p, -1 + q, 1 + r], pt ![1 + p, -1 + q, -1 + r],
    pt ![-1 + p, 1 + q, 1 + r], pt ![-1 + p, 1 + q, -1 + r], pt ![-1 + p, -1 + q, 1 + r], pt ![-1 + p, -1 + q, -1 + r],
    pt ![1 - p, 1 - q, 1 - r], pt ![1 - p, 1 - q, -1 - r], pt ![1 - p, -1 - q, 1 - r], pt ![1 - p, -1 - q, -1 - r],
    pt ![-1 - p, 1 - q, 1 - r], pt ![-1 - p, 1 - q, -1 - r], pt ![-1 - p, -1 - q, 1 - r], pt ![-1 - p, -1 - q, -1 - r]}

/-- **the four-zone dodecahedron in normal form**: the cube `[-1, 1]³` swept along `w = (p, q, r)` from `-w` to `w` -/
def zono (p q r : ℝ) : Set Space := convexHull ℝ (zonoPts p q r)

/-- the sixteen sums `±g₁ ± g₂ ± g₃ ± g₄` -/
def zono4Pts (g₁ g₂ g₃ g₄ : Space) : Set Space :=
  {g₁ + g₂ + g₃ + g₄, g₁ + g₂ + g₃ - g₄, g₁ + g₂ - g₃ + g₄, g₁ + g₂ - g₃ - g₄,
    g₁ - g₂ + g₃ + g₄, g₁ - g₂ + g₃ - g₄, g₁ - g₂ - g₃ + g₄, g₁ - g₂ - g₃ - g₄,
    -g₁ + g₂ + g₃ + g₄, -g₁ + g₂ + g₃ - g₄, -g₁ + g₂ - g₃ + g₄, -g₁ + g₂ - g₃ - g₄,
    -g₁ - g₂ + g₃ + g₄, -g₁ - g₂ + g₃ - g₄, -g₁ - g₂ - g₃ + g₄, -g₁ - g₂ - g₃ - g₄}

/-- **the zonotope of the four segments from `-gᵢ` to `gᵢ`** -/
def zono4 (g₁ g₂ g₃ g₄ : Space) : Set Space := convexHull ℝ (zono4Pts g₁ g₂ g₃ g₄)

/-! ## 12-V: the trapezoidal honeycomb cell -/

/-- the eighteen corners of the trapezoidal honeycomb cell (plan scale `a`, trapezoid `(±a c, a)`, `(±a (2 - c), -a)`,
lateral edges `±T`, cap slope `k / a²`) -/
def trapPts (a c T k : ℝ) : Set Space :=
  {pt ![a * c, a, T], pt ![a * c, a, -T], pt ![-(a * c), a, T], pt ![-(a * c), a, -T],
    pt ![a * (nr 2 - c), -a, T], pt ![a * (nr 2 - c), -a, -T], pt ![a * (c - nr 2), -a, T], pt ![a * (c - nr 2), -a, -T],
    pt ![0, a, T + k * c ^ 2], pt ![0, a, -(T + k * c ^ 2)],
    pt ![0, -a, T + k * (nr 2 - c) ^ 2], pt ![0, -a, -(T + k * (nr 2 - c) ^ 2)],
    pt ![a, 0, T + k * (1 + (1 - c) ^ 2)], pt ![a, 0, -(T + k * (1 + (1 - c) ^ 2))],
    pt ![-a, 0, T + k * (1 + (1 - c) ^ 2)], pt ![-a, 0, -(T + k * (1 + (1 - c) ^ 2))],
    pt ![0, a * (c - 1), T + k * (c ^ 2 + (nr 2 - c) ^ 2)], pt ![0, a * (c - 1), -(T + k * (c ^ 2 + (nr 2 - c) ^ 2))]}

/-- **Goldberg's 12-V**, the trapezoidal honeycomb cell (equal caps) -/
def goldberg12V (a c T k : ℝ) : Set Space := convexHull ℝ (trapPts a c T k)

/-! ## 12-VI and 12-VI-0: the double bee-cell and the reduced one -/

/-- the fourteen corners of the double bee-cell: apexes, odd corners `(1, 1), (-1, 0), (0, -1)` at `±(L - d)`, even corners
`(0, 1), (-1, -1), (1, 0)` at `±L` -/
def beeCellPts (L d : ℝ) : Set Space :=
  {pt ![0, 0, L + d], pt ![0, 0, -(L + d)], pt ![1, 1, L - d], pt ![1, 1, -(L - d)], pt ![-1, 0, L - d], pt ![-1, 0, -(L - d)],
    pt ![0, -1, L - d], pt ![0, -1, -(L - d)], pt ![0, 1, L], pt ![0, 1, -L], pt ![-1, -1, L], pt ![-1, -1, -L], pt ![1, 0, L], pt ![1, 0, -L]}

/-- **Goldberg's 12-VI**, the trapezo-rhombic dodecahedron (double bee-cell), `0 < d < L` -/
def goldberg12VI (L d : ℝ) : Set Space := convexHull ℝ (beeCellPts L d)

/-- the eleven corners of the reduced double bee-cell (`d = L`): the odd corners at height 0 -/
def reducedBeePts (L : ℝ) : Set Space :=
  {pt ![0, 1, -L], pt ![0, 1, L], pt ![0, 0, -(L + L)], pt ![-1, 0, 0], pt ![1, 1, 0], pt ![-1, -1, -L], pt ![1, 0, -L], pt ![0, 0, L + L],
    pt ![1, 0, L], pt ![-1, -1, L], pt ![0, -1, 0]}

/-- **Goldberg's 12-VI-0**, the reduced trapezo-rhombic dodecahedron -/
def goldberg12VI0 (L : ℝ) : Set Space := convexHull ℝ (reducedBeePts L)

/-! ## 12-VIII and 12-IX: a half of the truncated octahedron, a third of 16-I -/

/-- the truncated octahedron: corners the permutations of `(0, ±1, ±2)` -/
def truncOct : Set Space := convexHull ℝ {pt ![nr 2, 1, 0], pt ![nr 2, 0, 1], pt ![nr 2, 0, -1], pt ![nr 2, -1, 0], pt ![-nr 2, 1, 0], pt ![-nr 2, 0, 1], pt ![-nr 2, 0, -1], pt ![-nr 2, -1, 0], pt ![1, nr 2, 0], pt ![0, nr 2, 1], pt ![0, nr 2, -1], pt ![-1, nr 2, 0], pt ![1, -nr 2, 0], pt ![0, -nr 2, 1], pt ![0, -nr 2, -1], pt ![-1, -nr 2, 0], pt ![1, 0, nr 2], pt ![0, 1, nr 2], pt ![0, -1, nr 2], pt ![-1, 0, nr 2], pt ![1, 0, -nr 2], pt ![0, 1, -nr 2], pt ![0, -1, -nr 2], pt ![-1, 0, -nr 2]}

/-- **Goldberg's 12-VIII** (Goldberg's row for `0 < t < 1/2`): the half of the truncated octahedron by the plane through the
4-fold axis `z` with normal `(-t, 1, 0)`, the side `-t x + y ≥ 0` -/
def goldberg12VIII (t : ℝ) : Set Space := truncOct ∩ {z | t * z 0 - z 1 ≤ 0}

/-- Goldberg's 16-faced space-filler 16-I: the tetrahedron `(3, 3, 3), (3, -3, -3), (-3, 3, -3), (-3, -3, 3)` truncated at a
third of the edges, with cap apices `(2, 2, 2)` and its sign changes -/
def cell16 : Set Space := convexHull ℝ {pt ![-nr 3, -1, 1], pt ![-nr 3, 1, -1], pt ![-nr 2, -nr 2, nr 2], pt ![-nr 2, nr 2, -nr 2], pt ![-1, -nr 3, 1], pt ![-1, -1, nr 3], pt ![-1, 1, -nr 3], pt ![-1, nr 3, -1], pt ![1, -nr 3, -1], pt ![1, -1, -nr 3], pt ![1, 1, nr 3], pt ![1, nr 3, 1], pt ![nr 2, -nr 2, -nr 2], pt ![nr 2, nr 2, nr 2], pt ![nr 3, -1, -1], pt ![nr 3, 1, 1]}

/-- **Goldberg's 12-IX** (Goldberg's row on open ranges of `t` around `1/6` and `2/3`, and for `t < -1`): the part of 16-I
between the half-planes from the axis `(1, 1, 1)` through `d = (1 + t, t - 1, -2 t)` and through its turn
`(t - 1, -2 t, 1 + t)` (the boundary normals `(1, 1, 1) × d` and `(turn d) × (1, 1, 1)`, oriented towards the wedge) -/
def goldberg12IX (t : ℝ) : Set Space :=
  cell16 ∩ {z | 0 ≤ (nr 3 * t - 1) * z 0 + (-(nr 3 * t) - 1) * z 1 + nr 2 * z 2} ∩
    {z | 0 ≤ (nr 3 * t + 1) * z 0 + (-nr 2) * z 1 + (1 - nr 3 * t) * z 2}

end Dodecahedra

end GoldbergRevisited
