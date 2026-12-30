module
public import Mathlib
@[expose] public section
/-!
# Goldberg Revisited, Part VII: Goldberg's space-filling dodecahedra (statements)

**What "fills space" means here** (as in Parts I to VI). `IsTiling P g` (for a family `g : ι → Space ≃ᵃⁱ[ℝ] Space` of
isometries of Euclidean 3-space) says: `P` is a convex body (compact, convex, with non-empty interior); the index type
is countable; the copies `g i '' P` cover space; they have pairwise disjoint interiors; and they are locally finite.
`FillsSpace P` says that some such family exists.

**The pieces.** M. Goldberg, "On the dodecahedral space-fillers", Geom. Dedicata 10 (1981) 79-89, the table of the known
convex space-filling dodecahedra, 12-I to 12-X-0. Each piece is the convex hull of its corners, or the part of a parent solid
cut off by planes through its centre, rebuilt from Goldberg's constructions (definitions in the namespace
`GoldbergRevisited.Dodecahedra` below). Families are stated for every member the proof covers: the honeycomb cells 12-II,
12-III, 12-VII over every parallelogram with centred caps (equal caps also for the -0 forms), 12-IV (every lengthening of a
zone of the rhombic dodecahedron, and every zonotope of four segments in general position), 12-V with equal caps, 12-VI and
12-VI-0 (with every linear image), and the half 12-VIII and the third 12-IX for every plane of their families. 12-X-0 and 12-X (Goldberg's reduced and
modified type-3 hexagonal prisms) are stated at his drawn inner point `(1/4, 1/2, 1/4)` for every height (12-X with
`d/L = 2/3`), and for every inner point `(f, 1 - 2f, f)` on the median from `E₂` (every height and, for 12-X, every
`0 < d < L`): their face data, each as the union of four congruent copies of Part IV's piece `pinTri`, and filling space. The
definitions block begins with the Part I and Part II definitions, unchanged, because the statements use `Space`,
`FillsSpace` and helpers from them.
-/

namespace GoldbergRevisited

open Set

/-- Euclidean 3-space -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- `P` is a convex body: compact, convex, with non-empty interior -/
def IsConvexBody (P : Set Space) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty

/-- **the isometric copies `g i '' P` tile space**: (d) `P` is a convex body (compact, convex, non-empty
interior), the index type is countable, and the copies (a) cover space, (b) have pairwise disjoint interiors, and
(c) are locally finite: every bounded set meets only finitely many of them -/
def IsTiling {ι : Type} (P : Set Space) (g : ι → Space ≃ᵃⁱ[ℝ] Space) : Prop :=
  IsConvexBody P ∧ Countable ι ∧ (⋃ i, g i '' P) = univ ∧
    (Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) ∧
    ∀ B : Set Space, Bornology.IsBounded B → {i | (g i '' P ∩ B).Nonempty}.Finite

/-- **`P` fills space**: some family of isometric copies of `P` (rotations, reflections, translations) is a
tiling in the sense of `IsTiling` -/
def FillsSpace (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g

/-- the translation of space by the integer vector `x` -/
noncomputable def intShift (x : Fin 3 → ℤ) : Space ≃ᵃⁱ[ℝ] Space :=
  AffineIsometryEquiv.constVAdd ℝ Space (WithLp.toLp 2 fun i => (x i : ℝ))

/-- the centre pyramid of the unit cube: the convex hull of the face `z = 0` of `[0,1]³` and the centre -/
def cubePyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-II-0 (trapezoidal pyramid) with rhombus half-diagonals `p`, `q` and slope `s` -/
def goldberg5II0 (p q s : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 3 * (s * p)], !₂[0, q, 2 * (s * p)]}

/-- Goldberg's 5-III (rhombic pyramid): the centre pyramid on one face of the rhombohedron with edge vectors
`(r, s, s)`, `(s, r, s)`, `(s, s, r)` -/
def goldberg5III (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r, s, s], !₂[r + s, r + s, 2 * s], !₂[s, r, s],
    !₂[(r + 2 * s) / 2, (r + 2 * s) / 2, (r + 2 * s) / 2]}

/-- the TRD trapezoid pyramid, in Euclidean coordinates -/
def trdTrapezoidPyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, -(√3 / 3), -(√6 / 12)], !₂[0, -(√3 / 3), √6 / 12],
    !₂[1 / 2, -(√3 / 6), -(√6 / 6)], !₂[1 / 2, -(√3 / 6), √6 / 6]}

/-- Goldberg's 5-IV (rhombic pyramid, one third of a rhombohedron): apex the 3-fold vertex `0` of the rhombohedron
with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, over the face at the opposite vertex spanned from `(s, s, r)` -/
def goldberg5IV (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r + 2 * s, r + 2 * s, r + 2 * s], !₂[r + s, 2 * s, r + s], !₂[s, s, r],
    !₂[2 * s, r + s, r + s]}

/-- Goldberg's 5-V (truncated prism): half of the regular sphenoid Sommerville No. 1 -/
def goldberg5V : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[1 / 2, -1 / 2, 1 / 2]}

/-- Goldberg's 5-VI-0 (pyramid): half of 5-V, cut by the plane `x = y` through its 2-fold axis -/
def goldberg5VI0 : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-VII (truncated prism): half of 5-V, cut by its mirror plane `y = 0` -/
def goldberg5VII : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 0, 1 / 2], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 0, 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-I (triangular prism) with base `0, (b₁, 0, 0), (c₁, c₂, 0)` and lateral edge `(d₁, d₂, d₃)` -/
def goldberg5I (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, d₃], !₂[b₁ + d₁, d₂, d₃],
    !₂[c₁ + d₁, c₂ + d₂, d₃]}

/-- Goldberg's 5-II-1 (truncated prism): half of the rhombic prism with half-diagonals `p`, `q` between the planes
`z = s x` and `z = 2 h₀ - s x` -/
def goldberg5II1 (p q s h₀ : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 2 * h₀ + s * p], !₂[0, q, 2 * h₀],
    !₂[p, 0, 2 * h₀ - s * p]}

/-- Goldberg's 5-VI-1 (truncated prism): 5-V cut by the plane `x = k y` through its 2-fold axis -/
def goldberg5VI1 (k : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[k / 2, 1 / 2, 1 / 2], !₂[-(k / 2), -1 / 2, 1 / 2]}

/-- Goldberg's 5-VIII-1 (truncated prism, a quarter of a trapezoidal prism); `c = cot θ` -/
def goldberg5VIII1 (h c W : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[W / 2 - h * c / 2, 0, 0],
    !₂[W / 2 + h * c / 2, h, 0], !₂[W / 2 - h * c / 2, 0, h]}

/-- Goldberg's 5-VIII-0 (trapezoidal pyramid): 5-VIII-1 with `W = 3 h c` -/
def goldberg5VIII0 (h c : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[h * c, 0, 0], !₂[2 * (h * c), h, 0]}

/-- Goldberg's 5-IX (trapezoidal pyramid): half of the centre pyramid of a cube -/
def goldberg5IX (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 1 - a, -1], !₂[1, a - 1, -1], !₂[0, 0, 0], !₂[-1, -1, -1], !₂[1, -1, -1]}

/-- Goldberg's 5-X (trapezoidal pyramid): half of a special 5-IV -/
def goldberg5X (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1 - t, 1 + t, 1 - t], !₂[1 + t, 1 - t, t - 1], !₂[0, 0, 0], !₂[0, 2, 0], !₂[1, 1, -1]}

/-- Goldberg's 5-XI (truncated pyramid): half of the family-1 tetrahedron -/
def goldberg5XI (a l : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[(1 - l) / 2, (1 - l) * √3 / 2, 2 * a * (1 - l)], !₂[0, 0, 3 * a / 2],
    !₂[1, 0, a], !₂[3 / 4, √3 / 4, 3 * a / 2], !₂[1 - l, 0, a + 2 * a * l]}

/-- Goldberg's 5-XII (truncated prism): the augmented family-1 tetrahedron -/
def goldberg5XII (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, 3 * a + h], !₂[1, 0, a + h],
    !₂[1 / 2, √3 / 2, 2 * a + h]}

/-- Goldberg's 5-XIII-1 (truncated prism): half of 5-XII -/
def goldberg5XIII1 (a h k : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2],
    !₂[1, 0, a + h - k], !₂[1 / 2, √3 / 2, 2 * a + k]}

/-- Goldberg's 5-XIII-0 (trapezoidal pyramid): 5-XIII-1 with `k = 0` -/
def goldberg5XIII0 (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2], !₂[1, 0, a + h]}

/-- Goldberg's 5-XIV-1 (truncated prism): three per 120-degree screw period of an equilateral prism -/
def goldberg5XIV1 (p q f : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q + f],
    !₂[1, 0, 2 * p + 2 * q + f], !₂[1 / 2, √3 / 2, p + q + f]}

/-- Goldberg's 5-XIV-0 (trapezoidal pyramid): 5-XIV-1 with `f = 0` -/
def goldberg5XIV0 (p q : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q], !₂[1, 0, 2 * p + 2 * q]}

/-- Goldberg's 6-I (quadrilateral prism): base `0, (b₁, 0, 0), (c₁, c₂, 0), (d₁, d₂, 0)`, lateral edge `(e₁, e₂, e₃)` -/
def goldberg6I (b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, 0], !₂[e₁, e₂, e₃], !₂[b₁ + e₁, e₂, e₃],
    !₂[c₁ + e₁, c₂ + e₂, e₃], !₂[d₁ + e₁, d₂ + e₂, e₃]}

/-- Goldberg's 6-II-0 (truncated rhombic prism, 11 edges): rhombus half-diagonals `p`, `q`, slope `s` -/
def goldberg6II0 (p q s : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[0, -q, 0], !₂[-p, 0, 3 * (s * p)],
    !₂[0, q, 2 * (s * p)], !₂[0, -q, 2 * (s * p)]}

/-- Goldberg's 6-II-1 (truncated rhombic prism, 12 edges): rhombus half-diagonals `p`, `q`, slope `s`, height `h` -/
def goldberg6II1 (p q s h : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[0, -q, 0], !₂[-p, 0, h + s * p],
    !₂[0, q, h], !₂[p, 0, h - s * p], !₂[0, -q, h]}

/-- Goldberg's 6-III-1 (truncated prism, 12 edges): half of the isosceles trapezoidal prism with half-widths `x₀`
(at `z = 0`) and `X` (at `z = H`) and depth `2 m`, cut by the plane `x = k y` -/
def goldberg6III1 (X x₀ H m k : ℝ) : Set Space :=
  convexHull ℝ {!₂[k * m, m, 0], !₂[-(k * m), -m, 0], !₂[-(k * m), -m, H], !₂[k * m, m, H], !₂[x₀, m, 0],
    !₂[x₀, -m, 0], !₂[X, -m, H], !₂[X, m, H]}

/-- Goldberg's 6-III-0 (truncated prism, 11 edges): 6-III-1 with `k = x₀ / m`, the cutting plane through the diagonal of
the narrow face `z = 0` -/
def goldberg6III0 (X x₀ H m : ℝ) : Set Space :=
  convexHull ℝ {!₂[x₀, m, 0], !₂[-x₀, -m, 0], !₂[-x₀, -m, H], !₂[x₀, m, H], !₂[x₀, -m, 0], !₂[X, -m, H],
    !₂[X, m, H]}

/-- Goldberg's 6-IV-1 (truncated square prism, 12 edges): one twist segment -/
def goldberg6IV1 (α β t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β], !₂[1, 1, α - β + t],
    !₂[-1, 1, α + β + t], !₂[-1, -1, -α + β + t], !₂[1, -1, -α - β + t]}

/-- Goldberg's 6-IV-0 (truncated square prism, 11 edges): one twist segment with `t = 2 α` -/
def goldberg6IV0 (α β : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β], !₂[1, 1, 3 * α - β],
    !₂[-1, 1, 3 * α + β], !₂[-1, -1, α + β]}

/-- Goldberg's 6-V-1 (truncated square prism, 12 edges): two twist segments -/
def goldberg6V1 (α β t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β],
    !₂[1, 1, -α - β + 2 * t], !₂[-1, 1, α - β + 2 * t], !₂[-1, -1, α + β + 2 * t], !₂[1, -1, -α + β + 2 * t]}

/-- Goldberg's 6-V-0 (truncated square prism, 11 edges): two twist segments with `t = α + β` -/
def goldberg6V0 (α β : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β],
    !₂[-1, 1, 3 * α + β], !₂[-1, -1, 3 * α + 3 * β], !₂[1, -1, α + 3 * β]}

/-- Goldberg's 6-XVIII (truncated pentagonal prism, 12 edges, 1/2 of a prism): the prism with lateral vector
`(dx, 0, L)` over the house pentagon `(w, 0)`, `(w, b)`, `(0, b + c)`, `(-w, b)`, `(-w, 0)`, halved through its 2-fold axis (the
line `x = dx / 2`, `z = L / 2`) by the plane through the wall edge `x = -w` of the bottom pentagon and the wall edge
`x = dx + w` of the top pentagon; the part containing the bottom pentagon -/
def goldberg6XVIII (w b c L dx : ℝ) : Set Space :=
  convexHull ℝ {!₂[w, 0, 0], !₂[dx + w, 0, L], !₂[-w, 0, 0], !₂[w, b, 0], !₂[dx + w, b, L], !₂[-w, b, 0],
    !₂[0, b + c, 0], !₂[dx / 2, b + c, L / 2]}

/-- Goldberg's 6-VI (double triangular pyramid, 1/4 of a cube) -/
def goldberg6VI : Set Space :=
  convexHull ℝ {!₂[1, 1, 1], !₂[-1, 1, 1], !₂[1, -1, 1], !₂[1, 1, -1], !₂[0, 0, 0]}

/-- Goldberg's 6-VII (ungulated quadrilateral prism, 1/6 of the rhombohedron with edge vectors `(r, s, s)`,
`(s, r, s)`, `(s, s, r)`) -/
def goldberg6VII (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r, s, s], !₂[r + s / 2, r / 2 + s, 3 * s / 2],
    !₂[r / 2 + s, r + s / 2, 3 * s / 2], !₂[r + s / 2, r / 4 + 5 * s / 4, r / 4 + 5 * s / 4],
    !₂[r / 4 + 5 * s / 4, r + s / 2, r / 4 + 5 * s / 4], !₂[r / 2 + s, r / 2 + s, r / 2 + s]}

/-- Goldberg's 6-X (ungulated quadrilateral pyramid, 1/3 of a rhombohedron): the rhombohedron with edge vectors
`(r, s, s)`, `(s, r, s)`, `(s, s, r)` cut by three half-planes at 120 degrees about its 3-fold axis, the first through
the direction `d = (1, a, -1 - a)` (coefficients in the parent's edge basis `(r, s, s)`, `(s, r, s)`, `(s, s, r)`; in ambient coordinates the half-plane
runs along `(r - s) (1, a, -1 - a)`) -/
def goldberg6X (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r + s, r + s, 2 * s],
    !₂[(a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2), 3 * s * (a + 1) / (a + 2)],
    !₂[r + 2 * s, r + 2 * s, r + 2 * s],
    !₂[3 * s * (a + 1) / (a + 2), (a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2)]}

/-- Goldberg's 6-VIII (ungulated quadrilateral pyramid, 1/6 of a rhombohedron): the half of the rhombohedron with edge
vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)` at its 3-fold vertex `0` cut by three half-planes about the axis, the
first through `d = (1, a, -1 - a)` (coefficients in the parent's edge basis `(r, s, s)`, `(s, r, s)`, `(s, s, r)`; in ambient coordinates the half-plane
runs along `(r - s) (1, a, -1 - a)`) -/
def goldberg6VIII (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r / 2 + s, r + s / 2, 3 * s / 2],
    !₂[(a * r / 2 + a * s + r + s / 2) / (a + 1), (a * r + a * s / 2 + r / 2 + s) / (a + 1), 3 * s / 2],
    !₂[3 * s / 2, r + s / 2, r / 2 + s],
    !₂[3 * s / 2, (a * r / 2 + a * s + r + s / 2) / (a + 1), (a * r + a * s / 2 + r / 2 + s) / (a + 1)],
    !₂[r / 2 + s, r / 2 + s, r / 2 + s]}

/-- Goldberg's 6-IX (double triangular pyramid, 1/12 of a cube) -/
def goldberg6IX : Set Space :=
  convexHull ℝ {!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 0]}

/-- Goldberg's 6-XI (double triangular pyramid, 1/4 of the space-filling octahedron): the double pyramid over the
square `[-1, 1]²` with apexes `(0, 0, ±1)` cut by the two perpendicular planes through its axis with directions
`(1, m)` and `(-m, 1)` -/
def goldberg6XI (m : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, 0], !₂[1, m, 0], !₂[0, 0, 1], !₂[0, 0, -1], !₂[-m, 1, 0]}

/-- Goldberg's 6-XII (truncated quadrilateral pyramid, 1/24 of a truncated octahedron) -/
def goldberg6XII : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 1, 2], !₂[0, 0, 2], !₂[1, 1, 1], !₂[-1, 1, 1], !₂[1 / 2, 1 / 2, 2],
    !₂[-1 / 2, 1 / 2, 2], !₂[0, 3 / 2, 3 / 2]}

/-- Goldberg's 6-XIII (ungulated quadrilateral pyramid, 1/12 of the 16-faced space-filler) -/
def goldberg6XIII : Set Space :=
  convexHull ℝ {!₂[1 / 2, 3 / 2, -1 / 2], !₂[-1 / 2, 3 / 2, 1 / 2], !₂[1, 1, -1 / 2], !₂[-1 / 2, 1, 1],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[-1, 1, 1], !₂[0, 0, 0]}

/-- Goldberg's 6-XIV (ungulated quadrilateral pyramid, 11 edges, 1/12 of the 16-faced space-filler): the seven-faced
part over one hexagon cut by half-planes from `d = (-1, 1 + a, -a)` not cutting the small triangles (`d` in the
edge basis of the parent rhombohedron `(-1, 1, 1)`, `(1, -1, 1)`, `(1, 1, -1)`, before the swap of `y` and `z`; in the
coordinates below the first half-plane passes through the corner `(3/2, a + 1/2, -a - 1/2)`) -/
def goldberg6XIV (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[3 / 2, 1 / 2, -1 / 2], !₂[3 / 2, a + 1 / 2, -a - 1 / 2], !₂[1 / 2, 3 / 2, -1 / 2],
    !₂[-a - 1 / 2, 3 / 2, a + 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[0, 0, 0]}

/-- Goldberg's 6-XV (doubly truncated prism, 1/2 of 5-XII): 5-XII cut through its axis Y-Y by the plane meeting the
line of `CF` at height `ζ` (`A = (0, 0, 0)`, `B = (1, 0, a)`, `C = (1/2, √3/2, 2a)` the lower corners of `goldberg5XII a h`
and `D, E, F` the corners above them; Y-Y the 2-fold axis through the midpoint of `AD`; the part containing `A`, `C`, `F`); each corner `(u, v, z)` of the equilateral-prism frame is written as
`(u + v/2, √3/2 · v, z)` -/
def goldberg6XV (a h ζ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, (3 * a + h) / 2], !₂[1 / 2, √3 / 2, 2 * a], !₂[1 / 2, √3 / 2, 2 * a + h],
    !₂[(3 * a + h) / (2 * ζ - a - h) / 2, √3 / 2 * ((3 * a + h) / (2 * ζ - a - h)),
      (3 * a + h) / (2 * ζ - a - h) * (2 * ζ - 2 * a - h)],
    !₂[(3 * a + h) / (2 * ζ - a - h), 0, a * ((3 * a + h) / (2 * ζ - a - h))],
    !₂[(2 * a - ζ) / (4 * a + h - 2 * ζ) + (2 * a + h - ζ) / (4 * a + h - 2 * ζ) / 2,
      √3 / 2 * ((2 * a + h - ζ) / (4 * a + h - 2 * ζ)), a * (6 * a + 2 * h - 3 * ζ) / (4 * a + h - 2 * ζ)],
    !₂[(2 * a + h - ζ) / (4 * a + h - 2 * ζ) + (2 * a - ζ) / (4 * a + h - 2 * ζ) / 2,
      √3 / 2 * ((2 * a - ζ) / (4 * a + h - 2 * ζ)),
      (a * (3 * a + h - ζ) + (a + h) * (3 * a + h - 2 * ζ)) / (4 * a + h - 2 * ζ)]}

/-- Goldberg's 6-XVI (double triangular pyramid, the clam) -/
def goldberg6XVI : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 1, 1], !₂[0, 0, 1 / 2], !₂[0, 1 / 2, 0]}

/-- Goldberg's 6-XVII (ungulated quadrilateral pyramid, 1/2 of the clam): the clam cut through its axis by the plane
with normal `(1, t, -t)` -/
def goldberg6XVII (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 0, 0], !₂[0, 0, 0], !₂[t / (t + 2), 0, 1 / (t + 2)], !₂[0, 1 / 2, 0],
    !₂[-t / (t + 2), 1 / (t + 2), 0], !₂[0, 1, 1]}

/-- Goldberg's 6-XIX (ungulated triangular prism, 1/2 of a prism): the prism with lateral vector `(dx, 0, L)` over the
isosceles triangle `(±w, 0)`, `(0, c)`, cut through its axis by the plane meeting the ends at `x = -e` and `x = dx + e` -/
def goldberg6XIX (w c L dx e : ℝ) : Set Space :=
  convexHull ℝ {!₂[w, 0, 0], !₂[dx + w, 0, L], !₂[-e, 0, 0], !₂[dx + e, 0, L], !₂[0, c, 0], !₂[dx / 2, c, L / 2],
    !₂[dx + e, c * (w - e) / w, L], !₂[-e, c * (w - e) / w, 0]}

/-- Goldberg's 6-XX (double triangular pyramid, 1/2 of the diamond-seven) -/
def goldberg6XX : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1], !₂[0, 1, 1], !₂[0, 1 / 2, 0]}

/-- 6-XX-0, **our reconstruction** (no construction in Goldberg's text): 6-XX scaled by `lam` along `y` (`lam = 1` is
6-XX) -/
def goldberg6XX0 (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1], !₂[0, lam, 1], !₂[0, lam / 2, 0]}

/-- Goldberg's 6-XXI (1980; frustum of a rhombic pyramid): one third of the seven-cube cluster, scaled by `lam`
along `x = y = z` -/
def goldberg6XXI (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[2 * lam / 3 + 4 / 3, 2 * lam / 3 - 2 / 3, 2 * lam / 3 - 2 / 3],
    !₂[4 * lam / 3 + 2 / 3, 4 * lam / 3 + 2 / 3, 4 * lam / 3 - 4 / 3],
    !₂[2 * lam / 3 - 2 / 3, 2 * lam / 3 + 4 / 3, 2 * lam / 3 - 2 / 3], !₂[lam, lam, lam],
    !₂[4 * lam / 3 + 2 / 3, 4 * lam / 3 - 1 / 3, 4 * lam / 3 - 1 / 3],
    !₂[5 * lam / 3 + 1 / 3, 5 * lam / 3 + 1 / 3, 5 * lam / 3 - 2 / 3],
    !₂[4 * lam / 3 - 1 / 3, 4 * lam / 3 + 2 / 3, 4 * lam / 3 - 1 / 3]}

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

/-! ## 12-X and 12-X-0: the modified type-3 hexagonal prisms -/

/-- the point with barycentric weights `(1 - w₂ - w₃, w₂, w₃)` in the equilateral triangle `E₁ = (0, 0)`, `E₂ = (1, 0)`,
`E₃ = (1/2, -√3/2)`, at height `z` -/
noncomputable def triPt (w₂ w₃ z : ℝ) : Space := pt ![w₂ + w₃ / nr 2, -(√(nr 3) * w₃ / nr 2), z]

/-- the fourteen corners of the modified type-3 hexagonal prism (`p7_x.py`, `solid(P, L, d)`): the triangle corners `E₁, E₂, E₃`
at `±L`; the reflections `O₁₂, O₂₃, O₃₁` of the point `P = (1 - b - c, b, c)` inside the triangle in the sides (barycentric
`(a + c, b + c, -c)`, `(-a, b + a, c + a)`, `(a + b, -b, c + b)`, `a = 1 - b - c`) at `±(L - d)`; `P` at `±(L + d)` -/
def type3Pts (b c L d : ℝ) : Set Space :=
  {triPt 0 0 L, triPt 1 0 L, triPt 0 1 L, triPt 0 0 (-L), triPt 1 0 (-L), triPt 0 1 (-L),
    triPt (b + c) (-c) (L - d), triPt (1 - c) (1 - b) (L - d), triPt (-b) (c + b) (L - d),
    triPt (b + c) (-c) (-(L - d)), triPt (1 - c) (1 - b) (-(L - d)), triPt (-b) (c + b) (-(L - d)),
    triPt b c (L + d), triPt b c (-(L + d))}

/-- **Goldberg's 12-X** (`0 < d < L`) **and 12-X-0** (`d = L`), the modified type-3 hexagonal prism and the reduced one: the
prism over Kershner's type-3 hexagon `E₁ O₁₂ E₂ O₂₃ E₃ O₃₁`, each cap the three kites `P Eᵢ Oᵢⱼ Eⱼ`, the bottom the mirror image -/
def goldberg12X (b c L d : ℝ) : Set Space := convexHull ℝ (type3Pts b c L d)

/-- the corners of Part III's triangular pinwheel piece as Part IV states it (`Hepta7XXIX.lean`, `pin3HPts f g H`) -/
def pinTriPts (f g H : ℝ) : Set Space :=
  {pt ![1 - nr 3 * f / nr 2, √(nr 3) * f / nr 2, -H],
    pt ![nr 3 * f / nr 2 - 1 / nr 2, √(nr 3) * f / nr 2 - √(nr 3) / nr 2, -H], pt ![0, 0, 0], pt ![1, 0, 0],
    pt ![1 - nr 3 * f / nr 2, -(√(nr 3) * f / nr 2), H], pt ![1, 0, -H - g],
    pt ![1 - nr 3 * f / nr 2, √(nr 3) * f / nr 2, -H - g],
    pt ![nr 3 * f / nr 2 - 1 / nr 2, √(nr 3) * f / nr 2 - √(nr 3) / nr 2, -H - g], pt ![0, 0, -H - g]}

/-- **Part IV's 7-XXIX** (`g = 0`) **and 7-XXIX-1** (`g > 0`): a sixth of the equilateral triangular prism of circumradius 1
and height `2 H` cut by the pinwheel at fraction `f`, with the quadrilateral prism of length `g` under its base (`pin3H f g H`) -/
def pinTri (f g H : ℝ) : Set Space := convexHull ℝ (pinTriPts f g H)

/-- the dot product `n · v` -/
def dot3 (n v : Space) : ℝ := n 0 * v 0 + n 1 * v 1 + n 2 * v 2

/-- **face data** (Part IV's `Octahedra.FaceData`, with `dot3` for the scalar product): `P` is the convex hull of `nv` distinct
corners `V i`; the `nf` planes `(N j).1 · z = (N j).2` have every corner on the side `≤`; `I i j` says exactly which corners lie
on which plane; each plane carries three corners that are not on a line (a face), each corner lies on at least three planes (a
vertex), and distinct planes carry distinct corner sets. An edge is a pair of planes sharing two corners: there are `ne`, and
`nv - ne + nf = 2`. `fs` lists `(k, number of faces with k corners)` and `vs` lists `(k, number of corners on k faces)`, each
complete; read from the largest `k` down, these are Goldberg's face-vertex formula. -/
def FaceData (P : Set Space) (nv nf ne : ℕ) (fs vs : List (ℕ × ℕ)) : Prop :=
  ∃ (V : Fin nv → Space) (N : Fin nf → Space × ℝ) (I : Fin nv → Fin nf → Bool),
    P = convexHull ℝ (Set.range V) ∧ Function.Injective V ∧
    (∀ i j, dot3 (N j).1 (V i) ≤ (N j).2) ∧
    (∀ i j, dot3 (N j).1 (V i) = (N j).2 ↔ I i j = true) ∧
    (∀ j, (N j).1 ≠ 0) ∧
    (∀ j, ∃ a b c, I a j = true ∧ I b j = true ∧ I c j = true ∧ LinearIndependent ℝ ![V b - V a, V c - V a]) ∧
    (∀ i, 3 ≤ (Finset.univ.filter fun j => I i j = true).card) ∧
    (∀ j k, j ≠ k → ∃ i, I i j ≠ I i k) ∧
    (Finset.univ.filter fun p : Fin nf × Fin nf =>
      p.1 < p.2 ∧ 2 ≤ (Finset.univ.filter fun i => I i p.1 = true ∧ I i p.2 = true).card).card = ne ∧
    nv + nf = ne + 2 ∧
    (∀ q ∈ fs, (Finset.univ.filter fun j => (Finset.univ.filter fun i => I i j = true).card = q.1).card = q.2) ∧
    (∀ q ∈ vs, (Finset.univ.filter fun i => (Finset.univ.filter fun j => I i j = true).card = q.1).card = q.2) ∧
    (fs.map Prod.snd).sum = nf ∧ (vs.map Prod.snd).sum = nv

end Dodecahedra

-- END DEFINITIONS

namespace Dodecahedra

/-- **12-II, 12-III, 12-VII with centred caps of equal rise, and their -0 forms (`H = 0`)** -/
theorem goldberg12Honey_eqCaps_fillsSpace {u₀ u₁ v₀ v₁ H r : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 ≤ H) (hr : 0 < r) :
    FillsSpace (goldberg12Honey u₀ u₁ v₀ v₁ H r r 0 0 0 0) := by
  sorry

/-- **the same cells: every invertible linear image** -/
theorem goldberg12Honey_eqCaps_image {u₀ u₁ v₀ v₁ H r : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 ≤ H) (hr : 0 < r)
    (A : Space ≃L[ℝ] Space) : FillsSpace (A '' goldberg12Honey u₀ u₁ v₀ v₁ H r r 0 0 0 0) := by
  sorry

/-- **12-II, 12-III, 12-VII with centred caps of any rises `rt, rb > 0` (`H > 0`)** -/
theorem goldberg12Honey_fillsSpace {u₀ u₁ v₀ v₁ H rt rb : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 < H) (ht : 0 < rt)
    (hb : 0 < rb) : FillsSpace (goldberg12Honey u₀ u₁ v₀ v₁ H rt rb 0 0 0 0) := by
  sorry

/-- **every half by a plane through the centre of a centred equal-caps honeycomb cell** -/
theorem goldberg12Honey_centralHalf {u₀ u₁ v₀ v₁ H r : ℝ} (h : u₀ * v₁ - u₁ * v₀ ≠ 0) (hH : 0 ≤ H) (hr : 0 < r)
    {n : Space} (hn : n ≠ 0) : FillsSpace (goldberg12Honey u₀ u₁ v₀ v₁ H r r 0 0 0 0 ∩ {z | inner ℝ n z ≤ 0}) := by
  sorry

/-- **12-IV as drawn: the rhombic dodecahedron with one zone lengthened by any factor `lam > 0`** -/
theorem goldberg12IV_fillsSpace {lam : ℝ} (hl : 0 < lam) : FillsSpace (rdZone lam) := by
  sorry

/-- **the same: every invertible linear image** -/
theorem goldberg12IV_image {lam : ℝ} (hl : 0 < lam) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' rdZone lam) := by
  sorry

/-- **12-IV in normal form: the cube swept along any `w = (p, q, r)` with positive coordinates** -/
theorem goldberg12IV_zono_fillsSpace {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) : FillsSpace (zono p q r) := by
  sorry

/-- **12-IV, the type: the zonotope of `g₁, g₂, g₃` (independent) and `g₄ = a g₁ + b g₂ + c g₃`, `a, b, c > 0`, and every invertible linear image** -/
theorem goldberg12IV_zono4_image {g₁ g₂ g₃ : Space}
    (h : g₁ 0 * (g₂ 1 * g₃ 2 - g₂ 2 * g₃ 1) - g₁ 1 * (g₂ 0 * g₃ 2 - g₂ 2 * g₃ 0) + g₁ 2 * (g₂ 0 * g₃ 1 - g₂ 1 * g₃ 0) ≠ 0)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (A : Space ≃L[ℝ] Space) :
    FillsSpace (A '' zono4 g₁ g₂ g₃ (a • g₁ + b • g₂ + c • g₃)) := by
  sorry

/-- **12-V: every trapezoidal honeycomb cell with equal caps** -/
theorem goldberg12V_fillsSpace {a c T k : ℝ} (ha : a ≠ 0) (hc1 : 1 < c) (hc2 : c < 2) (hT : 0 < T) (hk : 0 < k) :
    FillsSpace (goldberg12V a c T k) := by
  sorry

/-- **12-VI: every double bee-cell `0 < d < L`** -/
theorem goldberg12VI_fillsSpace {L d : ℝ} (hd : 0 < d) (hdL : d < L) : FillsSpace (goldberg12VI L d) := by
  sorry

/-- **the same: every invertible linear image** -/
theorem goldberg12VI_image {L d : ℝ} (hd : 0 < d) (hdL : d < L) (A : Space ≃L[ℝ] Space) :
    FillsSpace (A '' goldberg12VI L d) := by
  sorry

/-- **12-VI-0: every reduced double bee-cell** -/
theorem goldberg12VI0_fillsSpace {L : ℝ} (hL : L ≠ 0) : FillsSpace (goldberg12VI0 L) := by
  sorry

/-- **the same: every invertible linear image** -/
theorem goldberg12VI0_image {L : ℝ} (hL : L ≠ 0) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' goldberg12VI0 L) := by
  sorry

/-- **12-VIII: the half of the truncated octahedron by the plane through the 4-fold axis with normal `(-t, 1, 0)`, every `t`** -/
theorem goldberg12VIII_fillsSpace (t : ℝ) : FillsSpace (goldberg12VIII t) := by
  sorry

/-- **12-IX: the third of 16-I between half-planes at 120 degrees from its 3-fold axis, every `t`** -/
theorem goldberg12IX_fillsSpace (t : ℝ) : FillsSpace (goldberg12IX t) := by
  sorry

/-- **12-X-0** (Goldberg's reduced modified type-3 hexagonal prism, inner point `(1/4, 1/2, 1/4)`, every height): 11 corners,
12 faces, 21 edges; six quadrilaterals and six triangles; nine corners on four faces and two on three -/
theorem goldberg12X0_faces {H : ℝ} (hH : 0 < H) :
    FaceData (goldberg12X (1 / 2) (1 / 4) H H) 11 12 21 [(4, 6), (3, 6)] [(4, 9), (3, 2)] := by
  sorry

/-- **12-X-0 is the union of four congruent copies of Part IV's 7-XXIX** (`f = 1/4`, height `2 H`), with disjoint interiors -/
theorem goldberg12X0_union {H : ℝ} (hH : 0 < H) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space, goldberg12X (1 / 2) (1 / 4) H H = ⋃ i, g i '' pinTri (1 / 4) 0 H ∧
      Pairwise fun i j => Disjoint (interior (g i '' pinTri (1 / 4) 0 H)) (interior (g j '' pinTri (1 / 4) 0 H)) := by
  sorry

/-- **12-X-0 fills space** -/
theorem goldberg12X0_fillsSpace {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg12X (1 / 2) (1 / 4) H H) := by
  sorry

/-- **12-X** (Goldberg's modified type-3 hexagonal prism, inner point `(1/4, 1/2, 1/4)`, `d / L = 2/3`, every height): 14
corners, 12 faces, 24 edges; twelve quadrilaterals; six corners on four faces and eight on three -/
theorem goldberg12X_faces {H : ℝ} (hH : 0 < H) :
    FaceData (goldberg12X (1 / 2) (1 / 4) (3 * H / 2) H) 14 12 24 [(4, 12)] [(4, 6), (3, 8)] := by
  sorry

/-- **12-X is the union of four congruent copies of Part IV's 7-XXIX-1** (`f = 1/4`, height `2 H`, gap `H / 2`), with
disjoint interiors -/
theorem goldberg12X_union {H : ℝ} (hH : 0 < H) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space, goldberg12X (1 / 2) (1 / 4) (3 * H / 2) H = ⋃ i, g i '' pinTri (1 / 4) (H / 2) H ∧
      Pairwise fun i j => Disjoint (interior (g i '' pinTri (1 / 4) (H / 2) H))
        (interior (g j '' pinTri (1 / 4) (H / 2) H)) := by
  sorry

/-- **12-X fills space** -/
theorem goldberg12X_fillsSpace {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg12X (1 / 2) (1 / 4) (3 * H / 2) H) := by
  sorry

/-- **12-X-0 with the inner point `(f, 1 - 2f, f)` on the median, every `0 < f < 1/2`, every height**: 11 corners, 12 faces,
21 edges; six quadrilaterals and six triangles; nine corners on four faces and two on three -/
theorem goldberg12X0_median_faces {f L : ℝ} (hf0 : 0 < f) (hf1 : f < 1 / 2) (hL : 0 < L) :
    FaceData (goldberg12X (1 - 2 * f) f L L) 11 12 21 [(4, 6), (3, 6)] [(4, 9), (3, 2)] := by
  sorry

/-- **12-X-0 on the median is the union of four congruent copies of Part IV's 7-XXIX** (every `0 < f ≤ 1/2`, height `2 L`),
with disjoint interiors -/
theorem goldberg12X0_median_union {f L : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hL : 0 < L) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space, goldberg12X (1 - 2 * f) f L L = ⋃ i, g i '' pinTri f 0 L ∧
      Pairwise fun i j => Disjoint (interior (g i '' pinTri f 0 L)) (interior (g j '' pinTri f 0 L)) := by
  sorry

/-- **12-X-0 on the median fills space** (every `0 < f ≤ 1/2`) -/
theorem goldberg12X0_median_fillsSpace {f L : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hL : 0 < L) :
    FillsSpace (goldberg12X (1 - 2 * f) f L L) := by
  sorry

/-- **12-X with the inner point `(f, 1 - 2f, f)` on the median, every `0 < f < 1/2`, every `0 < d < L`**: 14 corners,
12 faces, 24 edges; twelve quadrilaterals; six corners on four faces and eight on three -/
theorem goldberg12X_median_faces {f L d : ℝ} (hf0 : 0 < f) (hf1 : f < 1 / 2) (hd : 0 < d) (hdL : d < L) :
    FaceData (goldberg12X (1 - 2 * f) f L d) 14 12 24 [(4, 12)] [(4, 6), (3, 8)] := by
  sorry

/-- **12-X on the median is the union of four congruent copies of Part IV's 7-XXIX-1** (every `0 < f ≤ 1/2`, height `2 d`,
gap `L - d`), with disjoint interiors -/
theorem goldberg12X_median_union {f L d : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hd : 0 < d) (hdL : d < L) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space, goldberg12X (1 - 2 * f) f L d = ⋃ i, g i '' pinTri f (L - d) d ∧
      Pairwise fun i j => Disjoint (interior (g i '' pinTri f (L - d) d)) (interior (g j '' pinTri f (L - d) d)) := by
  sorry

/-- **12-X on the median fills space** (every `0 < f ≤ 1/2`, every `0 < d < L`) -/
theorem goldberg12X_median_fillsSpace {f L d : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hd : 0 < d) (hdL : d < L) :
    FillsSpace (goldberg12X (1 - 2 * f) f L d) := by
  sorry

end Dodecahedra

end GoldbergRevisited
