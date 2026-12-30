# Goldberg's Space-Filling Dodecahedra in Lean

A Lean 4 / Mathlib formalisation for Part VII of DICTO's *Goldberg's Space-Fillers Revisited: Knowns and Unknowns* (the
dodecahedra; paper in preparation).

**Known, new, and the question answered.** Michael Goldberg listed the known convex space-filling dodecahedra in *On the
dodecahedral space-fillers* (Geom. Dedicata 10 (1981) 79-89), 12-I to 12-X-0: honeycomb cells over parallelograms and
trapezoids, zonohedra, bee-cells, and parts of the truncated octahedron and of his 16-faced 16-I. New: a machine-checked
proof that the rebuilt families 12-II, 12-III, 12-VII (centred caps), 12-IV, 12-V (equal caps), 12-VI, 12-VI-0, 12-VIII and
12-IX **fill space for every member of the stated families**, under the strict definition of Parts I to VI (compact convex
body with non-empty interior, countably many isometric copies, cover, pairwise disjoint interiors, locally finite). 12-IV is
proved as a type: every zonotope of four segments in general position tiles by translations alone; it is not in general a
linear image of the rhombic dodecahedron (the zone vectors of the rhombic dodecahedron sum to zero, a relation every linear
map keeps and a lengthened zone breaks).

This entry extends DICTO's Part I to Part VI entries: the definitions and library are carried over unchanged (the library is
that of the Part IV entry, with the Part VI module `P6Bee0.lean` copied unchanged); the Part I and II definitions open the
definitions block of `Challenge.lean`, the Part VII definitions follow in the namespace `GoldbergRevisited.Dodecahedra`
(copied word for word in `GoldbergRevisited/Statement7.lean`).

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code); see `formalization.yaml`, section
`automation`.

## The result

21 theorems in `Challenge.lean` (statements, `sorry`) and `Solution.lean` (proofs from the library):

- `goldberg12Honey_eqCaps_fillsSpace`: 12-II, 12-III, 12-VII with centred caps of equal rise, and their -0 forms (`H = 0`).
- `goldberg12Honey_eqCaps_image`: the same cells: every invertible linear image.
- `goldberg12Honey_fillsSpace`: 12-II, 12-III, 12-VII with centred caps of any rises `rt, rb > 0` (`H > 0`).
- `goldberg12Honey_centralHalf`: every half by a plane through the centre of a centred equal-caps honeycomb cell.
- `goldberg12IV_fillsSpace`: 12-IV as drawn: the rhombic dodecahedron with one zone lengthened by any factor `lam > 0`.
- `goldberg12IV_image`: the same: every invertible linear image.
- `goldberg12IV_zono_fillsSpace`: 12-IV in normal form: the cube swept along any `w = (p, q, r)` with positive coordinates.
- `goldberg12IV_zono4_image`: 12-IV, the type: the zonotope of `g₁, g₂, g₃` (independent) and `g₄ = a g₁ + b g₂ + c g₃`, `a, b, c > 0`, and every invertible linear image.
- `goldberg12V_fillsSpace`: 12-V: every trapezoidal honeycomb cell with equal caps.
- `goldberg12VI_fillsSpace`: 12-VI: every double bee-cell `0 < d < L`.
- `goldberg12VI_image`: the same: every invertible linear image.
- `goldberg12VI0_fillsSpace`: 12-VI-0: every reduced double bee-cell.
- `goldberg12VI0_image`: the same: every invertible linear image.
- `goldberg12VIII_fillsSpace`: 12-VIII: the half of the truncated octahedron by the plane through the 4-fold axis with normal `(-t, 1, 0)`, every `t`.
- `goldberg12IX_fillsSpace`: 12-IX: the third of 16-I between half-planes at 120 degrees from its 3-fold axis, every `t`.
- `goldberg12X0_faces`, `goldberg12X_faces`: 12-X-0 and 12-X (inner point `(1/4, 1/2, 1/4)`; 12-X with `d/L = 2/3`), every height: corners, faces, edges and Goldberg's face and corner counts.
- `goldberg12X0_union`, `goldberg12X_union`: each is the union of four congruent copies of Part IV's 7-XXIX (12-X-0) or 7-XXIX-1 (12-X), with disjoint interiors.
- `goldberg12X0_fillsSpace`, `goldberg12X_fillsSpace`: each fills space.
- `goldberg12X0_median_faces`, `goldberg12X0_median_union`, `goldberg12X0_median_fillsSpace`, `goldberg12X_median_faces`, `goldberg12X_median_union`, `goldberg12X_median_fillsSpace`: the same for every member on the median, inner point `(f, 1 - 2f, f)`: union and filling for `0 < f ≤ 1/2`, face data for `0 < f < 1/2`, every height and, for 12-X, every `0 < d < L` (the `f = 1/4` theorems above are kept; they are the members `f = 1/4`, `d = 2L/3`).

New modules: `Statement7.lean` (definitions), `P7Zono.lean` (12-IV: slabs, lattice gap, volume by four parallelepipeds),
`P7Halves.lean` (12-VIII, 12-IX), `P7Bee.lean` (12-VI, 12-VI-0), `P7Honey.lean` (honeycomb cells, central halves, 12-V), `P7Type3.lean` (a body kept by two perpendicular mirrors is the union of four quadrants; transfer by a linear map), `P7XFrame.lean` (the cube frame, where every corner and motion of 12-X is rational, and its map to the frame of the statements), `P7XCert0.lean`, `P7XCert1.lean` (tiling certificates), `P7XCut0.lean`, `P7XCut1.lean` (the union in the cube frame by two hull cuts), `P7XFace0.lean`, `P7XFace1.lean` (face data), `P7X0.lean`, `P7X1.lean` (12-X-0 and 12-X in the frame of the statements), `P7XControl.lean` (control: the four pieces with the wrong gap `H/4` give a certificate that fails); for every member on the median: `P7XMedGen.lean` (general lemmas: a tiling whose tiles fall into groups of four gives a tiling by the unions; a hull kept by a mirror is cut by the mirror plane into the hull of the corners on one side and their feet), `P7XMedTile.lean` (the pinwheel tiling of Part IV's piece with mirrored layers), `P7XMedCut.lean` (the union of four pieces is the hull of its fourteen corners), `P7XMedFill.lean` (the grouping table, the union tiles space, the frame of the statements), `P7XMedFace1.lean`, `P7XMedFace0.lean` (face data with polynomial planes), `P7XMedControl.lean` (control: the hull with the wrong gap `2g` is not the union of the same four pieces; positive twin `mx_union`).

## Not formalised

12-I (the cube capped by square pyramids on two opposite faces: not taken up in this entry); the honeycomb cells 12-II, 12-III, 12-VII and their -0 forms whose caps cross off the centre of the parallelogram (the Python study allows them; no tiling is proved, in Lean or in Python), and the -0 forms (H = 0) with unequal caps (the library's unequal-caps tiling needs a prism of positive height); 12-V with unequal caps and 12-V-0 (the library's trapezoid family has equal caps; one 12-V-0 member is proved in the Part V library, which is a separate copy of the Part IV library and is not carried here); 12-X and 12-X-0 with the inner point off the median from E2, and the end f = 0 of the median (the inner point at a corner of the triangle) (the theorems cover every inner point (f, 1 - 2f, f) on the median: union of four copies of Part IV's 7-XXIX or 7-XXIX-1 and filling for 0 < f <= 1/2, face data for 0 < f < 1/2, at every height and, for 12-X, every ratio 0 < d/L < 1); the face counts and face kinds of every piece other than 12-X and 12-X-0 (exact Python checks of the study, newtypes_check.py and the per-symbol scripts); the identification of each rebuilt solid with Goldberg's drawing (drawing fits of the study); the ranges of the parameters for which a piece has exactly twelve faces (the theorems hold for every member of the stated families; the extra members are other convex solids); whether Goldberg's list is complete (open).

## Checking

`lake build` builds the library, `Challenge` and `Solution`; `python3 scripts/compare_statements.py Challenge.lean
Solution.lean .` checks that the statements agree word for word and that the definitions block is the library's; the
comparator (`comparator.json`) is the final judge. Every theorem depends only on `propext`, `Classical.choice` and
`Quot.sound`. `lake env lean scripts/Axioms.lean > axioms.txt` regenerates the axioms log `axioms.txt` (every compared
theorem and the controls).

Submission, when the author decides: <https://submit.palomar-registry.org/>.
