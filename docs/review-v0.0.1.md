# Review and independent verification of v0.0.1

**Release:** [`v0.0.1`](https://github.com/jkylearmstrong/SquarePeg/releases/tag/v0.0.1),
the merge of [PR #3](https://github.com/jkylearmstrong/SquarePeg/pull/3) into `main`.
**Date:** 2026-11-29. **Toolchain:** Lean 4.20.0, Mathlib `v4.20.0` (commit `c211948`,
now pinned in `lake-manifest.json`). **Machines:** Lean checks on GitHub's `ubuntu-latest`
runners (`.github/workflows/lean.yml`, run [46294744598](https://github.com/jkylearmstrong/SquarePeg/actions/runs/46294744598) on the PR, repeated on the `v0.0.1` tag); Python and
symbolic checks on a Linux x86-64 cloud machine with 4 cores and 15 GiB RAM (Python 3.13,
sympy, numpy) and in CI on Python 3.10, 3.12 and 3.13. The cloud machine could not fetch
the Mathlib cache (its network policy blocks `lakecache.blob.core.windows.net`), so every
Lean result below comes from CI, not from a local build.

This file is the written record for the pull request that carries it. It covers the checks
and their verdicts (§1–§2), a result-by-result verification of what the repository claims
(§3), the findings and what was fixed (§4), the finite-total-curvature manuscript and the
literature (§5), Hugelmeyer's hypothesis (§6), integration with upstream (§7), and how to
reproduce everything (§8). It was written to check the claims, not to restate them: each
row of §3 says what was recomputed and how.

## 1. Verdicts

| Check | Target | Result |
|---|---|---|
| Clean build (`lake build`) | v0.0.1 | **PASS** in CI; 51 `SquarePeg.*` modules plus the root, 0 errors, about 40 linter warnings (unused variables, `<;>` where `;` would do, no-op `congr 1`) |
| `sorry` / `admit` / `axiom` in source | v0.0.1 | **PASS**: none (`tests/test_lean_sources.py`, comment-aware scan) |
| Axiom audit of the compiled environment | every non-internal declaration of every `SquarePeg.*` module | **PASS**: 338 declarations (284 theorems) in 52 modules (the 51 plus the root); each depends only on `propext`, `Classical.choice`, `Quot.sound` |
| `lean4checker` replay (v4.20.0) | each of the 51 `SquarePeg.*` modules | **PASS**: every module's declarations re-checked by the kernel from the `.olean` files, about 3.5 s per module |
| Review lemmas (`scripts/lean/ReviewChecks.lean`) | finding #3 | **PASS**: `diagonal_line_exceptional`, `horizontal_line_regular` compile |
| `pytest` | v0.0.1 | **PASS**: 111 passed, 10 skipped (8 need `manim`, 2 archive scripts import files that were never recovered) |
| `scripts/review_checks.py` (independent re-checks, §2.3) | v0.0.1 | **PASS**: 22 of 22 |
| Literature check of the FTC manuscript | `research/final-ftc-manuscript.md` (upstream PR #45) | **Needs citation**: the cusp-free case is Theorem 32 of Cantarella–Denne–McCleary (§5) |
| General Square Peg conjecture | | **Not claimed** anywhere in the repository; nothing in the Lean library states it |

## 2. What was run, and what each step establishes

### 2.1 Build

`lean.yml` checks out the tag, restores the Mathlib cache with `lean-action`, and runs
`lake build`. Before this release the workflow ran `lake update` first because no
`lake-manifest.json` was committed, so each CI run resolved whatever `v4.20.0` of Mathlib and
its dependencies pointed to that day. The manifest is now committed, so the build is
reproducible to the commit.

### 2.2 Axiom audit and `lean4checker`

`lake build` shows that the elaborator accepted every proof. It does not show which axioms
each theorem uses, and a `sorry` hidden behind a macro or an `axiom` in a dependency would
not stop it. `scripts/lean/ReviewChecks.lean` runs the command `#audit_squarepeg_axioms`
against the compiled environment: for each module whose name starts with `SquarePeg`, it
takes every declaration (skipping compiler auxiliaries such as `_cstage2`), fails if any is an
`axiom`, and fails if `Lean.collectAxioms` reports anything other than `propext`,
`Classical.choice` and `Quot.sound`. A first version did not skip the compiler auxiliaries and
failed on names such as `SquarePeg.sideSq._cstage2`; those are code-generation artifacts, not
logical dependencies, and the audit now ignores them.

`lean4checker` (tag `v4.20.0`, built from source in CI) then replays each `SquarePeg.*`
module's declarations through the Lean kernel from the `.olean` files, independently of the
elaborator run that produced them. The heavier checks the Coxeter project used
(`lake check --paranoid`, `lake comparator`, nanoda, lean4lean) are not available for Lean
4.20; they arrive with later toolchains (§7.3).

### 2.3 Independent re-checks (`scripts/review_checks.py`)

None of these imports the `square_peg` package except the two marked "vs package", which
compare an independent computation with the package's answer. CI runs the script on Python
3.13.

| # | Check | Method | Result |
|---|---|---|---|
| 1 | Detector vanishes on parametrized squares | sympy | ok |
| 2 | Detector zero set is exactly the parametrized squares (the converse, not in Lean) | sympy linear solve | ok |
| 3 | Min width of a square over all directions = side | numpy, 200,001 directions | 1.000000000000 |
| 4 | Min width of a right isosceles triangle = s/√2 | numpy | 0.707106781187 |
| 5 | Manuscript §3: 4×4 Jacobian determinant = −(1+2k), k = 1/√3 | sympy | −1 − 2√3/3, ok |
| 6 | Equilateral triangle square side = 2√3 − 3 | sympy | ok |
| 7 | That square touches all three edges | sympy | ok |
| 8 | Manuscript §5: X ↦ (4U·X, 2JU·X) has \|det\| = 8\|U\|² | sympy | det = −8(u₁² + u₂²), ok |
| 9 | Manuscript §5: (2λ + tλ²) = 0 with \|λ\| < 1, 0 < t ≤ 1 forces λ = 0 | sympy | roots 0 and −2/t, ok |
| 10 | Manuscript §2: H/(1+e²) ≤ W_s ≤ H/(1−e²) | 4,000 random Lipschitz-e pairs, fixed-point iteration | worst violation 0 |
| 11 | Manuscript §4 ray model: L = (p−q)a/(1+pq) | sympy | ok |
| 12 | Manuscript §4 ray model: D = (p−q)L | sympy | D = a(p−q)²/(1+pq), ok |
| 13–15 | Round 24 expansion coefficient 2Cₙ − 1 + t, n = 2, 3, 4 | sympy integrals + numeric max | ok |
| 16 | Acute triangle (0,0),(4,0),(2,3): 3 squares | own exact edge-cell solver vs package | 3 and 3 |
| 17 | Obtuse triangle (0,0),(6,0),(1,1): 1 square | same | 1 and 1 |
| 18–20 | Needle triangle windings 2, 1, 0 at δ = 1/1000, 1/2000, 1/3000 | floating point, Euclidean signed distance as f (the package uses max of half-planes) | 2, 1, 0 |
| 21 | `BVPotential.signed_contact_ratio_bound` | 200,000 random admissible inputs | 0 violations |
| 22 | Line y = x has x-axis slope ratio 1, rotated ratio 0 | numpy | ok |

The earlier audit's spot checks (triangle Jacobian, angle-doubling bounds, Round 23 ellipse
arithmetic, equilateral side 2√3 − 3, cusp λ = 0 step) are rows 5–9 here, now scripted.

**A caution on rows 18–20.** The first floating-point attempt used a uniform grid and returned
0, −1, −2, then 1, 0, −1 on a finer grid: consistent differences, wrong values. One parameter
unit is one edge, so on the needle's 0.0014-long edge the chord at δ = 1/1000 is about 10⁻⁶
long, and G(t, δ) passes within 10⁻¹⁰ of the origin near the corners. Only a grid refined to
10⁻⁹ within 3δ of every corner, with adaptive subdivision of every step whose angle jumps by
more than 0.2, reproduces 2, 1, 0. The exact rational certificate in `square_peg.winding` is
the right tool here, and the agreement of two different defining functions (Hugelmeyer's
degree does not depend on f) is the independent confirmation.

## 3. Result-by-result verification

Status column: what the registry says, then this review's verdict.

| Registry id | Claim | Lean statement vs claim | Independent check | Verdict |
|---|---|---|---|---|
| `square_detector` | Squares satisfy the four detector equations | `square_detector_{Ax,Ay,Bx,By}_zero` state exactly this, for every (a, b, u, v) | §2.3 #1; the converse (#2) holds but is **not in Lean** | lean: **confirmed** |
| `side_length_nondegeneracy` | Sides u²+v², diagonals 2(u²+v²), zero iff (u, v) = 0 | `side01_sq` … `diagonal13_sq`, `sideSq_eq_zero_iff` match | algebraic identity | lean: **confirmed** |
| `survival_or_collapse` | Bounded parameters have a subsequence converging to a square or a total collapse | `parameterBox_survival_or_collapse` matches; `_or_coalescence` adds that all four corner sequences converge to the base point | read proof: Bolzano–Weierstrass in a box + case split | lean: **confirmed** |
| `noncollapsed_limit` | A uniform side bound δ > 0 on a closed curve gives a nondegenerate limit square | `noncollapsed_square_limit` matches (closed set C, convergent parameters) | read proof | lean: **confirmed**. Note the hypothesis is a closed set, not a Jordan curve: stronger, and fine |
| `polygon_squares` | Exact enumeration; acute 3, obtuse 1 | none (computational) | §2.3 #16–17, own solver | computational: **confirmed** |
| `long_arc_cancellation` | Indices cancel on straight-ended detours | none | package re-run in the writeup; indices (1, −1) and (1, −1, 1, −1) | computational: **confirmed by re-run**, not independently re-implemented |
| `corner_local_degrees` | Local corner degrees sum to the global winding | none | package re-run (tests) | computational: **confirmed by re-run** |
| `needle_scale_transition` | Winding 2, 1, 0 at δ = 1/1000, 1/2000, 1/3000 | none | §2.3 #18–20 with a different f | computational: **confirmed independently** |
| `hugelmeyer_odd_wrapping` | Localized defect theorem, assuming Hugelmeyer's Lemma 1 | `HugelmeyerOddWrapping` is a `Prop`, not an axiom; `hugelmeyerLoop_ne_zero` proved | statement compared with arXiv:2301.01340v1 (§6) | conditional: **confirmed as stated** |
| `width_bounds` | Square spread ≥ side in every direction; right isosceles ≥ s/√2 | `square_width_ge`, `side_lt_of_square_in_strip`, `right_isosceles_width_ge`, `right_isosceles_far_from_level` | §2.3 #3–4 | lean: **confirmed** |
| `two_rays` | No square on two non-parallel rays; no three vertices collinear | `not_square_on_two_rays`, `not_three_vertices_on_line` match | read proof (reduces to ℂ) | lean: **confirmed** |
| `bv_potential` | BV-controlled widths cannot tend to 0 | `bv_potential_noncollapse` matches the abstract step of manuscript §2 | §2.3 #21 on the ratio lemma | lean: **confirmed** (abstract step only) |
| `ftc_with_cusps` | Candidate proof for FTC curves with cusps | no Lean statement of the theorem; algebra only | §2.3 #5–12; literature §5 | open: **candidate, cusp-free part is known** |
| `zero_size_collapse` | No uniform lower bound is known | n/a | n/a | open: **confirmed open** |

Modules not in the registry (`RhombusMonodromy`, `SignedDistanceBalance`, `ConformalNoncollapse`,
`TurningMeasure`, `CuspIndex`, `PolygonParity`, …) were read for what they state. Each proves
elementary real-algebraic or order-theoretic lemmas that the corresponding research notes use,
and their docstrings say so. None states a square-existence theorem. Two of them deserve a
note (findings #10 and #11).

## 4. Findings

| # | Finding | Severity | Fixed here |
|---|---|---|---|
| 1 | No `lake-manifest.json` was committed; CI ran `lake update`, so builds were not pinned. | Medium | Yes: manifest committed (Mathlib `c211948`), `lake update` removed from CI. |
| 2 | CI only ran `lake build`; nothing audited axioms or re-checked declarations with the kernel. | Medium | Yes: axiom audit and `lean4checker` steps in `lean.yml`, also run on `v*` tags. |
| 3 | `UniformChartRegularAt` (`CollapseExceptional.lean`) measures slopes against the x-axis only, so the "exceptional" set is coordinate dependent: a diagonal line is exceptional at every point, the same line rotated to horizontal at none. | Medium (meaning of a definition) | Documented and proved (`scripts/lean/ReviewChecks.lean`). Definition unchanged; a rotation-invariant version (∃ direction) is recommended, upstream. |
| 4 | `research/final-ftc-manuscript.md` (upstream PR #45) presents the FTC theorem without citing Cantarella–Denne–McCleary, whose Theorem 32 is the cusp-free case. | Medium (attribution) | Cited in the writeup, registry and README; the manuscript itself is upstream's file and is left unchanged here. Suggested text in §5. |
| 5 | Two documents numbered `09-`. | Low | Yes: `09-square-size-…` renamed to `10-square-size-…` (no inbound links). |
| 6 | README index stopped at doc 08, omitted `research/`, and said certificates had not been rerun (they are, by the test suite and `square-peg verify`). | Low | Yes: README rewritten; status moved to a "Where things stand" section with open questions and next steps. |
| 7 | `docs/09-lean-formalization-roadmap.md` said "not yet independently compiled" although CI compiles the library. | Low | Yes. |
| 8 | `data/results.yml` did not list `WidthBounds`, `TwoRays`, `HugelmeyerHypothesis`, `BVPotential` or the FTC manuscript. | Low | Yes: five entries added or updated; `scripts/check_results.py` passes. |
| 9 | The converse of the square detector (zero detector ⇒ parametrized square) is used in the notes but not stated in Lean. | Low | No; checked symbolically (§2.3 #2). Recommended next Lean lemma. |
| 10 | The library has two point types: the structure `Point` (detector, local obstructions, `CollapseExceptional`) and `ℝ × ℝ` (`Parameters`, `corner0…3`, the limit theorems). No lemma relates `vertexᵢ` and `cornerᵢ`, so the limit theorems and the local obstructions cannot yet be combined in one statement. | Low (design) | No. A one-line bridge lemma and a `Point ≃ ℝ × ℝ` would fix it. |
| 11 | `polygon_parity_triangle_det` proves the scalar identity (−1)(−1−k) + k = 1 + 2k, not the 4×4 determinant of manuscript §3, which is −(1+2k). The name suggests more than it states. | Nit | No; the determinant itself is checked in §2.3 #5. |
| 12 | `no_family_of_squares_in_uniform_graph_chart` only uses the index n = 0; the family hypotheses are redundant. | Nit | No. |
| 13 | The fork was one upstream merge behind (`BVPotential.lean`, upstream #49). | Low | Yes: upstream `main` merged. |

## 5. The finite-total-curvature manuscript and the literature

`research/final-ftc-manuscript.md` (from upstream PR #45) proposes that every Jordan curve of
finite total curvature (FTC) inscribes a square, **cusps allowed**. Checked against
J. Cantarella, E. Denne, J. McCleary, *Transversality for configuration spaces and the
"square-peg" theorem*, arXiv:1402.6174 (v2, 2021; the authors note it will not be published
as is and was split into three papers):

* **Their Theorem 32** (Appendix A): any closed curve in ℝⁿ of finite total curvature with no
  cusps has at least one inscribed square-like quadrilateral; in the plane that is a square.
* **Their definitions match the manuscript's.** Total curvature is the supremum of turning
  angles of inscribed polygons; a corner is a cusp when its turning angle is π.
* **Their Lemma 35** (an inscribed square-like quadrilateral turns by at least π, with
  equality only for a planar square) is the manuscript's "an arc through four cyclic square
  vertices has total turn at least π" (§3 and §6). **Their Lemmas 37–38** (the π-distance is
  positive for FTC curves without cusps) are the manuscript's non-cusp noncollapse step.
* **Their argument is a limit argument**, so, as they remark, it gives existence but not
  parity of the number of squares on the limit curve. The manuscript has the same structure.

So manuscript §3 and the non-cusp half of §6 are a re-derivation of known results, and the
new content is the cusp analysis: positive cusp cutoffs (§2), approximants compatible with
cusp charts (§4) and the local cusp index (§5). Two more literature points:

* Stromquist's locally monotone class (Mathematika 36, 1989) contains some cusps. The
  symmetric cusp y = ±x² is monotone in the y-direction. A cusp whose branches lie on the
  same side of the common tangent (y = x² and y = 2x²) is not monotone in any direction. So
  the cusp case is not covered by Stromquist in general, but the manuscript should say which
  cusps are new.
* Emch (1916) treats curves made of finitely many analytic arcs, which can have cusps. An
  FTC curve need not be piecewise analytic, so this does not cover the manuscript's case, but
  it should be compared before any novelty claim. Matschke's survey (Notices AMS, 2014) is
  the place to start.

**Suggested addition to the manuscript** (its §7 or a new "Relation to known results"):

> For curves of finite total curvature without cusps the conclusion is Theorem 32 of
> Cantarella, Denne and McCleary (arXiv:1402.6174, Appendix A), whose Lemmas 35, 37 and 38
> give the turning bound and the positive lower bound on square size used in §3 and §6 here.
> The new part of this argument is the treatment of cusps (§2, §4, §5). Stromquist's theorem
> covers cusps that are monotone in some direction, such as y = ±x², but not cusps whose
> branches lie on one side of their common tangent.

The algebra of §2–§5 checks out (§2.3 #5–#12). What remains unverified is the topology: the
mod-2 Euler index on the non-compact cyclic quotient, invariance under the ear deformation,
and the excision and compactness bookkeeping at the cusp charts. The manuscript lists the
same items as needing review.

## 6. Hugelmeyer's hypothesis

`HugelmeyerHypothesis.lean` states Lemma 1 of C. Hugelmeyer, *Inscribed squares and relation
avoiding paths*, arXiv:2301.01340 (v1, 3 Jan 2023), as a `Prop`. Compared with the paper:

* The paper defines `g(x, y) = (f(S₁(γx, γy)), f(S₂(γx, γy)))` on the off-diagonal cylinder
  C ⊂ S¹ × S¹, fixes the homotopy equivalence C → S¹ given by the *first coordinate*, and
  defines b_γ as the induced degree. The Lean statement uses the fixed-gap loop
  t ↦ (γ t, γ(t + δ)), whose first coordinate has degree 1, so it represents the generator the
  paper uses. **Matches.**
* `S₁(a, b) = a + T(b − a)`, `S₂(a, b) = b + T(b − a)` with T the counterclockwise quarter
  turn: matches the paper, and `hugS1_eq_vertex3`, `hugS2_eq_vertex2` tie them to the
  library's parametrization.
* The orientation hypothesis is dropped by a reflection argument that the file labels as its
  own. The sketch (reflection swaps the coordinates of g and reverses the loop, and each
  change flips the sign of the degree, so parity is preserved) is plausible and checked here
  only at that level; it is not formalized.
* `hugelmeyerLoop_ne_zero` (no square ⇒ G ≠ 0) is proved; only oddness is assumed.

Because no Jordan curve without a square is known, the `Prop` may be vacuously true. It is
used only as an explicit hypothesis, which is the right design.

## 7. Integration with upstream (Ccampbellwitt/SquarePeg)

### 7.1 State on 2026-11-29

* Upstream `main` is at `bbf2903` (merge of #49, `BVPotential.lean`); this release contains it.
* Open upstream PRs: #42 (hairpin and cusp algebra) and #45 (FTC manuscript) are included in
  this release; #50 (defect bridge, geometric contact, positive cutoff) is not, because it was
  still in progress.

### 7.2 What to propose upstream

In order of value to upstream, each small enough to review on its own:

1. `lake-manifest.json` and the CI verification steps (findings #1–#2).
2. The citation in §5 for PR #45 (finding #4), as a suggestion on that PR or a follow-up.
3. `WidthBounds.lean`, `TwoRays.lean`, `HugelmeyerHypothesis.lean`: new, sorry-free, and
   independent of the rest.
4. The docs fixes (findings #5–#7).
5. The Python package, registry, site, slides and writeup: larger, and a matter of taste
   for upstream; offer them, do not assume them.

### 7.3 Next steps, in order of value

1. A rotation-invariant `UniformChartRegularAt` (finding #3).
2. The detector converse and a `Point`/`ℝ × ℝ` bridge (findings #9–#10), so the limit
   theorems and local obstructions compose into one Lean statement of the conditional
   theorem "no collapse ⇒ square".
3. A Lean `Prop` stating the FTC theorem with its hypotheses, so the formalized lemmas are
   visibly ingredients of a named target.
4. When upstream moves to a newer toolchain, add `lake check --paranoid` and a comparator
   challenge for the registry theorems, as in the Coxeter project's v0.0.2.

## 8. Reproduce

```bash
lake exe cache get && lake build
lake env lean scripts/lean/ReviewChecks.lean      # axiom audit + review lemmas
git clone --depth 1 --branch v4.20.0 https://github.com/leanprover/lean4checker /tmp/l4c
(cd /tmp/l4c && lake build)
for f in SquarePeg/*.lean; do lake env /tmp/l4c/.lake/build/bin/lean4checker "SquarePeg.$(basename "$f" .lean)"; done
pip install -e ".[dev,archive]" && pytest
python scripts/review_checks.py                   # about 5 minutes and several GB of RAM (the needle sampling)
```
