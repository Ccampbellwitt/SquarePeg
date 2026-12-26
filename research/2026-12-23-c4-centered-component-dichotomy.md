# C4 — Centered-perpendicular configuration space: sign dichotomy (December 23, 2026)

Status labels: **Lean** = proved in `SquarePeg/CenteredComponent.lean`,
`SquarePeg/EndpointOrder.lean`, `SquarePeg/AlternatingParity.lean`, or
`SquarePeg/FlatCycle.lean` (spot-built and axiom-audited
December 23; full `lake build` not run on this machine);
**paper** = elementary argument recorded here, not formalized;
**open** = not established. C4 and ROOT remain **OPEN / NOT REACHED**.
Nothing in this note closes the active global geometric obligation.

## Setup

For a Jordan curve `γ` and a floor `c > 0`, let `Config γ c` be the
set of triples `(Z, V, W)` with `Z ± V, Z ± W ∈ range γ`,
`W = r·iV` for some real `r > 0`, and `‖V‖, ‖W‖ ≥ c`. These are the
centered perpendicular diagonal pairs (inscribed rhombi, positively
oriented, ordered diagonals) at positive scale. The imbalance is
`δ(Z,V,W) = ‖W‖ − ‖V‖`, and the quarter-turn step is
`τ(Z,V,W) = (Z, W, −V)`, so `δ ∘ τ = −δ` and `τ` preserves
`Config γ c`. **Lean:** `imbalance_step`, `step_mem_config`,
`continuous_imbalance`.

## What is proved

1. **Lean** (`square_of_imbalance_eq_zero`): a configuration with
   `δ = 0` is a square — the ratio `r` is forced to `1`, giving
   `HasCenteredSquare (range γ)`.
2. **Lean** (`square_of_sign_reversal`): a connected subset of
   `Config γ c` containing both signs of `δ` contains a square.
   This is the exact finish of roadmap route (2): a protected
   centered-pair length reversal in one connected family.
3. **Lean** (`square_of_step_mem_connected`): a connected subset
   containing a configuration and its quarter-turn step contains a
   square. In particular a `τ`-invariant component of `Config γ c`
   would close route (2).
4. **Lean** (`exists_config_nonneg`, `square_or_both_signs`): the
   centered rhombus (`centered_rhombus`) makes `Config γ c` nonempty
   for some `c > 0` with `δ ≥ 0`; hence either a square exists, or
   at some positive floor both signs of `δ` are realized, the two
   signs being exchanged by `τ`.
5. **Lean** (`isCompact_config`,
   `exists_abs_imbalance_gap_of_no_square`): `Config γ c` is compact
   (the ratio condition is the polynomial equation
   `‖V‖·W = ‖W‖·iV` at a positive floor), and under square exclusion
   `|δ|` has a positive lower bound on it. Centered pairs with length
   ratio tending to `1` at a fixed positive scale would force a
   square — the centered analogue of the protected midpoint gap.
   Shrinking-scale pairs are not covered.
6. **Lean** (`sign_partition_of_no_square`): under square exclusion,
   `δ` never vanishes on `Config γ c`, so `Config γ c` is the
   disjoint union of its two relatively open sign classes
   `{δ > 0}` and `{δ < 0}`, and `τ` exchanges them. Consequently no
   connected subset meets both signs and no component is
   `τ`-invariant.

## The obstruction this isolates

Item 6 says component invariance for the centered locus is exactly
as strong as the square it would produce via item 3: assuming no
square, invariance is false, with the sign classes as the explicit
separation. So invariance — equivalently, a sign reversal in one
connected family — cannot be extracted from the topology of
`(Config γ c, τ, δ)` alone.

**Paper (abstract countermodel).** A two-point space `{p, τp}` with
`τ` exchanging the points and `δ = ±1` satisfies every formal
property used above: `τ` preserves the space, `δ ∘ τ = −δ`, both
signs occur, and there is no zero. Even adding the diagonal-direction
map does not help by itself: two circles exchanged by `τ`, each
mapping with degree one to the direction circle `RP¹` and with
`τ` acting as the quarter-turn on directions, satisfy equivariance
with `δ = ±1` throughout. Direction surjectivity, winding of the
diagonal direction, and `τ²`-invariance are all compatible with the
sign partition. This is the same trap the roadmap already flags for
`W` versus `τ(W)`: `W` is selected inside `{δ > 0}`, so its
disjointness from `τ(W)` is tautological, not an obstruction; and
applying `QuarterSelector.invariant_continuum` or
`QuarterPair.quarter_pairs` to the centered locus is circular,
because their zero hypothesis applied to `f = δ` is the desired
square, and the centered locus is not presented as perpendicular
pairs over a connected chord space. The invariant continuum exists
only before centering is imposed; on it, `δ` and the midpoint
displacement are both `τ`-odd and each vanishes somewhere, but not
necessarily at the same point.

## What extra input could break the partition

Any successful route-(2) argument must use Jordan-curve geometry
that the abstract model lacks. Candidates, all **open**:

- **Endpoint cyclic order.** Now formalized in Lean; see the
  endpoint-order section below. Correction to an earlier draft of
  this note: split endpoints on the two diameter arcs do **not**
  imply interleaved order. Traversing `γ` as `P` then `R`, split
  puts one endpoint of each diagonal on each arc; alternating
  holds iff the relative orders of the two diagonals along `P` and
  along `R` (both parametrized `0 → 1`) are opposite, while the
  same relative order gives folded order `ABB'A'`. The point-level
  hypotheses at `q = 0, t = 0` (centered, perpendicular, `r ≥ 1`,
  split, level, diameter bound) admit explicit folded examples
  (below), so whether the `Sweep`-selected centered pair is
  alternating is **open** and would require a family-level
  argument using the connected sweep, which is not currently
  recorded. Order type alone does not exclude the sign partition
  in any case.
- **Center/endpoint degree.** A degree or homology computation for
  the map from a sign class to endpoint configurations, centers, or
  directions that is incompatible with the two sign classes being
  exchanged copies of each other. The direction-only version is
  insufficient by the two-circle model above; the map must see the
  curve, e.g. through endpoint parameters or the center's position
  relative to the enclosed disk.
- **Realizing the Dec 19–20 conditional hypotheses.** The existing
  C4-G machinery would supply connected families with the needed
  contacts, but its hypotheses (unit encounter, compatible charts,
  `NoExtra`, `Only`, two-limit inputs) have not been realized from
  an arbitrary square-free Jordan curve, and the short-return
  barrier has not been excluded.



## Endpoint order formalized (December 23, second pass)

**Lean** (`SquarePeg/EndpointOrder.lean`). For a configuration
`(Z, V, W)` write `A = Z+V`, `A' = Z−V`, `B = Z+W`, `B' = Z−W` and
let `a, a', b, b'` be their unique parameters on `Circle`
(`param`, the inverse of `γ` on its range; `γ` is a homeomorphism
onto its range). The order sign is the separation product
`orderSign = orient a a' b · orient a a' b'` with
`orient x y z = Im(conj (y−x) · (z−x))`: negative exactly when
`b, b'` lie on opposite sides of the chord line through `a, a'`,
i.e. the interleaved cyclic order; positive is folded. This
definition was chosen because it is a single continuous real
function on `Config γ c` whose sign is the order type, avoiding a
combinatorial cyclic-order predicate on parameters.

Proved:

- `endpoints_distinct`: the four endpoints are pairwise distinct
  at any positive floor (cross-distinctness is perpendicularity
  `W = r·iV`, `r > 0`).
- `orient_coe`, `orient_ne_zero`: for unit points,
  `orient x y z = −i(x−y)(x−z)(y−z)/(2xyz)` as a complex number,
  so it vanishes only when two points coincide.
- `orient_prod_mul_normSq`: the separation products for the two
  pairs satisfy
  `orient a a' b · orient a a' b' · ‖b−b'‖² =
   orient b b' a · orient b b' a' · ‖a−a'‖²`,
  so interleaving is symmetric in the two diagonals.
- `orderSign_ne_zero`, `alternating_or_folded`: every
  configuration at a positive floor is alternating or folded,
  exclusively.
- `continuousOn_orderSign`, `isClopen_alternating`,
  `alternating_iff_of_connected`, `folded_iff_of_connected`:
  order type is clopen in `Config γ c` and constant on connected
  subsets.
- `alternating_step_iff`, `folded_step_iff`: `τ` preserves each
  coarse order type. The finer subtypes (two alternating, four
  folded with labelled endpoints) are not distinguished here.
- `square_of_connected_alternating_sign_reversal` and
  `not_connected_step_of_no_square`: the conditional payoff and
  its limit, below.
- `exists_config_order_type`: the centered rhombus gives a
  configuration at a positive floor with `δ ≥ 0` and a definite
  order type — but which type is not determined.
- `alternating_both_signs_or_square`,
  `folded_both_signs_or_square`: one configuration of either order
  type already gives both imbalance signs inside that order locus
  (via `τ`), unless it is a square. The signs are not the missing
  ingredient; a fixed-floor connection between them is.
- `order_sign_partition_of_no_square`: under square exclusion,
  `Config γ c` is the union of the four order-type × sign classes,
  with `τ` swapping the sign classes inside each order locus.
  This is the precise sense in which coarse order type adds no
  leverage over the sign dichotomy.

**The nested pair's order type is not established.** Split alone
does not imply alternating (same relative order on both diameter
arcs gives folded `ABB'A'`), and neither do the point-level
geometric hypotheses. Explicit folded example in normalized
coordinates: `Z = 1/2`, `V = 1/10`, `r = 2`, `W = i/5`, so
`A = 3/5`, `A' = 2/5`, `B = 1/2 + i/5`, `B' = 1/2 − i/5`, on the
polygonal Jordan curve with vertices in cyclic order
`A, B, (1/5, 1/4), 0, (1/5, −1/4), B', A', (11/20, −1/20), 1,
(7/10, 1/20)`. The marked endpoints occur as `A B B' A'` (folded);
`0, 1` is a diameter pair (maximum vertex distance `1`); both
chords are split between the diameter arcs, centered,
perpendicular, with `Re Z = 1/2`, `disp = 0`, `δ = 1/5 > 0`. This
does not show the `Sweep` construction selects a folded pair on
that curve — the folded pair is not shown to lie in a connected
sweep realizing all slopes — but it shows no proof of alternating
can use only split plus point geometry. Any rescue must use the
global family/selection structure of the sweep `W`. Note the
stakes: at the finer subtype level `τ` cycles folded subtypes, so
a folded selected pair's component could never meet its
`τ`-image and would be useless for route (2).

**Payoff assessment.** Alternating is necessary for a component
meeting its `τ`-image (at subtype level) but not sufficient, and
at the coarse level formalized here both types are `τ`-preserved,
so order type adds no leverage over the sign dichotomy: under
square exclusion the sign classes are clopen, exchanged by `τ`,
and compatible with lying in one alternating type; the abstract
exchanged-pair model can be decorated with the alternating label.
Route (2) still needs, at some fixed floor `c > 0`, one of: a
connected `S ⊆ Config γ c` meeting both signs; the component of a
known point meeting its `τ`-image; connectedness of the relevant
alternating subtype at floor `c`; or a parity/degree theorem in
the alternating locus (odd component count, Emch-type odd fiber
parity with transversality and no escape to `c → 0` or to
folded/colliding boundary) that excludes the exchanged pair.
Direction degree alone is insufficient (two-circle model); the
input must see the curve, e.g. through endpoint parameters or
center position.

## Literature context (paper-level, not formalized here)

- **Alternating vs folded order.** Endpoint cyclic order is locally
  constant on the configuration space, so it splits into clopen
  order types. The quarter-turn preserves each alternating
  (interleaved) subtype and cycles the folded subtypes; hence a
  `τ`-invariant component must lie in the alternating locus, and
  folded components — which genuinely occur, including folded
  inscribed squares — can never yield a square by the `τ`-IVT
  argument. (An earlier draft asserted the nested-disks centered
  pair is alternating; that is withdrawn — see the correction
  above. The Lean formalization below distinguishes only the
  coarse alternating/folded types, both preserved by `τ`.)
- **Emch parity (regular cases).** For piecewise-analytic curves,
  Emch (1916) showed the rhombus branches occur with odd parity as
  the diagonal direction rotates through `90°`, forcing an odd
  number of `Z/4`-invariant rhombus components, hence a square;
  see Matschke's survey. Schnirelman (`C²`), Stromquist (locally
  monotone), and Matschke (no special trapezoids of some fixed
  size) are the descendants. Regularity is used for
  transversality/finiteness and separation from degenerate rhombi
  (`min(a,d) → 0`); truncating at a length floor can disconnect an
  invariant component of the full space. In the abstract
  two-circle model the direction fiber has even parity (2 points),
  which is exactly what Emch excludes under regularity.
- **What is known for continuous curves.** Vaughan: some inscribed
  rectangle, no aspect control. Nielsen (1995): inscribed rhombus
  with sides parallel to any prescribed line, alternating order,
  diameter bounded below uniformly in direction — but the rhombus
  may be arbitrarily flat (`|δ|` uncontrolled). Fung: uncountably
  many inscribed rhombi / an interval of diagonal angles, again
  with no ratio or `min(a,d)` control. Greene–Lobb: rectangles of
  every aspect ratio for smooth curves; Asano–Ike: rectifiable and
  locally monotone. For merely continuous curves, approximation by
  smooth curves breaks exactly at square-size collapse
  (`s_n → 0`), and Matschke's special-trapezoid criterion is the
  obstruction-theoretic form of that escape.
- **Scale-floor formulation (conjectural).** A uniform bound
  "smooth Jordan curve of inradius `r` inscribes a square of side
  `≥ c·r`" (sharp `c = √2` is Matschke's conjecture, proved in the
  annulus ratio `≤ 1+√2` case) would close the conjecture by
  approximation. Falsification test: computationally minimize
  (largest inscribed square side)/(inradius) over smooth/polygonal
  curves with inradius 1 and outer/inner ratio `> 1+√2`, e.g.
  spiral/labyrinth families; a sequence with ratio `→ 0` kills the
  scale-floor route (not Toeplitz itself).

## Precise remaining statement

Route (2) is closed by any one of: for some `c > 0`, a connected
`S ⊆ Config γ c` and `p, q ∈ S` with `δ(p) > 0 > δ(q)`
(weakest; then item 2 applies), or a component of `Config γ c`
meeting its `τ`-image. By item 6, proving either is equivalent in
strength to producing the square through this route, so the proof
must import global Jordan input of the kind listed above. Route (1)
— arbitrarily small normalized midpoint mismatch at fixed positive
scale, contradicting the protected gap — remains the alternative.

## Parity/degree attack in the alternating locus (December 23, third pass)

**Lean** (`SquarePeg/AlternatingParity.lean`, 658 lines; builds;
axiom audit on the main theorems: only `propext`,
`Classical.choice`, `Quot.sound`). Route (2) is **not** closed.
What this pass does is sort the candidate parity/degree
statements into conditional theorems, formal kills, and open
hypotheses, and formalize the countermodel so the kills are
checkable rather than rhetorical.

### Candidates considered

| Candidate | Verdict |
|---|---|
| Odd number of alternating components / branches at fixed floor `c>0`, `τ`-permuted | **Conditional theorem** (`square_of_odd_branch_family`): branch permutation has order dividing 4, odd count forces a `τ`-invariant connected branch, hence a square. Hypothesis open for continuous curves; branches may be infinite in number at fixed floor, or escape to `c→0`/ratio `→0,∞` as the floor drops. Under square exclusion branch counts are even (`even_card_of_branch_family_of_no_square`), so oddness is exactly the Emch input, not a formal consequence. |
| Odd direction fiber (Emch fiber parity at ordered-config level) | **False as stated, proved** (`even_card_direction_fiber`): every finite `diagDir⁴` fiber in `Config γ c` has even cardinality unconditionally, since `τ²` preserves it and is fixed-point-free at positive floor. Parity must be counted after the `τ²` identification, i.e. on branches/components. |
| Direction degree / surjectivity on sign classes | **Insufficient, formal countermodel** (`Countermodel`): two circles exchanged by `τ`, `δ=±1`, direction map bijective onto the unit circle on each sign class, `τ⁴=id`, no zero. |
| Endpoint-parameter degree | Map formalized (`endpointParams`, `τ` cycles `(a,a',b,b')↦(b,b',a',a)`), but no degree computed, and degree of a single parameter alone cannot suffice: the countermodel decorates with params `(z,-z,iz,-iz)`, alternating, cycled by `τ`, each parameter degree one per component. Any successful version must use the coupling `γ(a)=Z+V` etc. (params vs. center/lengths), not parameter winding alone. `DirectedChordDegree`'s unconditional `m=±1` is of this insufficient type by itself. |
| Center-map degree | No candidate survives as stated: center can be constant in the countermodel, and for an actual curve the center lies in/near the enclosed disk, so a plain winding number has no forced nonzero value without a boundary/relative formulation. No such relative degree exists in the repo. |
| Mod-2 intersection with a hypersurface (`δ=const`, fixed direction, ratio level) | Circular or even: `δ=0` is the square; fixed-direction fibers are even by the fiber kill; ratio levels are `τ`-paired. No transverse intersection theory for the merely continuous locus is available in the repo. |
| Nielsen prescribed-direction rhombus + `τ`-pairing of directions | Gives existence per direction with diameter floor but no ratio control; pairing `θ` with `θ+90°` only reproduces both signs, already known. No Nielsen theorem exists in the repo in any case. |
| Finer endpoint subtypes | `τ` preserves each alternating subtype and cycles folded subtypes, so subtype refinement only excludes folded components from ever meeting their `τ`-image; it adds no parity inside the alternating locus. |
| Additive clopen index (`DegreeComponent`) | **Conditional theorem** (`square_of_additive_index`): additive `d` on clopen subsets of the alternating locus, `d univ≠0`, vanishing on clopen pieces in either strict sign class ⇒ square. Construction of `d` is open; countermodel shows `d` cannot come from direction/order/sign data (`Countermodel.additive_index_eq_zero`). This is the cleanest exact statement of the missing degree input. |
| `QuarterSelector.invariant_continuum` on alternating locus | Circular: its hypothesis "every `τ`-odd continuous `f` vanishes" applied to `f=δ` is the square. |
| `AlternatingWord` Emch word parity | Odd crossing count is a hypothesis; nothing in the repo builds the word from a Jordan curve or proves oddness. |
| Restricted classes (piecewise-analytic/`C²`/locally monotone) | Emch/Schnirelman/Stromquist parity is literature, not formalized here; regularity supplies finite transverse branches and separation from degenerate rhombi. A length floor can disconnect an invariant component of the full space, which is exactly where the continuous case breaks; no restricted-class parity proof was attempted in Lean this pass because the repo has no transversality/finiteness machinery for rhombus branches. |

### What was formalized

- `AlternatingLocus` compact, `τ`-invariant; `diagDir` with
  `diagDir (step p) = i·diagDir p`; `endpointParams` cycled by
  `step`.
- `step_image_connectedComponentIn`,
  `component_step_ne_of_no_square`: components map to components,
  none invariant under square exclusion.
- `square_of_odd_branch_family`,
  `even_card_of_branch_family_of_no_square`.
- `even_card_direction_fiber` (fiber parity kill).
- `square_of_additive_index` via `LocalDegree.hits_all_closed`.
- `Countermodel`: `τ`, `δ`, `dir` on `Circle × Bool` with
  continuity, `τ⁴=id`, `δ∘τ=-δ`, `δ≠0`, direction equivariance,
  connected sign classes with direction bijective onto the unit
  circle, sign classes exchanged by `τ` (branch count 2), and
  additive-index vanishing.

### Remaining obstruction, sharpened

Parity/degree in the alternating locus is **blocked as a
formalism**: every candidate either is false (direction fiber),
insufficient by the formal countermodel (direction degree,
parameter winding alone, coarse/fine order type), circular
(`QuarterSelector` zero hypothesis, `δ`-level intersection), or
an unproved hypothesis whose proof is the whole geometric
content (odd branch count, additive index, Emch word oddness).
The two exact conditional forms worth keeping are odd branch
parity and the additive index; both need Jordan input that sees
the curve beyond direction/order/sign, with degeneration escapes
controlled. The strongest realized alternative in the repo is
the offset-sector dichotomy
(`OrderedPerpendicular.center_or_sector`): square, or a
connected strictly-ordered family whose midpoint offset sweeps
a sector. Excluding the sector alternative needs (a) a
`CyclicMarks`⇔`Alternating` bridge and (b) a Jordan separation
argument confining the offset on alternating pairs — neither
exists yet. Recommended next step: that bridge plus sector
exclusion, or realizing the Dec 19–20 C4-G conditional
hypotheses; do not spend more effort on abstract parity
formalism. C4/ROOT remain open.

### Addendum: total-parity principle and the weakest surviving hypothesis

Independent candidate analysis adds three refinements. (1) Only
*total* parity can work: `τ` pairs components/fibers/loops with
equal degree, so per-component odd degree, a single winding
loop, odd `τ`-orbit count (countermodel has one orbit), and
existence in every direction are all compatible with the
countermodel. (2) Corrections: Nielsen prescribes a *side*
direction, not a diagonal direction (Fung is the diagonal
statement, with special-corner exceptions); odd oriented
direction fiber alone does not suffice (floor-boundary arcs can
manufacture odd fiber count with `δ=±1` throughout — consistent
with the `diagDir⁴` evenness proved above, which is a different
fiber); center degree is false already for the unit circle
(`Z≡0`); `τ`-invariant hypersurfaces (center line, side
direction) have provably even finite intersections. (3) The
weakest, most formalizable surviving hypothesis is a
`τ`-invariant mod-2 cycle of odd direction degree in the
diameter-floored compactification
`Confiḡ_γ(d)` (`max(‖V‖,‖W‖)≥d`, polynomial relation
`‖V‖W=‖W‖iV`, allowing flat rhombi, `dir=(V-iW)/‖V-iW‖`):
finitely many loops permuted up to homotopy by `τ` with odd
total direction winding. Under square exclusion `δ` has
constant sign on each loop/homotopy and `τ` pairs positive with
negative loops of equal winding parity, contradiction. This
allows flat escape but not point escape, matches Emch parity,
and is weaker than finite-component/fiber hypotheses. It is
recorded here as the recommended next conditional to formalize;
realizability for arbitrary continuous `γ` is open and would
imply Toeplitz. Any sufficient hypothesis holding for all
continuous Jordan curves would prove the conjecture, and most
parity forms are strictly stronger than square existence.


## H_cyc conditional formalized (December 23, fourth pass)

**Lean** (`SquarePeg/FlatCycle.lean`, 953 lines; spot-built;
axiom audit on the main theorems: only `propext`,
`Classical.choice`, `Quot.sound`). The hypothesis recommended
in the addendum above is now a precise Lean conditional,
`square_of_hcyc`. Route (2) is **not** closed; realizability
of `H_cyc` is the open geometric content.

### Exact statement as formalized

- `FlatConfig γ d` = triples `(Z,V,W)` with
  `d ≤ max ‖V‖ ‖W‖`, polynomial relation
  `‖V‖•W = ‖W‖•iV`, and `Z±V, Z±W ∈ range γ`. No alternating
  restriction: flat boundary points (`V=0` or `W=0`) have
  coincident endpoint parameters, so `orderSign` is `0` or a
  square (`not_alternating_of_flat_boundary`); restricting to
  the alternating locus would exclude exactly the flat escape
  and lose compactness. `FlatConfig` is compact
  (`isCompact_flatConfig`), `τ`-invariant
  (`step_mem_flatConfig`), contains `Config γ d`
  (`config_subset_flatConfig`), and a point with both
  half-diagonals nonzero lies in `Config γ (min ‖V‖ ‖W‖)`
  (`flatConfig_mem_config_min`).
- Direction `flatDir p = (V−iW)/‖V−iW‖`: `dirVec = V−iW` is
  nonvanishing on `FlatConfig γ d` for `d>0`
  (`dirVec_ne_zero_of_mem_flatConfig`: `V=iW` plus the
  polynomial relation forces `V=W=0`), `‖flatDir‖=1`,
  continuous on `FlatConfig`, and `flatDir (τp) = i·flatDir p`
  (`flatDir_step`), flat boundary included.
- **Flat `δ=0` resolution:** zero imbalance on `FlatConfig γ d`,
  `d>0`, forces `‖V‖=‖W‖=max‖V‖‖W‖≥d>0`, hence an ordinary
  configuration at floor `d` with zero imbalance, hence a
  genuine square (`square_of_flat_imbalance_eq_zero`). Flat
  points have `δ=±max‖V‖‖W‖≠0`. So under square exclusion `δ`
  never vanishes on `FlatConfig` and sign is constant along
  loops and homotopies (`imbalance_pos_iff_of_homotopic`) with
  no boundary adjustment.
- Winding parity: `OddWinding F` for `F : Circle → Circle` is
  nonexistence of a continuous square root `g` with `g²=F`
  (Mathlib v4.20.0 has no circle degree/winding API and no
  covering structure on `Circle.exp`; for genuine degree this
  is exactly odd degree). Proved: identity loop odd
  (`oddWinding_id`, elementary discrete-value argument),
  constant loops even, invariance under constant rotation
  (`oddWinding_const_mul_iff`), and homotopy invariance
  (`oddWinding_homotopy`, clopen/correction argument as in
  `RelativePhase.essential_homotopy`, with square roots of the
  slit-plane quotient loop correcting one loop to the other).
- `HCyc γ hd` (`hd : 0 < d`): there exist a finite index type,
  loops `l i : Circle → FlatConfig γ d` (continuous), and a
  permutation `perm` with `τ∘l i` homotopic through
  `FlatConfig` to `l (perm i)` for each `i`, and an odd number
  of indices whose direction loop `dirLoop hd (l i)` has
  `OddWinding`. No disjointness or coverage assumed.
- `square_of_hcyc : HCyc γ hd → HasCenteredSquare (range γ)`:
  under square exclusion, sign flips under `τ`, homotopy
  preserves sign and winding parity, so `perm` pairs
  odd-winding positive loops with odd-winding negative loops;
  total odd count is even, contradiction.

### Non-vacuity and essentiality of oddness

- `hcyc_unit_circle`: `H_cyc` holds for `γ = coe : Circle → ℂ`
  at `d=1`, via the single loop `z↦(0,z,iz)` (direction loop =
  identity, quarter-turn = same loop rotated by `i`, homotopic
  through rotations). So the hypothesis is satisfiable — in a
  case where squares exist, as it must be.
- `countermodel_oddWinding_dir_loop`: the two-circle
  countermodel's sign-class loops each have odd winding and are
  exchanged by `τ`, total `2` even. Odd total is therefore
  essential extra input, not implied by abstract
  direction/order/sign data.

### What realizability still requires

Constructing, for an arbitrary continuous Jordan curve, a
finite `τ`-permuted-up-to-homotopy loop family in some
`FlatConfig γ d` with odd total direction parity. This is
Emch parity in the diameter-floored compactification: flat
escape (`min‖V‖‖W‖→0`) is allowed, point escape
(`max‖V‖‖W‖→0`) is excluded by the floor, but branches may
still be infinite, accumulate on the flat boundary, or fail to
assemble into finitely many loops with controlled homotopies.
Any such construction implies Toeplitz by `square_of_hcyc`.
Recommended next steps unchanged in kind: offset-sector
exclusion (`CyclicMarks`⇔`Alternating` bridge + Jordan
separation), realizing the Dec 19–20 C4-G hypotheses, or a
direct Emch-type construction of the `H_cyc` cycle from
Nielsen/Fung-type prescribed-direction rhombi with parity
control. Full `lake build` + `ReviewChecks.lean` in CI remains
the verification gap. C4/ROOT remain open.

## Offset-sector exclusion attacked (December 23, fifth pass)

**Lean** (`SquarePeg/OffsetSector.lean`, 809 lines; spot-built;
axiom audit on the main theorems: only `propext`,
`Classical.choice`, `Quot.sound`). Headline: **sector exclusion is
false**, even on an exact exchange carrier of a smooth Jordan curve.
Route (2)/C4/ROOT remain open; this pass kills a route and builds
the bridge, it does not close anything.

### What the dichotomy says and what exclusion would buy

`Perpendicular.center_or_sector`: for a compact connected
shift-invariant family `S` of perpendicular equal-length chord pairs
on a Jordan parametrization, either some `p ∈ S` has strict cyclic
marks and equal midpoints (a square), or a connected `U ⊆ S` has
strict cyclic marks throughout, offset `w` in the open right sector
`|im w| < re w`, and slopes `im w / re w` sweeping all of `(-1,1)`.
Excluding the second alternative for the exact-carrier family would
force a square on that family, hence Toeplitz; conversely under
square exclusion the sector must occur on the exact carrier
(`sector_of_no_square`), and exclusion for a family forces a square
(`square_of_sector_exclusion`). So exclusion is at least
Toeplitz-strength. It is in fact false:

### The kill: sector realized on the two-mode curve

For `γ(w) = w + εw²`, `0 < 2‖ε‖ < 1`, the antipodal carrier has
length exactly `2` and every perpendicular pair there has
`‖offset‖ = 2‖ε‖ > 0` with distinct midpoints
(`AntipodalOffset.antipodal_offset`, already in the repo). The
centered alternative is therefore impossible, so
`center_or_sector` forces the sector alternative:
`sector_realized_twoMode` gives a connected cyclically ordered
slope-sweeping family at *constant* offset modulus `2‖ε‖`, and
`sector_exclusion_false_twoMode` records that the exclusion
hypothesis fails for this family. This smooth curve has squares
elsewhere (literature/regularity), but none on this carrier.
Conclusion: equal length + perpendicularity + cyclic order + sector
sweep + Jordan confinement together do not exclude the sector. Any
closing argument must use global square exclusion across
carriers/scales — e.g. forcing arbitrarily small offsets at fixed
scale (route (1), `square_of_sector_small_offsets`), which the
protected gap forbids under exclusion and the sweep does not supply,
or a parity/degree input such as `H_cyc` realizability or C4-G
hypothesis realization. Do not retry sector exclusion.

### Bridge: CyclicMarks ⇔ Alternating

`pairOrderSign p = orient s₁ e₁ s₂ · orient s₁ e₁ e₂` (marks
`s₁,s₂,e₁,e₂`). Proved, with no distinctness/perpendicularity/
centeredness hypotheses: `CyclicMarks m p` with `m = ±1` iff
`pairOrderSign p < 0` (`pairAlternating_iff_exists_cyclicMarks`),
via the increment sign formula
`orient 1 (exp a) (exp b) = -4 sin((a-b)/2) sin(a/2) sin(b/2)`
(`orient_one_exp_exp`) and `ChordAngle.positive_arg` for the
converse. Sign refinement: `m · orient s₁ e₁ s₂ < 0 <
m · orient s₁ e₁ e₂` (`cyclicMarks_orient_signs`), so with the
orientation sign prescribed, pair alternating gives `CyclicMarks m`
for exactly that `m` (`pairAlternating_cyclicMarks_of_sign`) — the
form needed downstream, where `m` is global. The hypothesis
`m = ±1` is essential (e.g. `CyclicMarks 0` holds trivially at
coincident marks with `pairOrderSign = 0`).

Centered bridge: under centeredness alone,
`orderSign` of `(twiceMid₁/2, vector₁/2, vector₂/2)` equals
`pairOrderSign p` exactly (`orderSign_centered_eq_pairOrderSign`),
so centered `Alternating` ⇔ pair alternating ⇔ cyclic marks. A
centered perpendicular pair at common length `e` lies in
`Config γ (e/2)` (floor is on half-diagonals) at imbalance zero
(`centered_perp_mem_config`). Caveat: non-square alternating
`Config` points have ratio `r ≠ 1`, i.e. centered perpendicular
pairs of *unequal* length; the equal-length sector family `U`
contains no `Config` triple, since centeredness fails there. The
bridge does not move sector points into the alternating locus.

### Confinement: a box where available, not exclusion — and Jordan does not supply it

In the kite frame `Z±V`, `Z+(w∓i)V`, diagonal intersection is
equivalent to `|re w| ≤ 1 ∧ |im w| ≤ 1` (`diagonalsIntersect_iff`,
pure segment algebra). Correction to the earlier framing:
alternating endpoints on a general Jordan curve do **not** imply
diagonal intersection — at `w = 2` the quadrilateral
`(-1,0), (2,-1), (1,0), (2,1)` is a simple (concave) Jordan curve
with marks in strict cyclic order and disjoint diagonals.  A single
cyclic configuration in fact imposes no restriction on `w` beyond
`w ∉ {±1±i}` (shared-endpoint corners).  Confinement follows only
under extra hypotheses (convexity, clean chords).  No Jordan
separation machinery exists in the repo or Mathlib, and adding it
would not yield confinement or exclusion; the missing input is a
selection/global argument distinguishing the two-mode family, not
Jordan separation per se. Sector + intersection gives
`0 < re w ≤ 1`, `|im w| < 1`, `‖w‖² < 2`
(`sector_offset_bounds_of_diagonalsIntersect`), and with the
protected gap, under square exclusion sector offsets lie in a
compact sector annulus `η ≤ ‖w‖`, `0 < re w ≤ 1`, `‖w‖² < 2`
(`sector_family_confined`, diagonal intersection as explicit extra
hypothesis). Sector points with intersecting diagonals, distinct
vertices, and `w ≠ 0` exist at configuration level
(`sector_point_not_excluded`, `w = 1/2`), so confinement cannot be
upgraded to exclusion at a single configuration either.

### Remaining obstruction

Unchanged in kind, with one route now proved dead: a global input
across carriers/scales — arbitrarily small midpoint offset at fixed
positive scale (route (1)), `H_cyc` cycle construction, C4-G
hypothesis realization, or an equivalent parity/degree theorem
seeing the curve beyond direction/order/sign/sector data. Full
`lake build` + `ReviewChecks.lean` in CI remains the verification
gap. C4/ROOT remain open.

Regression test for any future exclusion-flavoured argument: it must
fail on `γ(z) = z + (1/10)z²` with the middle carrier, where
`w = 0.2 e^{iθ}` sweeps the sector at constant modulus — convex,
exact-level, cyclically ordered and harmonic throughout.  The only
viable exclusion form is a selection principle on exact data that
this family fails (extremal carrier, minimization of `‖w‖` over
length-`e` perpendicular pairs with first variation under global
square-freeness, or explicit extra properties of a chosen carrier),
or a cobordism in the full `(w, r)` perpendicular-configuration
space interpolating the equal-diagonal sector slice and the centered
`Config` slice.  All conjectural at present.

## Constructing H_cyc from Nielsen/Fung rhombi (December 23, sixth pass)

**Lean** (`SquarePeg/PrescribedDirectionCycle.lean`, 491 lines;
spot-built; axiom audit on 14 main theorems: only `propext`,
`Classical.choice`, `Quot.sound`). Route (2) is **not** closed.
This pass measures the exact logical distance from the classical
prescribed-direction rhombus theorems to `H_cyc`, and formalizes
the extra inputs that would close it. Nielsen/Fung themselves are
**not** formalized and appear only as labelled hypotheses.

### Literature statements (verified)

- **Nielsen** (M. J. Nielsen, "Rhombi inscribed in simple closed
  curves", *Geometriae Dedicata* 54 (1995), 245–254,
  https://link.springer.com/article/10.1007/BF01265340): for any
  simple closed curve `J` and any line `L`, `J` contains the four
  vertices of a rhombus with two sides parallel to `L`; the cyclic
  order of the vertices agrees with their order on `J`
  (alternating); and the diameters of the rhombi so produced, one
  for each line, may be bounded away from zero. So Nielsen gives:
  side direction (unoriented), alternating, uniform diameter
  floor — exactly a `FlatConfig γ d` floor — but no diagonal-ratio
  control (arbitrarily flat allowed), no uniqueness, no continuous
  selection in `L`, no parity.
- **Fung** (A. T. H. Fung, "Every Jordan curve inscribes
  uncountably many rhombi", arXiv:2010.05101; Geom. Dedicata 215 (2021), 421–441): a rhombus "of angle
  θ" has diagonals at angles `θ` and `θ+π/2` (so θ is modulo
  `π/2`, unoriented). There is an open interval of angles realized;
  if `γ` has no special corner (a point `p` such that both lines
  of angles `θ` and `θ+π/2` through `p` meet `γ` only at `p`;
  intuitively the curve lies in one quadrant at `p`) then all
  angles are realized;
  precisely, no special corner of angle `θ` implies a rhombus of
  angle `θ` (Prop. 1.6). No uniform diameter floor, no alternating
  claim in the statement as quoted, no selection, no parity.
  `PrescribedFlatDirection` below (every oriented `u`, fixed floor
  `d`) is therefore strictly stronger than Fung as stated.

Repo-internal substitutes: none. `centered_rhombus` has
uncontrolled direction; nested-disks/exact-carrier families sweep
offset slopes in non-centered pair space; `quarter_pairs` is
abstract. No prescribed-direction or direction-surjectivity result
for centered configurations exists in the repo.

### Where the construction breaks

1. **Fung existence = surjectivity, no parity.**
   `PrescribedFlatDirection γ d` (hypothesis) is equivalent to
   surjectivity of `flatDirCircle` on `FlatConfig γ d`
   (`prescribedFlatDirection_iff_surjective`). The two-circle
   countermodel has direction bijective on each sign class and
   even total parity, so existence per direction cannot assemble
   into `H_cyc` without branch/selection structure and oddness.
   Fung additionally has special-corner exceptions and no floor,
   so even surjectivity at fixed `d` is not literature-given.
2. **Nielsen side direction ≠ `flatDir`.** Side vectors `V∓W`
   satisfy the exact identities
   `(‖V‖+‖W‖)(V∓W) = dirVec p · (‖V‖∓i‖W‖)`
   (`sideVecMinus_identity`, `sideVecPlus_identity`), so side
   direction is `flatDir` rotated by `∓arctan(‖W‖/‖V‖)`, unknown
   in `[0,π/2]` with uncontrolled ratio. Sweeping the Nielsen
   line does not sweep `flatDir` with controlled winding.
   `NielsenSideDirection` formalizes the hypothesis;
   `sideVecMinus_ne_zero`/`sideVecPlus_ne_zero` and
   `nielsenSideDirection_scalar_ne_zero` record nondegeneracy.
3. **τ-permutation is not given.** A rhombus at direction `θ+90°`
   chosen by Nielsen/Fung need not be homotopic through
   `FlatConfig` to `step` of the rhombus at `θ`; both lie over
   direction `i·u`, so this is a fiber-homotopy condition on the
   `flatDir` fibers, about which existence theorems say nothing.

### Exact extra inputs that close it (formalized conditionals)

- `DirectionBranchFamily`: finitely many continuous
  direction-parametrized branches `s i : Circle → FlatConfig γ d`
  with `flatDir (s i u) = c i · u`, permuted up to homotopy by
  `step`, odd branch count. Then `hcyc_of_directionBranchFamily`
  and `square_of_directionBranchFamily`. Oddness is the Emch
  parity input; branches/finiteness/permutation are the selection
  input. Nielsen/Fung provide none of these.
- Single selection: continuous `s` with `flatDir (s u) = u` plus
  fiber homotopy `LoopHomotopic (stepLoop s) (z ↦ s (i·z))` gives
  `H_cyc` (`hcyc_of_selection_fiber_homotopy`, via
  `loopHomotopic_rotate_quarter` and `loopHomotopic_trans`).
  Pointwise `step (s u) = s (i·u)` also suffices
  (`hcyc_of_selection_step_compatible`) but is square-strength on
  its face: `imbalance_selection_quarter_turn` forces imbalance
  sign flip over a quarter turn.

### Remaining obstruction

Unchanged in kind: construct branches/selection with odd parity
from Jordan geometry (Emch input), realize C4-G hypotheses, or
route (1) small offset at fixed scale. Nielsen/Fung existence,
even imported as black boxes at full strength, leaves selection,
τ-permutation, and oddness untouched; Nielsen's uniform diameter
floor is the one ingredient matching `FlatConfig`, but its side
direction is the wrong angle by an uncontrolled
`arctan(‖W‖/‖V‖)`. Full `lake build` + `ReviewChecks.lean` in CI
remains the verification gap. C4/ROOT remain open.

## Nielsen mountain-climbing branch structure (December 23, seventh pass)

**Lean** (`SquarePeg/NielsenFamily.lean`, 1237 lines; spot-built;
axiom audit on 16 main theorems: only `propext`,
`Classical.choice`, `Quot.sound`). Route (2) is **not** closed.
This pass asks whether Nielsen's mountain-climbing *proof*
supplies branch structure over the line direction that the
theorem statement does not. Answer: no — the connectedness in
the proof is fiberwise (fixed line, separation parameter, in
parallelogram space), and even granting a connected
side-surjective family in `FlatConfig γ d` does not close
route (2), by sign constancy and a formalized countermodel
decoration. One positive correction: the side-angle distortion
does not hurt loop winding parity.

### Nielsen's proof structure (sources; verified vs reconstructed)

Access caveat: Nielsen's full text is paywalled; the detailed
sketch below is from a secondary exposition (Apró, *Triangles
and Quadrilaterals Inscribed in Jordan Curves*, ELTE BSc thesis
2023, §6.3, https://www.math.elte.hu/thesisupload/thesisfiles/2023bsc_alkmat3y-fjabh3.pdf),
not Nielsen's text. Verified from the abstract
(https://link.springer.com/article/10.1007/BF01265340): rhombus
with two sides parallel to any given line, cyclic order
agreeing, diameters bounded away from zero uniformly in the
line. Nielsen's references include Goodman–Pach–Yap (1989),
Homma (1952), Keleti (1993), confirming mountain climbing is
his tool; it is an equal-height traverse, not an argmax.

Polygonal case, as exposited: rotate so `L` is horizontal;
extreme points `z_min, z_max` split `J` into arcs `A_1, A_2`
with height profiles `v_1, v_2`. The polygonal mountain
climbing theorem (Homma) gives reparametrizations with
`v_1∘r = v_2∘s`: a continuous path of horizontal chords from
the degenerate chord at `z_min` to that at `z_max`, height
non-monotone (backtracking allowed). With
`δ(t) = |x_1(t) - x_2(t)|` maximal at `t^*`, equal-width pairs
`t_1 < t^* < t_2`, `δ(t_1) = δ(t_2) = d`, give parallelograms
with horizontal sides of length `d`; side ratio ranges over
`(0, ∞)`, so ratio `1` occurs: a rhombus. (Reconstruction:
the exposition asserts continuity of the ratio in `d`, but
`t_1(d), t_2(d)` are not canonically choosable; the clean
repair is a second mountain-climbing step on
`δ|_[0,t^*]` and `δ|_[t^*,1]`, giving a path of equal-width
pairs from `(0,1)` to `(t^*,t^*)` along which the ratio is
genuinely continuous, `→ 0` and `→ ∞` at the ends. This is
presumably Nielsen's argument but was not verified in his
text.) Alternating order is immediate: two vertices on each
arc, in arc order. General curves: polygonal approximation
plus nondegeneration certification (Aslam et al.,
https://arxiv.org/pdf/1806.02484); the diameter-floor mechanism
was not verified in accessible sources and does not follow
from the bare ratio argument.

### What branch structure that yields

Fiberwise only: for fixed `L`, a path/continuum of
parallelograms joining two degenerate ends, ratio surjecting
onto `(0, ∞)`. The intermediate parallelograms are not
perpendicular-diagonal configurations, so the family does not
lie in `FlatConfig γ d` except at the rhombus point. Over the
line direction, every choice is noncanonical (extreme points,
arcs, climbing path — the equal-height set is a finite graph
with genuine branching in the PL case — `t^*`, ratio
crossing), and polygonal approximation destroys what little
coherence there was. For free from Nielsen + floor one gets
only a compact solution set `Σ` projecting surjectively to the
direction circle (upper hemicontinuity), which does not imply
a component projecting onto an interval, finite branches, a
`step`-permutation, or parity. This is the meandering /
connectivity / uniqueness obstruction to Ogilvy's "rotate the
line and wait for a square" (Pak's slides,
https://math.ucla.edu/~pak/lectures/Slides/square-talk-penn-state.pdf;
note the slides misstate Nielsen as prescribing a diagonal).
Emch's odd-component argument is exactly the missing
structure, available only under analyticity/genericity
(Matschke's survey). Later continuum substitutes (Wright's
component formulation, Fung's pseudopath) are still fiberwise
or interval-of-angles, not branches over the direction circle
with quarter-turn permutation.

### Lean: connected family hypothesis, sign constancy, countermodel

`ConnectedNielsenFamily γ hd` (labelled hypothesis, not a
theorem, and not claimed to follow from Nielsen's proof): a
connected `K ⊆ FlatConfig γ d` meeting every oriented side
direction (`SideParallel`). Proved:

- `imbalance_pos_iff_of_mem_connected`: under square
  exclusion, imbalance sign is constant on any connected
  `K ⊆ FlatConfig γ d`; likewise along paths
  (`imbalance_pos_iff_of_path`). A connected Nielsen family
  lives in one sign class; alternating restriction and ratio
  control do not change this.
- `square_of_connected_step_mem` /
  `square_of_connectedNielsenFamily_meets_step`: a connected
  family meeting its quarter-turn image contains a square.
  Connectedness + side-surjectivity do not provide the meeting.
- `countermodel_nielsen_family`: the abstract two-circle
  countermodel carries a connected side-surjective family
  (side direction decorated with constant ratio `r = 2`,
  correction angle `-arctan 2`, consistent with `δ = +1`),
  exchanged by `τ` with the other sign class, `δ` nowhere
  zero. So connectedness + side-surjectivity + ratio control +
  alternating label, as formal data, do not force both signs,
  a `step`-meeting, odd parity, or a square. Formalism
  statement only, not about an actual Jordan curve.

### Lean: side winding parity = diagonal winding parity

Positive correction to the sixth pass's "wrong angle" framing.
Normalized side directions satisfy
`sideDirMinus p = flatDir p * correctionMinus p`
(`sideDirMinus_eq_flatDir_mul_correction`, similarly plus),
where the correction lies in the closed quarter arc
`exp(-i·[0, π/2])` (real part nonnegative) and has an explicit
continuous square root `(1+q)/‖1+q‖` on `FlatConfig γ d`
(`sqrtRightHalf_sq`, `sqrtCorrectionMinus_sq`). Hence
`oddWinding_sideDirLoopMinus_iff` /
`oddWinding_sideDirLoopPlus_iff`: a loop in `FlatConfig γ d`
has odd side-direction winding parity iff it has odd
`flatDir` winding parity. The unknown `arctan(‖W‖/‖V‖)`
correction kills transfer of surjectivity, not of loop parity.

Exact extra input, side form: `SideBranchFamily` — finitely
many continuous branches over the oriented side-direction
circle (chosen side pair per branch), `step`-permuted up to
homotopy, odd count — implies `H_cyc` and a square
(`hcyc_of_sideBranchFamily`, `square_of_sideBranchFamily`).
Mountain climbing supplies none of branches over `L`,
finiteness, permutation, or oddness.

Sharp positive conditional: literal `RP¹`-periodicity.
`square_of_nielsen_rp1_selection`: a continuous selection
`s : Circle → FlatConfig γ d` with chosen side direction
squaring to the parameter for every parameter (branch
switching between side pairs allowed, flat points allowed)
contains a square. Proof: `H(w) = flatDir(s w)²/w` has
`re H(w) = (‖V‖²-‖W‖²)/(‖V‖²+‖W‖²)` in either branch, sign
constant under square exclusion, so `H` lies in an open
half-plane, has a continuous square root
(`has_sqrt_of_re_pos`/`has_sqrt_of_re_neg`), and that would
give a square root of the identity loop. An oriented
selection (period `2π`) exists in the countermodel; `τ²`-
identification is the natural even behaviour, `τ`-identification
is square-strength. Nielsen gives existence per line, not a
continuous section over `RP¹`.

### Remaining obstruction

Unchanged in kind: branches/selection with odd parity from
Jordan geometry (Emch input, regularity, or uniform
nondegeneration for approximating branches), C4-G hypothesis
realization, or route (1) small offset at fixed scale.
Fiberwise mountain-climbing connectedness, and even a granted
connected side-surjective family, are now proved insufficient
as formalisms. Full `lake build` + `ReviewChecks.lean` in CI
remains the verification gap. C4/ROOT remain open.

## Realizing Dec 19–20 C4-G hypotheses (December 23, eighth pass)

### Inventory

Nine families cluster into four hypothesis bundles: N (neutral
two-limit, Dec 19: `four_tracks`, `radial_families`,
`two_orders`, `farthest_contacts`), A (axial paper conditional;
Lean finite-word selection only), E (encounter/mirror:
`unit_pair`/`scales`, `unit_alternative`, `Mirror.alternative`),
U (unit-pair transport/nesting: `UnitPair.transport`,
`signed_transport`, `Nested.ordered`). Registry status `lean`
means the conditional implication is verified, not
realizability. No input bundle is constructed from an arbitrary
Jordan curve anywhere in the repo: `Sectors`, `Calibrated`,
`Reading`, `Parents`, `UnitPair` are only ever consumed, never
constructed (grep-verified).

Classification: square exclusion and Jordan parametrization are
free. Charts are paper Schoenflies, Lean-missing (model case
realized below). `BoundedSlices` is paper bounded-lift, near-free
given charts. Constant labels and `prev`/`diag` are free given
family+charts. The preconnected parent family in the correct
sign/label state, the two `LongBC` limits with access `0` and
`1` on the same family, the axial same-tip limits, and the
encounter `Ends`/`Second`/barrier inputs are collapse/concentration
data: false on the unit circle, the two-mode curve, and any
`C¹` curve (coalescing parameters force leg `→0`, contradicting
perpendicularity against a tangent limit), and unproved under
square-freeness. `NoExtra`, `Only`, and `¬Separates` are
selection/minimality properties, false as stated for an
arbitrary encounter/family, with structured failure branches
(extra quarter pair, extra wall parent, short returns). None of
the Dec 19–20 hypotheses is literally circular or
square-equivalent: even `UnitPair + NoExtra + Only + ¬Separates`
yields only the quartet/midpoint-or-strict-comparison alternative
(`Nested.ordered`), and squares do not imply the package
(circle). The square-strength objects remain the Dec 23 ones
(`HCyc`, odd branch parity, additive index, `RP¹` selection).

### Lean: `C4Realization.lean`

- **Charts realized in the model case.** `unitCircleSectors` and
  `unitCircleCalibrated` construct the full compatible chart
  bundle for `γc t = exp(2πit)`: signed test `ρ z = 1 - ‖z‖`,
  exterior `‖z‖ ≥ 1`, phase `α = bearing`, and both lifts given
  by `chartLift X Z = 1/2 + arg(1 - Z/X)/(2π)`. The formula
  works because `Re(1 - Z/X) > 0` whenever `‖Z‖ ≤ ‖X‖` and
  `Z ≠ X` (`re_one_sub_div_pos`), so `|arg| < π/2` on both
  sides and the gap lies in `(0,1)`. For a general Jordan curve
  this is exactly where Jordan separation/Schoenflies enters: a
  signed test vanishing exactly on the curve, a phase extending
  the parametrization, and continuous argument lifts. That
  construction is a formalization gap, not a mathematical
  obstruction, and is not square-strength.
- **`Only` is not obtainable by shrinking.**
  `only_not_by_shrinking`: a preconnected arc of triples
  crossing the wall `pivot = 0` three times, such that every
  preconnected subset containing the two endpoint parents also
  contains the middle wall triple; hence no preconnected
  subfamily containing both parents satisfies `Only`
  (`only_not_by_shrinking'`). `Only` is a genuine topological
  selection assumption.
- **Interior parents are non-circular content.**
  `norm_prediction_eq_one_of_unit`: unit `D, B, C` with
  `C - D = i(B - D)` force `‖B + C - D‖ = 1`. Hence
  `parents_empty_unitCircle`: a `Parents` family for the unit
  circle charts is empty, since `ρ(prediction) > 0` is
  unsatisfiable. The encounter/parent package lives in the
  singular concentration regime, not generic geometry.
- **Barrier ⇒ diagonal contact.** `separates_diagonal_contact`:
  applying `Blocks` to the segment `D → C` gives a return point
  `t·i`, `0 < t ≤ 1`; unwinding `Mark`/`swap` places an actual
  curve point on one of the four open diagonal segments
  (`D→Q`, `D→Q′`, or clockwise siblings) at scale
  `t/√2 ≤ 1/√2` — the axial contact type. Corollary
  `quartet_or_diagonal_contact`: under the full transport
  package, either the nested quartet alternative or a genuine
  diagonal contact in a testing arc. Caveats: single contact,
  no selection/count/sign; barrier connectedness used only via
  `Blocks`; this does not exclude the barrier or give a square.
  Excluding the barrier by minimality is blocked exactly where
  needed (collapse legs `→0`, no attained minimum, no floor),
  and under `NoExtra` a short return does not yield a smaller
  parent, so descent is not automatic.

### Remaining obstruction

Charts for a general Jordan curve are formalization debt
(Jordan/Schoenflies). The irreducible geometric core is
selector-state extraction: one preconnected genuine family in
the correct sign/label state carrying both diagonal limits, or
a unit encounter with a preconnected interior parent set, plus
case analysis on `NoExtra`/`Only` failure and exploitation (not
exclusion) of the short-return barrier. Existing unconditional
families (exact carrier, ordered kite/sector, centered rhombus)
are the wrong type (diagonal pairs/kites) with no proved bridge
to parent triples. Next candidates: upgrade diagonal contact
to a continuum/degree via a family of paths, feed `NoExtra`/
`Only` failure branches back as descent alternatives, or build
the kite→parent bridge. Full `lake build` + `ReviewChecks.lean`
in CI remains the verification gap. C4/ROOT remain open.

## Diagonal contact to continuum/degree (December 23, ninth pass)

### Contact structure recap

`Separates A b s` packages a compact connected barrier `K`
every point of which is a `Return` (four arc types: direct/swap
x left/right testing arc), blocking every path `0 -> i` in the
unit disc.  `separates_diagonal_contact` discarded compactness
and connectedness and sampled `K` with the single segment
`t*i`.  Diagonal contacts are exactly `K` intersected with that
segment, relabelled by the four equations; the label is the
only sign data, with no crossing sign, multiplicity, or count.
`K` itself is not canonical (component/path-space choices
upstream), so contact parameter and label have no uniqueness
content.

### Lean: `DiagonalContact.lean` (new)

- **Continuum already present.** `Contact` (four types, norm
  clause of `Mark` dropped as redundant), `return_iff_contact`,
  `segmentContact_of_return` (pointwise unwinding),
  `separates_contact_continuum`, `separates_norm_interval`
  (norm image contains `[m,M]`, `0<m<=M<=1`, extremal radii
  attained), `separates_path_contact` (every test path meets a
  four-type contact), `separates_segment_contact_extremal`
  (segment parameter set compact nonempty; min/max attained,
  positive, each a diagonal contact; no `t->0` escape for a
  fixed barrier, though the floor is non-uniform across
  barriers).
- **Bearing dichotomy.** `separates_bearing_surjective_or_unit`:
  either some barrier point has norm `1`, or every direction
  `w : Circle` is the bearing of a barrier point
  (ray--arc--segment test path at radius above the maximum
  barrier norm).  Continuum statement only; chord (small bearing
  arc, unit norm attained in the limit case) and circle
  (winding 1) blockers show no degree is forced.  Convex curves
  (incl. two-mode at small epsilon) have no diagonal contact at
  all and `Separates` is false there (paper-level check): the
  barrier regime is genuinely nonconvex/concentration.
- **Parity/degree blocked at `Blocks` level.** `chord c`
  (full horizontal chord, `0<c<1`) blocks `0->i` by IVT on the
  imaginary part and meets the imaginary segment exactly once;
  `twoChord` (chords at heights `1/3`, `2/3` joined by a
  vertical connector at `re=7/10`) is compact connected, blocks,
  and meets the segment exactly twice.
  `blocks_contact_parity_not_forced` packages both.  Abstract
  models only, not claimed `Return`-realizable: parity/degree
  and any continuum claim for the segment contact set need the
  `Mark`/`swap` arc structure, not barrier topology alone.
  Bearing/winding is likewise unforced: a chord near `i` blocks
  with bearing in a small arc, so no loop or degree attaches.
- **Label cover + selector-state dichotomy (main result).**
  Under `UnitPair` endpoint values (`gamma b=1`, `gamma r=R`,
  `gamma c=i`, `gamma s=iR`) both arc images have endpoints of
  norm `sqrt(2)>1`, so on `K` the closed-arc label sets
  `K cap arcA`, `K cap arcB`, `K cap swap^{-1} arcA`,
  `K cap swap^{-1} arcB` are exactly the four contact types
  (endpoint exclusion `mem_Ioo_of_mem_arcA/B`), are compact,
  and cover `K`.  Under `NoExtra` direct labels are disjoint
  and swap labels are disjoint
  (`not_mem_arcA_and_arcB`): a common point gives
  `gamma y' = i*gamma y` across the testing arcs, the
  quarter-turn contact `NoExtra` forbids.
  `separates_label_dichotomy`: either `K` equals one label set
  (constant selector state carried by one testing arc), or a
  direct--swap interface unwinds to a reflection relation
  `gamma y' = R*conj(gamma y)` (left-left),
  `gamma y' = -R*conj(gamma y)` (right-right), or
  `gamma y' = i*R*conj(gamma y)` (cross-arc, either direction),
  with parameters in the open testing arcs.

### Verification

- `lake build SquarePeg.DiagonalContact`: success.
- Axiom audit (`#print axioms` on 8 main theorems incl.
  `separates_label_dichotomy`,
  `blocks_contact_parity_not_forced`,
  `separates_segment_contact_extremal`,
  `separates_bearing_surjective_or_unit`): only `propext`,
  `Classical.choice`, `Quot.sound`.
- Full pytest suite (`--ignore=tests/test_archive_scripts.py`):
  628 passed, 9 skipped.
- Full `lake build` / `ReviewChecks.lean`: not run (resource
  limits; overnight/CI decision pending).  Spot-build only.

### Remaining obstruction

The dichotomy is a case split, not descent: parent-producing
quarter-turn interfaces are exactly the `NoExtra`-forbidden
ones, reflection interfaces are not parent triples, and a
single-label barrier is not a triple.  No loop/winding/`H_cyc`
input, no quartet, no square.  Next candidates: exploit the
single-label case (barrier carried by one testing arc) or the
reflection interface against `Only`/opposite-signs; build the
kite-to-parent bridge; feed `NoExtra`/`Only` failure branches
back as descent alternatives.  C4/ROOT remain open.

## Tenth pass: single-label / reflection interface exploited

### Lean: `LabelBranches.lean` (new, 1,537 lines)

- **Single label = one parameter interval.**
  `eq_image_Icc_of_connected_subset_image` (connected compact
  subset of an injective arc image is an interval image) plus
  injectivity of `gamma` on each testing arc gives
  `single_label_arcA_interval` and the three siblings: a
  single-label barrier is exactly the image of a compact
  parameter interval inside one open testing arc, curve norm
  `<= 1/sqrt(2)` throughout.  It is a constant selector state,
  not a family of triples, and produces no quartet/square.
- **Wing sign / Only do not interact.**  `wing_sign_left`
  packages `UnitPair.opposite`: the label attaches one wing
  sign, the opposite sign lives on the other arc, its value is
  a two-case datum; opposite-signs forces no interface.
  `no_pivot_parent_left/right`: a pivot-`d` parent with first
  coordinate in a testing arc is exactly the quarter-turn pair
  `NoExtra` forbids, so `Only` receives no triple from the
  barrier.
- **Constant-norm obstruction.**  Given-`K` bearing dichotomy
  `bearing_surjective_or_unit_of_blocks`; constant sub-unit
  barrier norm in any single label is impossible
  (`single_label_arcA_constant_norm_false` and siblings):
  bearing surjectivity + equal norms force the forbidden
  quarter-turn pair.  Radius variation is precisely the escape.
- **Prediction contacts = exact payoff input.**
  `prediction_contact_left` and siblings: a negative
  prediction height `rho(P*gamma y0)` on the arc forces
  prediction contacts `P*gamma y in range gamma` on both sides
  of `y0` (IVT against positive endpoint heights
  `rho(P), rho(P*R) > 0`), three corners of a square whose
  fourth corner `i*gamma y` is exactly `NoExtra`-excluded.
  No sign control on `rho(P*gamma y)` is currently available;
  this is the named missing input for the direct-label branch.
- **Strengthened dichotomy.**  `reflection_of_interface`
  unwinds an actual interface point with norm bound
  `||gamma y|| <= 1/sqrt(2)`; `separates_label_dichotomy'`
  records single-label = no direct--swap interface with
  disjoint direct/swap traces, versus an actual interface
  point plus small reflection pair.
- **Same-arc reflection existentials are vacuous (correction).**
  `axis_exists_of_reflect_endpoints`: an arc from `a` to its
  reflection crosses the reflection axis.
  `reflection_left_axis_exists` / `reflection_right_axis_exists`:
  each testing arc has an axis point, so the left--left and
  right--right reflection disjuncts of the ninth-pass statement
  hold for every `UnitPair` with no barrier at all.  Only the
  interface point + norm bound (and cross-arc pairs) carry
  content.
- **Reflection geometry.**  `reflect_trapezoid`,
  `reflection_left_trapezoid`, `reflection_right_trapezoid`:
  isosceles trapezoid with arc endpoints, parallel sides, equal
  norms, distinct-or-axis-fixed; `reflection_cross_left_right`
  / `reflection_cross_right_left`: cross pairs automatically
  distinct, conjugate point excluded from the curve by
  `NoExtra`.  In all cases `NoExtra` excludes exactly the
  quarter-turn upgrade; no parent triple, descent, sign flip,
  or square follows.  Pairs cannot compose
  (`not_left_both_reflection_partners`,
  `not_right_both_reflection_partners`): a point with both a
  same-arc and a cross-arc partner would give the forbidden
  quarter-turn pair, since composing the reflections is a
  quarter-turn rotation.  Interface pairs form a partial
  matching; producing a composable pair is equivalent to
  producing the parent-producing interface `NoExtra`
  excludes.  The two cross existentials are equivalent as
  bare statements (`cross_reflection_iff`).
- **Swap-invariance conditional.**
  `reflection_of_swap_invariant_single_label`: if the barrier
  `K` were swap-invariant, every point of a single-label
  barrier would be an interface point, giving a reflection
  continuum.  Swap-invariance of the connected barrier is not
  known (only of the ambient return set).
- **Abstract consistency.**  `label_branches_consistent`:
  `Blocks` + label-cover models realize both branches (chord
  carried by one label; chord split direct/swap with interface
  point), with abstract `Only` and opposite wing signs
  adjoined.  Abstract only, not `Return`-realizable: label
  combinatorics plus those formal conditions exclude neither
  branch.

### Verification

- `lake build SquarePeg.LabelBranches`: success, no warnings.
- Axiom audit (`#print axioms` on 15 main theorems incl.
  `separates_label_dichotomy'`, `reflection_left_axis_exists`,
  `label_branches_consistent`): only `propext`,
  `Classical.choice`, `Quot.sound`.
- Full pytest suite (`--ignore=tests/test_archive_scripts.py`):
  629 passed, 9 skipped.
- Full `lake build` / `ReviewChecks.lean`: not run (resource
  limits; overnight/CI decision pending).  Spot-build only.

### Remaining obstruction

Both dichotomy branches are consistent dead ends against
`Only`/opposite-signs/`NoExtra` as stated.  Either branch pays
off only with new structure: prediction-height sign control
`rho(P*gamma y)`, swap-invariance of the barrier, radius
control on the barrier, or a kite-to-parent bridge feeding
contacts back into the parent family.  Next candidates: build
the kite-to-parent bridge; feed `NoExtra`/`Only` failure
branches back as descent alternatives; close the verification
gap (overnight full build / CI).  Route (2), C4, and ROOT
remain open.

## Eleventh pass: kite-to-parent bridge

Module: `SquarePeg/KiteParent.lean` (325 lines). Local only; no
push/PR/contact. Route (2)/C4/ROOT remain open.

### Both sides, precisely

Kite side (`Exchange.ordered_kite`, `exact_ordered_family`,
`Perpendicular.center_or_sector`): `gamma : Circle -> C`
continuous injective only; equal perpendicular diagonals on an
exact carrier, connected ordered family `U`, `CyclicMarks m`
(`m = +/-1`), offset `w` sweeping sector slopes, central kite
frame `Z-V, Z+(s-i)V, Z+V, Z+(s+i)V`, `s >= 0`, square iff
`s = 0`. No square exclusion, no normalization, no `R`-lift, no
signed test `rho`, no wing-sign/parent data.

Parent side (`Transport.Parents`, `Transport.UnitPair`):
`gamma : R -> C` with `SidePasting.Sectors` charts (`rho = 0`
iff on curve, `rho > 0` interior) and `Calibrated`
(period 1, injective on a period). A parent triple
`t = (t1,t2,t3)` has `t3 < t1 < t2 < t3+1`,
`gamma t2 - gamma t3 = i (gamma t1 - gamma t3)`, and
`0 < rho (gamma t1 + gamma t2 - gamma t3)`. `Parents` is a
preconnected family of such triples. Quartet payoff needs
`UnitPair` (two wall parents `(b,c,d)`, `(r,s,d)` at common
pivot, `gamma d = 0`, `gamma b = 1`, `gamma r = R`,
`gamma c = i`, `gamma s = iR`, order `d<b<r<c<s<d+1`), plus
square exclusion, `Only`, `NoExtra`. There is no repo adapter
from the Circle kite to this parametrization/charts, and no
lemma constructing `Parents`/`UnitPair`/`Only`/`NoExtra` from
geometric data. `OrderedKiteReal` therefore states the kite
frame directly in real parameters `d<x<y<z<d+1`.

### Vertex bridge: impossible (proved)

`kite_not_parent_adjacent` and rotations
(`kite_not_parent_adjacent_rot1/2/3`, with periodicity at the
wrapped marks): none of the four adjacent-vertex triples in
parent parameter order -- `(x,z,d)`, `(y,d+1,x)`, `(z,x+1,y)`,
`(d+1,y+1,z)` -- is a `ParentTriple`. In each rotation the
parent equation forces `s = 0`
(`kite_adjacent_equation_imp_offset_zero` for the first), and
at `s = 0` the predicted fourth corner is the remaining kite
vertex, on the curve, so `rho(prediction) = 0`, violating
strict interiority. Tests: two-mode sector kite at slope zero
has `s = 2|eps| > 0`, equation already fails; unit circle has
`s = 0` square kite and `Parents` empty
(`parents_empty_unitCircle`), prediction on the curve. So a
kite's vertices never form an interior parent, for either
reason depending on `s`.

### Conditional arc-contact bridge (exact hypotheses)

`parents_singleton_of_prediction_contact`: contact
`gamma y = gamma d + i (gamma x - gamma d)` in parameter order
with `0 < rho (gamma x + gamma y - gamma d)` gives
`Parents a {(x,y,d)}`.
`parents_singleton_of_prediction_height_sign_change`: a sign
change of `rho (gamma d + i (gamma x - gamma d))` along an arc
gives a contact by IVT, given the exact extra hypotheses that
contacts have preimages in parent order with interior fourth
corner. Kite/sector data supplies neither: the sweep controls
offset direction, not prediction height; protected gap forbids
small offsets under square exclusion; contact parameter order
and fourth-corner interiority are uncontrolled.

### Payoff delimitation

`parents_singleton` / `parents_range_of_continuous`: one
contact gives singleton `Parents`; a continuous path of parent
triples gives a `Parents` family (continuous selection is the
family-level extra input). `unitPair_of_parent_family`:
`UnitPair` assembles from exactly its defining data. A
singleton does not feed `Only`/descent/quartet; that still
requires two wall parents at a common pivot in unit
normalization in one preconnected family, charts/calibration,
and `Only`/`NoExtra` -- the C4-G selector-state core, which
kite data does not manufacture.

### Verification

- `lake build SquarePeg.KiteParent`: success, no warnings
  (spot-build only; full build/ReviewChecks not run, overnight
  decision pending).
- Axiom audit on 10 main theorems: only `propext`,
  `Classical.choice`, `Quot.sound`. No
  sorry/admit/native_decide/new axioms.
- Full pytest suite (`--ignore=tests/test_archive_scripts.py`):
  630 passed, 9 skipped. Lean-sources + registry subset:
  574 passed.

### Remaining obstruction

Prediction-height sign control with contact order and
fourth-corner interiority, continuous selection of contacts
into a preconnected family with two normalized wall parents,
charts, and `Only`/`NoExtra`; or feed `NoExtra`/`Only` failure
branches back as descent alternatives. Vertex-level kite data
is now proved insufficient, not merely unbridged.

## Twelfth pass (December 24): NoExtra/Only failure as descent

Pass criteria stated in advance: close = failure yields smaller
same-type instance / quartet / square with terminating measure;
kill = failure consistent with no descent, formalized;
conditional = exact extra hypothesis named.  Outcome:
conditional, naive forms killed.  New module
`SquarePeg/FailureDescent.lean` (434 lines).

Definitions: `NoExtra A b s = Clear gamma i b A.r /\ Clear
gamma (-i) A.c s`, `Clear gamma w p q = forall t in (p,q),
w * gamma t notin range gamma` (TransportWings.lean);
`Only T b r c s d = forall t in T, pivot t = d -> t = (b,c,d)
or t = (r,s,d)` (NestedParents.lean), consumed only via
`Nested.common` / `half_connected`.  Failure forms:
`noExtra_failure_iff`, `only_failure_iff`.

Overlap and location: extra triple with `x in (b,A.r)` or
`y in (A.c,s)` is a NoExtra failure
(`noExtra_failure_of_extra_triple_left/right`).  Under NoExtra,
extra triple satisfies `(x<b or A.r<x) and (y<A.c or s<y)`
(`extra_triple_location_of_noExtra`; endpoint exclusions by
injectivity on one period), four regions
(`extra_triple_cases_of_noExtra`).

Anti-descent / loop: repackaging expands left testing arc
(`extra_triple_interval_expands`); Only fails for original pair
and both repackagings in full T (`only_failure_loop`).  Pairing
extra triple with an endpoint in common normalization would
also need leg exactly 1 (both UnitPair legs unit, similarity
scales both); leg norms `||gamma y|| = ||gamma x||`, prediction
`sqrt2 * ||gamma x||` (`extra_triple_leg_norms`), no comparison
with 1 forced, rho not homogeneous.

Contact conditional: failure contact + order + interior
prediction = parent triple
(`parentTriple_of_noExtra_failure_left/right`); prediction on
curve = square (`square_of_contact_prediction_mem`), so under
square exclusion prediction-height sign is missing input.
Enlarging T preserves Parents iff closure condition
(`parents_insert_of_mem_closure`,
`mem_closure_of_parents_insert`).

Kills: clear-subinterval descent dead on unit circle, Clear
fails every interval both wings
(`not_clear_unitCircle_left/right`; no parent package there,
mechanism kill).  Real measures without floor do not terminate
(`exists_strictAnti_pos`).  Only-not-by-shrinking arc model is
topological only (no gamma/Parents/NoExtra position), so genuine
Parents shrinking is neither proved nor refuted.

Verification: `lake build SquarePeg.FailureDescent` success;
axiom audit 15 theorems only propext/Classical.choice/Quot.sound;
pytest counts in final report.  Full lake build / ReviewChecks
not run (CI gap).

Remaining: prediction-height sign + order + closure, leg floor
or scale inequality with same-scale partner and similarity
adapters, path/arc structure on T, or wall-slice compactness
turning inf rho(pred)=0 into limiting square.  C4/ROOT open.

## Thirteenth pass: extremal-contact dichotomy (December 24)

Pass criteria stated in advance: close = minimal-scale failure
point has correct order + positive height + scale bound giving
descent/parent/quartet/square, bad cases yielding smaller
configuration; kill = extremal point can have wrong order /
negative height / sigma>=1 with no smaller configuration;
conditional = exact extra hypothesis named.  Outcome:
conditional, with uniform bound and positive height killed at
contact level.  Module `SquarePeg/ExtremalContact.lean`.

Contact sets closed including endpoints (unit scale wall
contacts): compact, minimal scale attained and <=1, no failure
hypothesis needed (`isCompact_contactSet`,
`exists_min_contactSet`).  Dichotomy across both wings
(`extremal_contact_dichotomy`): interior contact leg<1 minimal
among contacts on both wings, or all contacts both wings
leg>=1.  Second branch includes NoExtra
(`noExtra_imp_all_contacts_ge_one`): extremality cannot
contradict the live hypothesis.  First branch is leg-descent
scale hypothesis plus minimality decoration, not descent: one
smaller parent triple at best, no smaller UnitPair instance
(normalization not scale-invariant), no closure in T, no floor
across iterations.

Kills: sigma<=1/sqrt2 and uniform sigma<=1-delta false (unit
circle contacts everywhere scale exactly 1,
`contactSet_unitCircle`, `no_uniform_scale_gap`; radial dip
models give m arbitrarily close to 1, paper-level).  Positive
height at extremal point false from contact data alone (circle
height 1-sqrt2<0, `height_unitCircle_neg`; no UnitPair there,
mechanism kill).  Correct order unforced: partner unique in
open period (`exists_unique_partner_left`), avoids wall marks
at small leg (`partner_avoids_marks_left`), order correct or
reversed with partner left of c (`partner_order_left`); partner
in non-wing arc invisible to minimality.  Only partner in
(c,s) subcase and endpoint-component subcase (partner
continuity, not formalized) force order.  Flanking prediction
contacts in negative-height case give no smaller quarter
contact: prediction contact is not a quarter contact, scale
uncontrolled relative to sigma, minimality over quarter
contacts does not constrain them.

Height trichotomy packaged (`leftContact_height_trichotomy`):
prediction = P*gamma t (`prediction_eq_P_mul`); positive
height + correct order = parent triple; zero = square;
negative = flanking prediction contacts.  Under square
exclusion height nonzero (`height_ne_zero_of_no_square`), sign
free.

Verification: `lake build SquarePeg.ExtremalContact` success, no
warnings; joint import of all thirteen pass modules clean;
axiom audit 18 theorems only propext/Classical.choice/Quot.sound;
comment-stripped grep no sorry/admit/native_decide/axiom;
pytest counts in final report.  Full lake build / ReviewChecks
not run (CI gap).

Remaining: sigma>=1 branch consistency with full package +
square exclusion, order/height control at interior minimizer,
scale comparison for flanking prediction contacts, closure in
T, terminating measure.  Next: path/arc structure on T, or
wall-slice compactness turning inf rho(pred)=0 into limiting
square.  C4/ROOT open.

## Fourteenth pass (2026-12-24): path/arc structure on T

Pass criteria stated in advance. Close: enough path/arc
structure on genuine Parents families (or wall slice) that
adjacent wall crossings yield an Only subfamily, or shrinking
genuine Parents to an Only subfamily is possible. Kill:
path-connected (even arc) family with finite wall slice and
no Only subfamily containing both wall parents, formalized.
Conditional: exact extra hypothesis named and shown
sufficient. Outcome: conditional, with path structure alone
killed.

Definitions pinned. Parents a T: T preconnected subset of
Triple = R^3, pointwise order p<x<y<p+1, equation
gamma y - gamma p = i(gamma x - gamma p), prediction
interiority rho(gamma x + gamma y - gamma p) > 0. Only is
consumed only via Nested.half_connected / Nested.common to
select one connected half. No prior path/arc/local-connectedness
result about Parents or Triple families exists in the repo;
JoinedIn/IsPathConnected hits are planar open-set arguments.

Proved in SquarePeg/ParentPath.lean:

- Parent locus relatively open in closed equation set
  (parentLocus_eq_open_inter_closed): order set open,
  height set open (rho continuous from Sectors, gamma
  continuous), equation set closed. Parents iff preconnected
  plus containment in locus. No manifold/local path structure
  follows: gamma merely continuous, no implicit function
  theorem at singular points. C1 + rank-2 differential would
  give local 1-manifold structure; analytic gamma would give
  locally path-connected analytic set; neither is available,
  and neither would imply Only (paths cross walls repeatedly).
- All two-coordinate projections injective on locus
  (locus_eq_of_fst_pivot_eq, locus_eq_of_snd_pivot_eq,
  locus_eq_of_fst_snd_eq; last via (1-i)gamma p =
  gamma y - i gamma x and p in interval of length <1).
  Wall slice graph of injective partial function both ways
  (wall_eq_of_fst_eq, wall_eq_of_snd_eq); extra wall triple
  has both coordinates distinct from both wall parents
  (extra_wall_coords_ne). Projections are in fact
  homeomorphisms onto images by a subsequential-limit argument
  (paper-level, not formalized; payoff limited since
  half_connected already abstracts the planar separation use).
- Sharp characterization: Only subfamily exists iff wall
  parents remain connected after deleting other wall points
  (exists_only_iff_connectedComponent, via unitPair_of_subset
  transfer); one off-wall component with both parents in
  closure suffices (exists_only_of_component_closure), no
  path needed. Sign coherence of one half is strictly weaker
  than Only (sin^2 arc variant, paper-level).
- Adjacent crossings suffice: path in T left-to-right wall
  parent, interior pivot != d, gives Only on range
  (only_of_clean_path), Parents on range, and common leaning
  half without assuming Only for T (common_of_clean_path,
  common_of_adjacent_crossings for a subpath between adjacent
  crossings).
- Arc countermodel: t |-> (t,0,sin pi t), t in [0,2],
  injective, path-connected (arcFamily_pathConnected,
  arcTriple_injective), wall slice exactly
  {(0,0,0),(1,0,0),(2,0,0)} finite (arcFamily_wall,
  arcFamily_wall_finite), yet every preconnected Q containing
  both endpoints contains (1,0,0) by first-coordinate IVT, so
  Only fails (arcFamily_no_only_subfamily). This kills, as
  formalisms: path-connectedness, arc structure, local path
  structure of the family, finite wall slice, finite wall
  crossings, wall-crossing walk extraction. It is abstract,
  not realized by a genuine gamma; whether genuine Parents
  can realize separating extra wall triple in one component
  is open (expected generically, no construction in repo;
  unit circle Parents empty, two-mode kite vertices fail
  parent equation). Sine-type preconnected non-path-connected
  genuine components and Cantor wall slices likewise not
  excluded elementarily (rotation-intersection of Jordan
  curves can be Cantor-like; realization with order/rho side
  conditions open).

Verification: lake build SquarePeg.ParentPath success;
axiom audit main theorems only propext/Classical.choice/
Quot.sound; pytest counts in final report. Full lake build /
ReviewChecks not run (CI gap).

Remaining: produce adjacent wall crossings from Jordan
geometry, or genuine realization/obstruction for separating
extra wall triple, or wall-slice compactness turning
prediction-height infimum 0 into limiting square. C4/ROOT
open.

## Fifteenth pass (Dec 24): wall-slice compactness

Module: SquarePeg/WallSlice.lean (487 lines). Criteria in
advance: close = height infimum 0 forced and limiting square
extracted; kill = degenerate limits or infimum 0 not forced;
conditional = exact floors named. Outcome: conditional,
infimum-forcing killed as a formalism.

Proved (Lean, axioms clean): wall locus closure compact
inside closed wall set (non-strict order, equation, height
>= 0); exact classification of closed-wall points into
collapse (leg zero, height zero), genuine square (height
zero, leg nonzero; prediction on curve completes
gamma d, gamma x, gamma y, pred), or parent triple (height
positive forces strict order by calibration: boundary order
identifications each force leg zero hence height zero).
Height -> 0 sequence subsequentially converges to square or
collapse (leg -> 0). Leg floor, or parameter separation
d+eps <= x <= d+1-eps (leg floor by calibration + compactness
of the parameter interval), excludes collapse: square.
Height floor <=> leg floor up to square: height floor gives
leg floor (leg norm attains positive minimum on compact
closure, vanishing only at height-zero collapse points);
leg floor gives height floor or square (dichotomy collapse
branch contradicts floor). Under square exclusion: height
infimum zero on wall locus iff leg infimum zero.

Not forced: finite wall locus has positive height floor;
height positivity on closure iff positive floor. Infimum
depends on chosen T: an Only subfamily has two-point wall
slice, infimum = min(rho(1+i), rho((1+i)R)) > 0, so forcing
infimum zero for every UnitPair family would refute Only
existence. Preconnectedness gives pivot interval, not wall
accumulation (arc models). No repo theorem bounds rho(pred)
below on a wall slice; protected gaps are fixed-scale
statements in other variables with no adapter to wall rho.

Collapse examples (paper-level, sectors bundle not
constructed): square curve corner at pivot, x=t/4, y=1-t/4,
pred=(1+i)t interior, height min(t,1-t): infimum zero at
wrap collapse (x,y)->(d,d+1) and at noncollapse square limit
t->1. Restricting t away from ends gives positive infimum
genuine family (no UnitPair pair). Collapse is local at
pivot: impossible at C1 regular pivot (tangent directions
+-u vs +-iu); polygon corner wrap collapse iff incoming ray
is quarter-turn of outgoing with convex quadrant interior.
Whether collapse coexists in one T with both wall parents
plus square exclusion: open. Positive-infimum branch:
closure compact inside parent locus, leg/height floors,
parameter separation from endpoints/diagonal -- a protected
slice where degree/parity could apply, but does not imply
Only or finiteness.

Verification: lake build SquarePeg.WallSlice success, no
warnings; joint import of fifteen pass modules clean; axiom
audit 14 main theorems only propext/Classical.choice/
Quot.sound; comment-stripped grep clean; pytest counts in
final report. Full lake build / ReviewChecks not run (CI
gap).

Remaining: exclude collapse from global UnitPair topology
(local corner geometry permits it), exploit positive branch
as protected slice, prove wall-deletion connectivity or sign
coherence, or partner-continuity order. C4/ROOT open.

## Sixteenth pass (Dec 24): exclude collapse from global UnitPair topology

Module: SquarePeg/CollapseExclusion.lean. Criteria in
advance: close = collapse sequence in a genuine UnitPair
family leads to contradiction/square; kill = collapse
compatible with package constraints formalized so far;
conditional = exact extra hypothesis named and sufficient.
Outcome: conditional, with a sharp in-T versus global
distinction.

Package pinned: UnitPair (TransportUnit.lean) has exactly
calibrated, parents (preconnected + pointwise), left
(b,A.c,d) in T, right (A.r,s,d) in T, gamma d = 0,
gamma b = 1, b < A.r, A.c < s. Marks order
d < b < A.r < A.c < s < d+1; gamma A.r = A.R, gamma A.c = i
from Reading data; gamma s = i*A.R derived. NoExtra, Only,
square exclusion, maximality are NOT fields of UnitPair;
quartet/alternative consume UnitPair + miss + Only +
NoExtra. No maximality notion for T existed in repo;
Parents/UnitPair are only consumed or repackaged, never
constructed from curve data alone. WallSlice theorems take
only Calibrated; wall locus is global, not T slice.

Proved (Lean, axioms clean): both wall parents unit leg;
Only => every wall triple of T leg exactly 1
(only_wall_leg_eq_one); height -> 0 sequence in T + Only
=> square; collapse sequence in T => not Only. Global
collapse sequence eventually leaves every Only family
(collapse_eventually_not_mem_of_only): Only excludes
collapse in T, not in the global wall locus. Collapse
parameter modes exactly left (d,d), wrap (d,d+1), right
(d+1,d+1) subsequentially (collapse_parameter_modes, by
compactness + calibration endpoint forcing); wrap mode
eventually x < b and s < y (straddling, NoExtra-compatible
region). Maximality includes collapse: connected component
of parent locus at left wall parent is a maximal UnitPair
family extending T, and collapse inside it refutes Only
for it (maximal_family_contains_collapse); maximality
alone cannot exclude a collapse sequence in the same
component. Collapse forces quarter-turn tangent direction:
normalized first leg subsequentially -> unit u, normalized
second leg -> i*u (collapse_tangent_direction). Regularity
sufficient: nonzero HasDerivAt at pivot excludes collapse
(no_collapse_of_hasDerivAt), via slope-direction limits
normDir -> normDir v at left end, -> -normDir v at period
end, in all three modes contradicting i*w = +-w.

Paper-level / open: square-corner curve at pivot realizes
wrap collapse triples with interior prediction and fails
regularity, showing derivative hypothesis does work;
sectors bundle and a full UnitPair + NoExtra + Only-family
realization on an explicit curve are not constructed in
Lean, so global collapse + wall parents + NoExtra + Only
subfamily + square exclusion coexistence remains open.
Any exclusion proof must use square exclusion or
regularity essentially; package topology (preconnected,
maximal, NoExtra region, Only for a subfamily) does not
exclude global collapse by the formalized constraints.

Verification: spot-build, axiom audit, pytest counts in
final report. Full lake build / ReviewChecks not run
(CI gap).

Remaining: wall-deletion connectivity or sign coherence;
partner-continuity order; explicit-curve realization or
square-exclusion-essential collapse exclusion. C4/ROOT
open.

Explicit package-compatible collapse (paper-level, independent
analysis): R = e^{i pi/6}, polygonal Jordan curve
0 -> 1 (=b) -> R (=r) -> 3R -> (3,3) -> 3i -> i (=c) -> M -> iR (=s)
-> i/2 -> 0, where M is midpoint of i--iR bulged northeast by
(1+i)*0.01. Wall parents (b,c,d), (r,s,d) have interior
predictions 1+i, (1+i)R. Collapse triples: bottom-edge point a
and axis point ia, 0<a<1/2, prediction (1+i)a interior, leg
a -> 0, wrap mode straddling. A continuous path of parent
triples joins the wall parents with pivot = d only at endpoints
(pivot point iv(tau) on axis, x(tau) on segment b->r,
y determined by parent equation traversing offset chain
i -> M -> iR, prediction interior throughout), so Parents,
UnitPair and Only hold for that T, whose wall slice has
positive height floor while wall-locus height infimum is 0.
NoExtra holds: i*(segment b->r) is segment i--iR, not on curve
except endpoints (arc c->s bulged northeast); -i*(arc c->s) is
southeast offset of segment b->r, missing radial-out segment
(angle), bottom edge (imag part > 0), and far chain (radius).
Wing signs opposite. Square exclusion fails: polygonal Jordan
curve has inscribed square (standard theorem, paper-level).
Unit square itself does not carry package: prediction 1+i on
curve, no unit-modulus marks r,s; scaling fixes prediction not
marks. Sectors/Calibrated/Reading lift not constructed, so
Lean realization needs chart-existence input. Conclusion:
UnitPair + NoExtra + Only alone do not exclude global
collapse; square exclusion is essential, and excluding
collapse from package + square exclusion means producing a
square from collapse + package, the remaining global step.
Maximality/closedness of T also insufficient: collapse may lie
in another component, Only subfamily can exist regardless, and
relatively closed T is compatible with collapse sequence
converging outside locus; compactness of T excludes collapse
in T only. Sharp extra hypotheses: leg floor on wall locus
(equivalent to height floor up to square), regular pivot /
secant cluster sets avoiding quarter-turn relation, or square
exclusion used essentially.

## Seventeenth pass (2026-12-24): wall-deletion connectivity or sign coherence

Pass criteria stated in advance. Close: wall-deletion
connectivity, or sign coherence of one half sufficient for
the Nested.common conclusion, proved from package + square
exclusion / Jordan geometry. Kill: model satisfying package
(and square exclusion as far as realizable) where both
fail, or both equivalent to square/Only extraction.
Conditional: exact extra hypothesis named and shown
sufficient. Outcome: conditional, sign coherence killed as
a formalism, square-exclusion mechanism identified absent.

Definitions pinned. SignCoherent T d: exists e = +/-1,
IsPreconnected (T cap half pivot d e). Nested.common uses
Only in exactly one place, feeding half_connected to get
that preconnected half; downstream families/quartet/
alternative/ordered and quartet_or_diagonal_contact only
pass Only through, so sign coherence propagates through
the whole quartet dichotomy unchanged. Caveat: Only also
feeds collapse-exclusion wall-leg arguments
(only_wall_leg_eq_one etc.), which sign coherence does not
replace: the half contains the entire wall slice, extra
triples included, with arbitrary leg.

Proved in SquarePeg/SignCoherence.lean:

- signCoherent_of_only, common_of_signCoherent: sign
  coherence is exactly the common-half input, strictly
  weaker than Only(T).
- HalfSubfamily (some UnitPair subfamily inside one half)
  is the exact hypothesis common needs:
  common_of_halfSubfamily, halfSubfamily_of_signCoherent,
  halfSubfamily_of_onlySubfamily. Sign coherence and
  Only-subfamily existence are incomparable sufficient
  conditions (sin^2 arc; clean arc plus sign-changing spike,
  abstract), both strictly weaker than Only(T), both
  strictly stronger than half-subfamily existence.
- exists_extra_wall_of_not_signCoherent,
  exists_pivot_signs_of_not_signCoherent: incoherence
  forces an extra wall triple and both pivot signs. Pivot
  sign change forces a legal positive-height parent triple,
  not height zero; square exclusion controls height-zero
  wall points (pass 15 classification), not pivot crossings.
  No local mechanism: label/wing signs constrain testing-arc
  contacts, NoExtra only restricts extra-triple location to
  four regions, protected-slice floors are compatible with
  incoherence (below), Jordan separation does not fix the
  direction pivot leaves the wall parent.
- Arc countermodel arcOf f t = (7/20+t/20, 11/20+t/20, f t):
  injective, order p<x<y<p+1 for |f|<=1/4, all
  two-coordinate projections injective, no Only subfamily
  when f vanishes at 0,1,2 (first-coordinate IVT).
  f = sin(pi t)/4: three-point wall slice, both halves
  disconnected (signFamily_not_signCoherent), so
  wall-deletion connectivity fails too.
  f = sin^2(pi t)/4: sign-coherent, Only fails, no Only
  subfamily.

Genuine realization (paper-level, independent analysis):
R = e^{i pi/6}, eps = 1/10. Pivot interval [-1/4,1/4]:
gamma(p) = eps p. x-interval: X(t) = e^{i pi t/12}, unit
arc 1 to R. y-interval: Y(t) = iX(t) + (1-i)P(t) with
P(t) = eps sin(pi t)/4, exactly the parent equation;
gamma(c) = i, gamma(s) = iR, extra triple leg 1, Y
injective by real-part derivative. Prediction
(1+i)X(t) - iP(t), radius ~sqrt2, angles 45-75 degrees.
Gap extensions pass-16 style (real segment to 1; far NE
chain R -> 3R -> (3,3) -> 3i -> i enclosing prediction
arc; segment iR -> -eps/4) give a Jordan curve, smooth on
marked intervals, prediction arc interior with positive
height floor, leg floor positive. So UnitPair + genuine
gamma + Jordan + smoothness + finite wall slice +
projection injectivity + protected slice do not force sign
coherence or wall-deletion connectivity. Sectors/
Calibrated/Reading bundle not constructed in Lean, same
chart gap as pass 16.

What it does not kill: coherence under NoExtra or square
exclusion. NoExtra is impossible for this arc provably:
extra coordinates (2/5, 3/5) lie in both wings (b,r) and
(c,s), simultaneous left/right NoExtra failure, structural
for monotone coordinates. A NoExtra-compatible extra triple
(middle gap r<x<y<c, straddling, clusters) forces x(t),
y(t) both to fold; then Y(t) = iX(t)+(1-i)P(t) must factor
through folded y while X factors through folded x, and fold
pairings cannot synchronize since (x,y) is injective on the
locus. Generic 1-manifold intuition suggests no theorem
forbids it; no construction exists. That fold-factoring
problem is the sharp remaining realizability question, and
deriving coherence from square exclusion would require
manufacturing a square from incoherence, close to assuming
the route conclusion.

Exploiting the extra triple is the killed wall-crossing
walk: new wall pair needs unit leg, subfamily, Only/SC for
new pair, terminating measure (only_failure_loop);
splitting T at extra triple gives opposite leanings, which
quartet machinery cannot consume.

Verification: spot-build, joint import, axiom audit, pytest
counts in final report. Full lake build / ReviewChecks not
run (CI gap).

Remaining: NoExtra-compatible sign-incoherent realization
(fold-factoring) or coherence from NoExtra + square
exclusion; partner-continuity order; component-end
dichotomy exploiting collapse end. C4/ROOT open.

## Eighteenth pass (2026-12-24): component-end dichotomy

Pass criteria stated in advance. Close: maximal parent
component compact/closed with controlled ends, or escaping
sequence yields square or leg collapse, and under square
exclusion end classification yields sign coherence / Only
subfamily / common half or contradiction. Kill: wild ends,
or end control compatible with sign incoherence.
Conditional: exact extra hypotheses named and shown
sufficient. Outcome: conditional; end classification exact,
payoff killed as a formalism. The dichotomy is nearly
tautological as a route to the common half.

Proved in SquarePeg/ComponentEnds.lean:

- closedLocus (non-strict order, equation, height >= 0,
  varying pivot) is closed and contains closure(parentLocus).
  closedLocus_classification: collapse with endpoint modes
  (x, y in {p, p+1}), genuine square (height 0, leg nonzero),
  or genuine parent triple (height > 0 forces strict order
  by calibration). No fourth end type: order-boundary limits
  are collapse or square.
- closure_component_inter_parentLocus: a component is closed
  in the locus. Limit point in the locus lies in the same
  component (adjoining it preserves preconnectedness), never
  another component. Ends are genuinely outside the locus.
- maximalComponent = component at left wall parent, UnitPair
  extending T, maximal among Parents families containing it
  (pass-16 existential family, now named).
- end_classification / end_collapse_of_no_square /
  component_closed_or_end: component closed, or has a
  collapse-or-square end; under square exclusion ends are
  collapse-only.
- component_isClosed_of_no_square_no_collapse: square
  exclusion + no collapse points in closure => closed
  component. Collapse-absence is what regularity at every
  pivot would supply (pass 16 wall version); continuity does
  not (polygonal construction has collapse end in maximal
  component, paper-level).
- exists_subseq_tendsto_component_or_end: bounded-pivot
  sequences subsequentially converge in component or to
  classified end. Only other escape is pivot drift.
- shift_mem_parentLocus: locus invariant under period
  translation; component need not be.
  exists_wall_triple_of_pivot_wrap: component reaching pivot
  d+1 meets every intermediate wall slice; translated triple
  is extra wall triple in locus, but need not be in maximal
  component, need not have unit leg, contradicts neither
  Only-subfamily nor NoExtra. Pivot wrapping has no payoff.
- exists_height_floor_of_isClosed_bounded_pivot: closed
  bounded-pivot component compact, positive height floor
  (protected branch at component level).
- signFamily_compact_no_ends_not_signCoherent: sine arc is
  compact, closure = itself, no ends, yet sign-incoherent,
  no Only subfamily. End control in strongest form does not
  imply coherence as formalism over T constraints. Abstract
  arc, not genuine maximal component.

Open / paper-level: genuine maximal component under square
exclusion + NoExtra sign-coherent? Same open problem as
pass 17 (fold-factoring), not new. Wild end sets: Cantor
collapse end set plausible for genuine gamma (quarter-turn
corners at Cantor parameter set), not excluded, not
constructed; classification restricts end type, not end-set
topology or cardinality. Collapse end + package + square
exclusion still means producing square from collapse +
package (pass 16 remaining global step).

Verification: spot-build, joint import, axiom audit, pytest
counts in final report. Full lake build / ReviewChecks not
run (CI gap).

Remaining: NoExtra-compatible sign-incoherent realization
(fold-factoring) or coherence from NoExtra + square
exclusion; partner-continuity / endpoint-component order;
collapse end exploitation beyond classification (square from
collapse + package). C4/ROOT open.

Addendum (independent analysis, concurred): classification is
inclusion, not equality -- a square/collapse point in the
closed locus need not be in closure(L) (equation locus near
it may have only negative-height points); collapse at a pivot
requires quarter-turn secant directions there. Quotient
caveat: mod diagonal translation, translates of C can
accumulate onto C (pivot-unbounded recurrence) even with no
finite ends; quotient ends are separate. Abstract
countermodels strengthened: sine arc with collapse tails, and
drifting periodic profile (translation-invariant, wall slice
exactly three points, halves disconnected), so collapse-only
ends and translation invariance also do not imply coherence.
Formalized from this: shift_image_parentLocus,
shift_image_component_subset, pivot_unbounded_of_shift_mem
(invariant branch), maximalComponent_incoherent_outer_fold
(incoherence + NoExtra => outer-fold extra wall triple in
maximal component, four regions). Exact remaining obstruction:
exclude outer-fold extra wall crossing with opposite pivot
excursions in maximal component (compact, collapse-ended,
wrapping, or invariant), or prove half-subfamily directly,
from NoExtra + square exclusion + Jordan/sector geometry.

## Nineteenth pass (December 24): outer-fold / fold-factoring

Pass criteria stated in advance. Close (exclusion): outer-fold extra
wall triple with opposite pivot excursions impossible under NoExtra +
package, hence sign coherence of maximal component. Kill
(realization): explicit genuine γ, Jordan, normalized marks, NoExtra,
sign-incoherent maximal component (square exclusion necessarily
failing). Conditional: exact extra hypothesis named/shown sufficient.
Outcome: conditional. Neither realization nor exclusion obtained;
obstruction sharpened to branch pairing.

Proved in SquarePeg/OuterFold.lean (515 lines):

- Abstract folded arc: x: 7/20 → 1/4 → 9/20, y: 11/20 → 3/4 → 13/20
  (piecewise linear, both fold at t=1), pivot sin(πt)/4. Path-connected
  (foldFamily_preconnected), parent order throughout
  (foldFamily_order; boundary cases x=1/4, y=3/4 only at t=1 where
  pivot vanishes), wall slice exactly {(7/20,11/20,0), (1/4,3/4,0),
  (9/20,13/20,0)} with extra triple in straddling outer region x<b,
  s<y (foldFamily_wall), x+y = 9/10 + t/10 so (x,y) projection
  injective (foldArc_sum, foldArc_eq_of_fst_snd_eq), sign-incoherent
  (foldFamily_not_signCoherent: upper half x-IVT forces x=2/5 only at
  t=7/4 pivot<0; lower half y-IVT forces y=3/5 only at t=1/4
  pivot>0), no Only subfamily (foldFamily_no_only_subfamily, via
  coordinate-sum IVT). Region restriction + fold as formalisms over T
  do not exclude incoherence. Caveat: abstract arc, not γ-realized;
  (x,p)/(y,p) projection injectivity not formalized.
- Clean-arc conditional coherence: subfamily Q⊆T with first
  coordinates in [b,A.r] satisfies Only under NoExtra
  (only_of_fst_mem_Icc, via pass-12 extra_triple_location_of_noExtra);
  symmetric second-coordinate version (only_of_snd_mem_Icc);
  sign-coherent if preconnected containing both wall parents
  (signCoherent_of_fst_mem_Icc). Incoherence requires every route
  between wall parents to fold in both coordinates; monotonicity of
  either coordinate along a route likewise suffices (paper-level).
- Box normal form (parent_equation_box): pivot arc γp=(1-i)(p-d)/2,
  profiles γx=α+iφ, γy=ξ+ih ⇒ parent equation iff φ+ξ=0 and
  p-d=α-h. In a box with disjoint parameter intervals locus is fibre
  product of profiles φ, -ξ; pivot sign = sign(α-h); NoExtra exactly
  α≠h at level points with x∈(b,r) or y∈(c,s) away from wall parents.
  Sign condition per wing branch; pairing at profile folds
  uncontrolled. Independent analysis concurred: no local fold
  obstruction (gate crossings y=s etc. allowed, γ((d,b)) excursion
  near R permitted by injectivity); one fold pairing insufficient,
  E between L and Rr needs at least two independent fold pairings;
  counterexample equivalent to profile design with level component
  wall crossings L,E,Rr,(E2), sign pattern +,-,+,-, α≠h on wing level
  points, simple trace arcs, Jordan extension avoiding rotated wings
  and prediction path, transversality isolating component.

Computational exploration (paper-level, not Lean; scripts in /tmp/fold
during pass, not committed):

- Pass-16 polygonal curve parent locus computed exactly via segment
  triples: maximal component coherent via p≤d half (clean arc
  Rr→L at p<0), p≥d half separates wall parents; collapse arc is a
  separate component. Random perturbations (300 trials planned) timed
  out at 600s with buffered output lost; no incoherent example found
  in completed portion (unknown count).
- Profile search in box model: random piecewise-linear profiles
  (5 breakpoints each) readily give level components containing L,E,Rr
  with wall parents separated in both halves, but all 43 separated
  designs violated exact NoExtra sign condition (α-h zero at wing
  level point; sampled check initially missed crossings, exact
  endpoint-sign check caught them). Second search, more breakpoints,
  80000 trials: 2 separated, 0 admissible. Evidence, not proof, that
  separated sign α(x)-h(y) + NoExtra may force coherent pairing in
  box; or admissible designs are rare/need optimization.

Open: genuine UnitPair + NoExtra sign-incoherent realization vs
exclusion; box pairing theorem from separated sign; coherence from
NoExtra + square exclusion; partner-continuity order; square from
collapse end + package. C4/ROOT open.

## Twentieth pass: box pairing theorem or optimized profile search (2026-12-24)

Verdict: kill. The box pairing theorem from separated
sign α(x)−h(y) plus NoExtra is false as stated
(BoxPairing.lean, `box_counterexample`).

Counterexample profiles on [0,9], marks b=3, r=6, c=4,
t=7, piecewise linear through integer points:
A(x)=(φ,α): (−4,−2),(−3,−1),(−1,−2),(0,0),(1,1),(3,2),
(1/2,3),(−2,5),(−4,5),(−2,4);
B(y)=(ψ,h): (3,−1),(1,−1),(−1,−2),(−2,0),(0,0),(−1,1),
(−3,2),(1/2,3),(−2,2),(0,1).
Wall parents L=(3,4), R=(6,7) with values P=(0,0),
Q=(1/2,3); outer wall point E=(2,2), value (−1,−2).
Lean-verified: NoExtra strong form
(`boxNoExtra_counterexample`, only level α=h points are
L, E, R; unit-cell case analysis), A and B arcs injective
(`boxA_injective`, `boxB_injective`), polygonal Z-path
L→E→R with sign negative then positive
(`boxPath_mem_locus`; vertices (3,4),(2,7/2),(3/2,3),
(2,2),(3,3/2),(4,1),(5,0),(29/5,1),(6,5/4),(33/5,2),
(7,3),(31/5,4),(33/5,5),(7,11/2),(15/2,6),(7,44/7),
(6,7)), L isolated in s≥0 half in (2,4)×(3,5)
(`boxL_isolated_nonneg`: x>3 gives φ>0≥ψ; x≤3 gives
α≤0≤h with equality only at L), R isolated in s≤0 half
in (5,7)×(6,8) (`boxR_isolated_nonpos`: x<6 gives
φ>1/2≥ψ; x≥6 gives α≥3≥h with equality only at R).
Hence neither half joins L to R. Local indices of
F=(φ−ψ,α−h) at L,E,R are 0,−1,0 (paper-level): parents
are fold zeros (ψ local max at c and t), degree cannot
exclude the sign change. Mechanism: branch ordering at
λ<0 is A-left < B-branches < A-right, at λ>0 B-left <
A-wing; rectangularity creates the positive leg by
cross-pairing, access order forces the negative leg
first. Wing-arc Jordan curve separates profile plane,
not configuration space.

Optimized search (paper-level, scripts in /tmp during
pass, not committed): random PL profiles on the pass-19
grid, 2000 trials, 39 separated, 0 admissible, best
violation one wing crossing; annealing on violation
depth from separated seeds (3 seeds × 25000 steps)
reached exactly one shallow violation (depth → 0,
crossing pushed to wing boundary) but never admissible;
annealing on forbidden-region margin plateaued at
margin 0 (no gradient). Admissible separated designs are
rare/structured; hand construction above is the witness.
Negative search is evidence about rarity, not proof.

Conditional salvage: wing-box route (path in locus in
[b,r]×[c,t] avoiding wall parents interiorly) has
constant sign by NoExtra + IVT, cross-corners excluded
by P≠Q (`sign_constant_of_wingBox_path`); λ-monotone
wings suffice. This is the pass-19 clean arc, not
supplied by the package.

Genuine extension checks (paper-level exact rational):
affine change φ,ψ↦(14/25)(φ,ψ), α,h↦1−(α,h)/75 gives
γb=1, γc=i, γr=R=24/25+7i/25, γs=iR; pivot displacement
|s′|≤7/75, parent order after rescaling x-domain to
[0.05,0.5], y-domain to [0.5,0.95]; pivot arc disjoint
from both γ arcs. But γ arcs X=(α,φ) and Y=(−ψ,h)
cross (12 segment intersections, exact check): X-wing
and Y-wing mirror symmetry forces crossings near (1,1).
Cross-arc disjointness fails for this design; sector/
prediction-interior (ρ(pred)>0) bundle not constructed.
Open: genuine UnitPair + NoExtra sign-incoherent
realization with cross-disjointness + sector geometry,
or coherence forced by those extra inputs;
partner-continuity order; square from collapse end +
package. C4/ROOT open.

## Pass 21: square from collapse end plus package

Verdict: conditional, with blow-up and local-corner
routes killed as formalisms.  New module
`CollapseSquare.lean` (387 lines).

Blow-up: rescaling a collapse sequence by `1/leg` gives
the finite configuration `0, u, i u, u + i u`
(`blowup_limit_configuration`), a unit square whose
fourth corner is the limit of interior predictions, not
curve points.  No limit curve exists from the data:
merely continuous `γ` gives no equicontinuity for
rescaled parametrizations, Hausdorff limits can be
2-dimensional (teeth at scale `o(leg)`), and the tangent
cone is uncontrolled beyond the two secant directions.
The package escapes: rescaled wall-parent leg
`1/leg → ∞` (`blowup_package_escapes`), so blow-up
discards exactly the global data.  Local corner: two
quarter-turn rays contain no centered square
(`no_square_quadrant_rays`, formalized); the quadrant
model has perfect collapse triples `(λ,0), (0,λ)`,
prediction `(λ,λ)` interior, and no small square, so
any square must use the far arc.  Literature agrees:
Emch (piecewise analytic) and Stromquist (locally
monotone) are global and allow the collapse corner;
local monotonicity at the pivot does not exclude
collapse, unlike a nonzero derivative.

Height ratio: `ρ` in `Sectors` is an arbitrary
continuous defining function.  Rescaling by distance to
the pivot (`sectorsScaleHeight`) preserves the bundle
and the parent locus (`parentLocus_sectorsScaleHeight`)
but sends height/leg ratio to zero along any collapse
sequence (`height_ratio_not_intrinsic`).  A ratio floor
is an extra normalization hypothesis, not package data.
Even for signed distance the ratio has no positive
lower bound (another strand can pass within `o(leg)` of
the prediction).

Exact conditional: height sign change along an ordered
equation family with leg never vanishing gives a square
(`square_of_height_sign_change`, IVT plus closed-locus
classification).  Collapse supplies the complementary
data: height to zero from above, leg to zero.  Negative
height data (opposite wing signs) lives off the
equation locus, quarantined by `NoExtra`; converting it
requires solving the equation in the wing, which
`NoExtra` forbids.  Complementarity: `Only` family has
leg floor, no forced height infimum zero; maximal
component has height infimum zero only at leg zero.
A square is height zero at positive leg on one connected
family, and nothing in the package puts them together.
Open: sign-crossing bridge in the equation locus at
positive leg from Jordan geometry beyond the package,
cross-arc disjointness plus sector geometry (pass 20),
partner-continuity order.  C4/ROOT open.

## Pass 22: partner-continuity / endpoint-component order (2026-12-24)

Criteria stated in advance. Close: partner map continuous
on the contact set, order forced correct at a minimizer
selectable on an endpoint component, yielding parent
triple/descent under stated conditions. Kill: continuity
holds but the global minimizer can sit on a reversed-order
non-endpoint component with leg `≥ 1` on both endpoint
components. Conditional: exact extra hypothesis named.

Verdict: conditional, with selection killed as a formalism.
New module `PartnerContinuity.lean`.

### Proved in Lean

- Partner map on the closed left contact set, endpoints
  included (`exists_unique_partner_left_closed`,
  `leftPartner`): partner at `b` is `A.c`, at `r` is `s`
  (`leftPartner_b`, `leftPartner_r`); injective
  (`leftPartner_injective`); never fixes a contact
  (`leftPartner_ne`).
- Continuity (`continuous_leftPartner`): graph cut out of
  compact `C × [d, d+1]` by closed condition
  `γ v = i * γ t`; partner cannot escape to `d`/`d+1`
  where `γ = 0` since `γ t ≠ 0` on the wing; projection
  from compact graph to `C` is a continuous bijection to a
  Hausdorff space, hence a homeomorphism. No wrap
  subtlety. An abstract partner map need not be
  continuous; a genuine one always is, using injectivity
  of `γ` on a period.
- Order sign constant on each connected component of `C`
  (`order_sign_constant_on_component`); both endpoint
  components correct order
  (`order_pos_of_mem_endpoint_component_b/r`). Reversed
  component contains neither endpoint, partners in
  `(d, r)` (`partner_lt_of_reversed_component`) --
  pass 13's obstruction localized to non-endpoint
  components.
- Height positive on endpoint components under square
  exclusion (`height_pos_of_mem_endpoint_component`):
  height continuous, nowhere zero on `C` (zero interior is
  a square), positive at endpoints (`ρ P`, `ρ (P*R)`
  interior wall predictions), sign constancy
  (`sign_constant_on_component`).
- Dichotomies: leg `< 1` on an endpoint component gives
  interior correct-order contact with height trichotomy,
  or leg `≥ 1` on both endpoint components
  (`endpoint_component_dichotomy`); under square exclusion
  the negative-height branch is impossible there, so
  parent triple outright or leg `≥ 1` on both endpoint
  components (`endpoint_component_parent_or_leg_ge_one`).

### Selection killed

Abstract model (`abstract_selection_counterexample`):
three-point contact set, marks `d=0,b=1/10,r=2/10,c=3/10,
s=4/10`, partner/leg explicit quadratics, continuous,
endpoint partners `3/10,4/10`, unit endpoint legs,
injective partner, `P t ≠ t`, leg `≥ 1` on both endpoint
components (singletons by IVT), unique global minimizer
interior reversed leg `1/2`. No argument from topology of
`(C, P, ℓ)` alone selects the minimizer onto an endpoint
component.

Paper-level genuine realization (independent analysis):
`R = e^{iπ/3}`, `a = (1/2)e^{iπ/6}`, polygonal Jordan curve
with vertices in parameter order
`0=d, ia (t=0.15), 1=b (0.30), a=t₀ (0.40), R=r (0.50),
i=c (0.60), iR=s (0.70), -3+3i, 3+3i, 3-i/10`, back to `0`.
Jordan by segment range/slope checks. Rotated wing
`iγ([b,r])` is polyline `i-ia-iR` meeting the curve exactly
at `{i, ia, iR}`, so `C = {b, t₀, r}`, `P t₀ = 0.15 < t₀`,
leg `1/2` unique global minimizer, endpoint components
singletons leg `1`, no interior correct-order contact.
Wall predictions `1+i`, `(1+i)R` interior (ray crossing);
height at `t₀` negative (`(1+i)a` exterior). Right wing
has no interior contacts (`-iγ([c,s])` is chord `1-R`
meeting curve only at endpoints): NoExtra fails in the
mildest way, one interior contact on one wing. Wing signs,
label dichotomy, Only in the one-wing/one-contact sense,
and square exclusion as height `≠ 0` at contacts are all
satisfied and do not force selection. Not verified:
preconnected parent family `T` in the technical sense and
chart/sector bundle -- extra data not determined by the
pointwise conditions. The arc `d-b` passes through `ia`,
in the angular sector of arc `c-s` but attained before
`b`; if the sector bundle forbids that, it essentially
assumes away reversed contacts. Any selection proof in
the full package must use `T`/sector data or global
square exclusion essentially, beyond height nonvanishing.

Adversarial note: at a reversed minimizer the partner has
the same leg but need not lie in `[b,r]`, and even then
partner membership in `C` would require `-γ t₀` on the
curve, not given. Minimality yields no smaller contact.

### Remaining obstruction

Order and height are controlled exactly where selection
cannot be forced to land. Open: exclusion of a
reversed-order minimizer component using `T`/sector data
or global square exclusion essentially; construction of
`T` for the polygonal example; sign-crossing bridge at
positive leg (pass 21); cross-arc disjointness + sector
geometry (pass 20). C4/ROOT open.

## Pass 23: genuine realization with cross-arc disjointness

Verdict: realization at the polygon-plus-interiority
level, verified in exact rational arithmetic; rescaling
formalized in Lean; chart bundle paper-level.

Rescaling `α, h ↦ 1 - (α, h)/K`, `φ, ψ ↦ ε (φ, ψ)` with
`K = 591/2`, `ε = 56/197` normalizes marks
(`R = 195/197 + 28i/197`, `‖R‖ = 1`), preserves locus
and strong `NoExtra`, flips sign, and separates the
profile arcs: `Im γ_x ≤ 168/197 < 195/197 ≤ Im γ_y`
(`CrossArcRealization.lean`: `rescaled_marks`,
`rescaled_counterexample`, `rescaled_arcs_disjoint`).
Cross-arc disjointness of the profile arcs does not
force coherence; the pass-20 crossing was a
normalization artifact.

Explicit polygon (30 segments, script
`research/2026-12-24-cross-arc-realization.py`, exact
rational arithmetic): profile arcs truncated at `x = 8`
(A) and `y = 7` (B, at `s`), connectors
`C1: 0 → diag+ → (1/2,-5/4) → (51/100,-1/2) →
(99/100,43/50) → (101/100,41/50) → A0`,
`C2: A8 → (11/5,-13/10) → (11/5,11/5) → (-6/5,11/5) →
B0`, `C3: B7 → (1/2,19/20) → (1/10,1/2) → (-1/2,-1/2)
→ diag- → 0`, parameter order `d=0 < b=0.15 < r=0.25 <
c≈0.683 < s≈0.783 < 1`, pivot diagonal segments
`γ_p = (1-i)δ/2`, `|δ| ≤ 14/591`, at both ends.
Verified: simple polygon; `NoExtra` contacts only at
wing endpoints (`i`, `iR`, `1`, `R`); predictions `P`,
`P*R`, outer prediction winding 1 (interior).  Exact
segment-triple locus enumeration: 2577 pred-interior
pieces, 0 degenerate order-feasible triples, 2219
adjacency pairs (all-pairs bbox audit: 0 missed),
maximal component 57 pieces joining `L` to `R`, pivot
halves from `L`/`R` reaching 30/10 pieces (`p ≥ 0`) and
8/33 pieces (`p ≤ 0`), neither joining; corrected
collinear-overlap half adjacency agrees.  Component
pivot range `[-0.0354, 0.0125]`, shifts only
`(0,0,-1)`, `(0,0,0)`: no period wrapping.

Obstructions found en route: (1) full `B` tail endpoints
`B8, B9` lie inside the loop formed by the `B` wing
`c→s` and rotated `A` wing `iγ[b,r]` (odd winding,
exact), so any connector from the tail crosses the
curve or violates `NoExtra`; truncation at `s` (on the
loop) exits southeast.  (2) A pivot arc lingering near
the origin (first grid route `diag+ → (-0.01, 0.02)`)
creates off-diagonal locus sheets joining the `p ≥ 0`
half (exact enumeration: half joined, 66 pieces); the
southeast pivot exit `diag+ → (1/2,-5/4)` removes them.
(3) Box path uses `x` up to `7.5`, so `A` truncation at
`x = 7` breaks the joining route; `x = 8` works.

Remaining: `Reading`/`Sectors`/`Calibrated` bundle for
the polygon is paper-level (Jordan chart machinery, not
constructed in repo for any polygon); with `ρ` signed
distance, `T` = maximal component union gives
`Parents`/`UnitPair` modulo that bundle.  Square
exclusion is not realized; coherence under `NoExtra`
plus square exclusion remains open, as do sign-crossing
bridge at positive leg and reversed-minimizer exclusion.
C4/ROOT open.

## Pass 24: sign-crossing bridge at positive leg

Verdict: conditional, quarantine proved, bridge
square-strength.  `SignCrossingBridge.lean` (526 lines)
defines `equationLocus` (non-strict order, parent equation,
height unrestricted), `negativeLocus`, `legLength`,
`nondegenerateEquationLocus`.  Parent locus = positive
part of equation locus; nonzero height forces positive leg
and strict order either sign, so negative points are
genuine ordered triples with exterior prediction.
Preconnected both-signs family with leg never vanishing
contains a square (pass 21 generalized from paths); leg
floor version gives square point at leg at least the floor.
Under square exclusion sign is constant on such families
and the nondegenerate equation component at the left wall
parent equals the maximal parent component
(`equationComponent_eq_maximalComponent`): enlarging at
positive leg adds nothing.  Bridge hypothesis packaged as
`square_of_bridge`.  Height infimum zero at positive leg
on the parent locus suffices at varying pivot
(integer-shift normalization into compact box, subsequence
in closed locus): the exact remaining conditional is a
non-collapse end of the maximal component.  Height is
nonnegative on closure of parent locus with no square
hypothesis, so a bridge must cross height zero, not merely
approach the negative region.

Corrections to framing: `NoExtra` is unused in quarantine.
Negative wing sign is sign of `t ↦ ρ (i * γ t)` (zeros are
contacts), not of `height` on the equation locus; wall
triple prediction is `(1+i) γ x`, a different point.  No
negative-height equation point is known from the package;
every known ordered equation point (wall parents, outer
triple) has positive height.  Bridge is strictly stronger
than a square: square need not lie in wall component, need
not be a sign change, negative region may be empty (unit
circle paper-level: every ordered equation triple has
prediction on the circle, by |pred| computation from
`v - 1 = i (u - 1)`, `|u| = |v| = 1` giving `Re u + Im u
= 1` and `|pred| = 1`).  Literature (labelled): known
proofs (Stromquist locally monotone; Greene-Lobb smooth)
supply boundary nondegeneracy / parity on a 2D
configuration space; 1D height IVT along a component is
the shadow, missing input is parity with collapse ends
controlled.

Computation (`research/2026-12-24-sign-crossing-bridge.py`,
exact rational, leg floats): full equation locus of
pass-23 polygon, 5100 pieces (2577 positive = pass-23
parent pieces, 2499 negative, 24 zero), 0 degenerate
triples, adjacency 5384 pairs sweep-audited (bucket method
missed 3, merged; component numbers unchanged).  Equation
component of L: 118 pieces (93 positive, 25 negative),
R reached; positive component 57 pieces as pass 23.
Height-zero adjacency points in component: 24 distinct,
leg 0.581--1.019 float -- explicit squares.  Widest leg
bottleneck L to negative piece 0.867 float; shortest bridge
path 11 pieces, sign sequence + to -, crossing height-zero
point leg 0.871 at triple approx (0.114, 0.856, 0.013).
Leg-floor components at floors 0.5 down to 0.01 all contain
the full 118 pieces.  So bridge is realized in the model
exactly through square points at positive leg; it is not
killed as necessary there, and not evidence for general
curves.  Chart bundle still paper-level; square exclusion
not realized.  C4/ROOT open.

Next attacks: coherence from NoExtra + square exclusion
(manufacturing square from incoherence is whole content),
chart bundle for polygon, reversed-minimizer exclusion via
T/sector data, non-collapse end forcing (height infimum
zero at positive leg) from global topology.

## Pass 25 (December 24, evening): chart bundle for the polygon

Verdict: kill for this polygon, conditional in general.
ChartBundle.lean (758 lines).  Bundle inventory:
Hull.Chart (ext, alpha no continuity, chi lift), Sectors
(rho signed test, psi interior lift, alpha injective,
gap positive, agree), Calibrated (alpha(gamma t) =
exp(2 pi t)), Reading/Traversal (phi lift of cross
P (P*R) (gamma t), phi(r+1)=phi(r), gap phi r != phi c),
UnitPair/Parents/NoExtra.  No cheat ext/rho: psi anchor
fixed so {rho>=0} must be bounded side, chi anchor moves
so alpha winding cancels only on exterior; sign constant
per complementary component; forced ext = closed exterior,
{rho>=0} = closed interior.  Sectors+Calibrated exists
mathematically for CCW simple polygon but Schoenflies/
collar-strength; no Jordan/Schoenflies/winding in Mathlib.

Reduction proved: ChartData (ext, rho, calibrated alpha,
continuous chi/psi lifts, one-point gap/agree
normalizations) => Sectors + Calibrated, deriving
alpha_injOn, gap_eq (exact gap = v-u on strip), positive,
agree by continuous-integer defect on connected strip.
Reading constructed from curve data + winding conditions
(reading_of_data, phase genuine lift via path_family_lift).
polygon_promotion assembles UnitPair + NoExtra + no
half-subfamily + no sign coherence conditional on polygon
data, ChartData, parent-family enumeration.  Non-vacuity
chartData_unitCircle from pass-8 bundle.

Kill: Reading.gap false for pass-23 polygon.  Exact
segmentwise minimization (research/2026-12-24-chart-bundle.py):
min Re cross P (P*R) z = 67/349281 > 0 on curve, attained
vertex B6; cross(R) = cross(i) = (167/197, -26/197).
no_reading_of_re_pos: Re cross > 0 on whole curve =>
phi - arg(cross)/(2pi) continuous integer => constant =>
phi r = phi c, contradicting Reading.gap.  Curve never
crosses segment P--P*R; promotion hgap hypothesis exactly
false one, assembly vacuous for this polygon.  Repaired
design must cross P--P*R on r--c arc (phase change nonzero
integer) preserving NoExtra/interiority/incoherence; add
phi c - phi r to script checks.  Independent read-only
analysis concurred and found the obstruction.

Verification: lake build SquarePeg.ChartBundle success;
joint import 25 modules clean; axiom audit 12 theorems
only propext/Classical.choice/Quot.sound; script rerun
exact.  Full lake build + ReviewChecks not run (CI gap).
Next attacks: repaired polygon separating P from P*R on
r--c arc + re-verify incoherence; coherence from NoExtra
+ square exclusion; reversed-minimizer exclusion via
T/sector data; non-collapse end forcing.

## Pass 26 (December 24, evening): coherence from NoExtra + square exclusion

Criteria in advance: close = incoherent maximal component
+ NoExtra + package produces a square; kill = incoherence
+ NoExtra + square exclusion consistent as far as
realizable, or coherence equivalent to square in
component; conditional = exact extra hypothesis named and
shown sufficient.  Outcome: conditional, formalism route
killed, exact remaining configuration packaged.
Independent read-only analysis concurred and supplied the
HalfSubfamily retargeting and the Reading.gap fork.

Proved (CoherenceExclusion.lean, 294 lines):

- height_floor_on_leg_floor_of_no_square: under square
  exclusion, height has a positive floor on the
  leg-floored part of the whole parent locus, varying
  pivot (pass-15 wall-slice protection promoted via
  pass-24 integer-shift compactness).  Every
  height-to-zero sequence collapses in leg; non-collapse
  end is the only height mechanism available to
  incoherence.
- coherent_or_square_or_protected_incoherent: maximal
  component under NoExtra is sign-coherent, or a square
  exists, or protected incoherent -- outer-fold extra
  wall triple, both pivot signs, height floors on every
  leg-floored part, collapse-only ends.
- not_signCoherent_of_not_halfSubfamily and
  halfSubfamily_or_square_or_protected_incoherent: right
  target is HalfSubfamily (parents separated in both
  halves); dangling branch can disconnect a half while
  parents join in it, so not-SignCoherent is weaker than
  meaningful incoherence.
- square_of_incoherent_of_noncollapse_end: exact
  conditional; hypothesis is negation of protected
  branch at end level, unforced by incoherence data.
- abstract_protected_incoherent: folded arc compact,
  preconnected, ordered, sign-incoherent, extra triple
  (1/4,3/4,0) straddling outer region, continuous
  height/leg functions with floors 1.  T-topology +
  order + region restriction + compactness + floors
  cannot force coherence or height-zero point.  Genuine
  realization with square exclusion would disprove
  Toeplitz; remaining content is gamma-linkage pivot
  excursions to height.

Logical position: incoherent => square implied by
Toeplitz, does not imply it (coherent + squares pass 16;
incoherent + squares pass 23), modulo coherent branch
exactly incoherent subcase of conjecture.  Square does
not imply coherence.  Local version (square in closure of
component) strictly stronger than global; polygon
suggests local, descent would give global.

Fork: Reading.gap is only identified discriminating
input -- pass-23 polygon fails exactly there.  Either
gap + NoExtra forces HalfSubfamily by winding coupling
phase lift to pivot separation (exclusion possibly
unnecessary), or repaired polygon crossing P--P*R on
r--c arc + ChartData gives genuine incoherent package
via polygon_promotion and exclusion must enter
essentially (descent from outer triple needs extremal
choice + protected gap; leg of outer triple
unconstrained).

Verification: lake build SquarePeg.CoherenceExclusion
success, no warnings; joint import 26 modules clean;
axiom audit 6 theorems only
propext/Classical.choice/Quot.sound; comment-stripped
grep clean.  Full lake build + ReviewChecks not run
(CI gap).
Next attacks: gap + NoExtra => HalfSubfamily winding
argument; repaired polygon separating P from P*R;
reversed-minimizer exclusion via T/sector data;
non-collapse end forcing.

## Pass 27 (December 24, evening): gap + NoExtra => HalfSubfamily winding argument

Criteria in advance: close = Reading.gap + NoExtra +
package implies HalfSubfamily by winding coupling phase to
pivot separation (square exclusion possibly unnecessary);
kill = gap + NoExtra compatible with not-HalfSubfamily, by
repaired polygon crossing P--P*R with incoherence preserved
verified exactly, or gap data independent of pivot
separation; conditional = exact extra hypothesis named and
shown sufficient.  Outcome: conditional.  Independent
read-only analysis concurred: proof plausible, local polygon
repair implausible, exact missing coupling is a phase/pivot
bound lemma.

Framing correction: Reading.gap is already part of the
package.  UnitPair A k b s d T takes A : Reading, whose gap
field is phi r != phi c; every UnitPair theorem, including
pass-26 trichotomy, already assumes the gap.  Pass-23
polygon lacks realizability of a Reading at all (pass 25),
not an abstract hypothesis.  Question is whether genuine
gamma-linkage of phi forces coherence.

Proved (GapWinding.lean, 398 lines):

- phi_c_not_half_integer / phi_r_not_half_integer: endpoint
  phases not half-integers.  Half-integer phase at c puts
  i on open segment P--P*R (inside_of_half); imaginary part
  gives R.re + R.im = 1, with ||R|| = 1 forces R = 1 or
  R = i (unit_end), both excluded (A.ne, period injectivity).
- exists_half_level_between: half-integer level strictly
  between endpoint phases (differ by nonzero integer,
  neither half-integer).
- segment_contacts_of_reading: geometric content of gap --
  curve meets open segment P--P*R at parameter in (r,c) and
  in (c,r+1), via strict_hit on both arcs.  Exterior bay
  penetrates between predictions P and PR.
- halfSubfamily_or_square_or_protected_incoherent_with_contacts:
  trichotomy with contacts packaged into protected
  incoherent branch; that branch realizable only by curve
  crossing P--P*R on both arcs, exactly repaired-design
  condition.
- abstract_phi_turn_incoherent: folded arc admits continuous
  phase phi(t) = 1/2 + 1/2 cos(10 pi (t - 9/20)) with
  phi r - phi c = 1 at marks r = 9/20, c = 11/20, periodic
  phi(r+1) = phi(r), while sign-incoherent with floors.
  Phase function alone carries no force; winding proof must
  use phi-gamma linkage through contacts + interiority.
- phi_s_sub_phi_b_int: other endpoint turn m = phi s - phi b
  is integer (cross(iR) = cross(1) by swap symmetry).
- phaseDiff_wall_change: Phi t = phi y - phi x satisfies
  Phi Rr = m - n - Phi L at wall parents, n != 0 gap turn.
  (Note: Phi Rr - Phi L = m - n - 2 Phi L, not m - n.)
- phaseDiff_variation_of_gap: conditional exact form --
  vanishing wing turn m = 0 and |Phi L| <= 1/4 (pass-23
  polygon m = 0, Phi L approx -0.003, phi nearly constant)
  force Phi variation at least 1/2 on maximal component.
  Bound on Phi from NoExtra + prediction interiority, or
  full-turn Phi variation only inside one pivot half, is
  exact missing coupling.  Such bound would contradict
  package outright under those hypotheses rather than prove
  HalfSubfamily directly; wing-turn cancellation of gap
  turn is the other alternative, also unexcluded.

Computational (research/2026-12-24-gap-winding.py, exact
rational cheap checks; phi turn float): original polygon
simple, NoExtra clean, winding 1/1, no segment crossings,
turn 0.  Best repaired design (design11, parallel dent
walls): NoExtra clean, winding P = 1, PR = 3 both interior,
one segment crossing per arc, phi turn -1 -- but not simple:
dent-wall strands cross each other and westbound corridor
strand (3 crossings recorded).  Every design tried failed
simplicity, NoExtra, or prediction interiority.  Independent
analysis table: simple + NoExtra + opposite crossings gives
both predictions exterior; forcing both interior by north
return around PR crosses crossing strand or rotated wing.
Parent enumeration not rerun on candidates failing cheap
checks.  Negative search is evidence, not proof no repaired
design exists; global spiral redesign might realize gap +
both interior abstractly but would move marks/wings relative
to P--PR pocket, likely destroying incoherence/NoExtra.

Verification: lake build SquarePeg.GapWinding success;
joint import, axiom audit, grep, pytest recorded in pass
report.  Full lake build + ReviewChecks not run (CI gap).
Next attacks: phase/pivot bound lemma (bound Phi variation
or wing turn from NoExtra + prediction interiority);
repaired polygon by global spiral redesign; reversed-
minimizer exclusion via T/sector data; non-collapse end
forcing.

## Pass 28 (2026-12-24 evening): force a non-collapse end

Target, stated in advance: maximal component under package
+ NoExtra has height infimum zero at positive leg
(non-collapse end), via degree/parity/phase variation with
collapse ends controlled, hence a square.  Kill:
collapse-only ends / closed component consistent with every
input isolated so far.  Conditional: exact extra hypothesis
named and shown sufficient.

Verdict: conditional, forcing routes killed as formalisms.
Independent read-only analysis concurred and supplied phase
periodicity and the strengthened abstract countermodel.

Proved in NonCollapseEnd.lean (575 lines):
HasNonCollapseEnd named; square_of_noncollapse_end;
not_noncollapse_end_of_no_square (forcing is
square-strength, strictly stronger than a square somewhere:
under exclusion the end cannot exist, by pass-26
protection).  Height trichotomy
height_floor_or_collapse_escape_or_square: floor, or
height-to-zero only with leg-to-zero (protection floor
argument), or square; drift does not evade branch three
(integer-shift normalization in pass-24 theorem).  End
taxonomy noncollapse_end_or_collapse_end_or_closed via
pass-18 classification; square end point has height zero
and positive leg or is collapse by calibration, and is
approached by a non-collapse end sequence
(noncollapse_end_of_closure_height_zero_leg_pos).
pivot_bounded_or_wrapping: drift gives only a wall triple
in a translate, no height control.
phi_periodic_of_calibrated: period difference of phi is a
continuous integer (gamma periodic, cross agrees, spin
unique), zero at r by traversal normalization, hence zero
everywhere by IVT half-integer argument; Reading alone
insufficient, calibration essential.  phaseDiff_shift and
phaseDiff_collapse_eq_zero: Phi descends to quotient and
vanishes at collapse points, so phase variation excursions
and returns; return can be interior at floored height.
abstract_phase_variation_no_ends: folded arc compact, no
ends, preconnected, sign-incoherent, ordered, floors, with
periodic phase phi = F*G/G(9/20),
F = (1+cos(10 pi (t-9/20)))/2,
G = (1-cos(2 pi (t-13/20)))/2, gap turn n = 1, wing turn
m = 0, Phi L = 0, Phi Rr = -1.  This satisfies every
formalism constraint about component plus phase with no
height-to-zero sequence, strengthening pass 27 (m = n = 1
cancellation there).  Degree/parity: no loop (preconnected,
not path-connected, distinct wall parents); level-crossing
parity is pass-27 endpoint algebra.  m = 0 and |Phi L| <=
1/4 are polygon numerics, not package consequences;
cancellation branch not excluded genuinely.

Exact conditional: square_of_not_closed_no_collapse_end --
non-closed plus no collapse end gives square; regularity
excluding collapse in closure supplies second hypothesis
but regularity plus exclusion gives closed component
(pass 18), non-closedness unforced.  Missing: compatibility
lemma between Reading phase chart and Sectors height chart
connecting phase at parent coordinates to height/leg/pivot
sign/NoExtra; segment contacts give parameters on P--P*R
but nothing places them as coordinates of component triples
where NoExtra/interiority bounds height against leg.  Any
quantitative coupling must be scale-invariant in rho
(height-to-zero at leg floor form).

Verification: lake build SquarePeg.NonCollapseEnd success
(2190 jobs, no warnings in final build); joint import of
all twenty-eight pass modules clean; axiom audit on 10 main
theorems only propext, Classical.choice, Quot.sound;
comment-stripped grep no sorry/admit/native_decide/axiom.
Pytest and snapshot recorded in pass report.  Full lake
build + ReviewChecks not run (CI gap).  Next attacks:
phase/height chart-compatibility lemma from segment
contacts + NoExtra + interiority; repaired polygon by
global spiral redesign; reversed-minimizer exclusion via
T/sector data; phase/pivot bound lemma.

## Pass 29: reversed-minimizer exclusion via T/sector data (2026-12-24)

Criteria stated in advance. Close: reversed-order contact
component with leg `< 1` impossible under `UnitPair` `T` plus
`Sectors`/`Calibrated`/`Reading` data. Kill: construct `T`
plus sector data for the pass-22 polygonal example.
Conditional: exact extra hypothesis named and shown
sufficient.

Verdict: conditional, discriminating input identified
exactly. New module `ReversedMinimizer.lean`; exact script
`research/2026-12-24-reversed-minimizer.py` (arithmetic in
`Q(sqrt3)`, phi turn numerical float).

### Proved in Lean

- `NoExtra` exclusion is definitional: under left `Clear`
  the contact set is exactly `{b, r}`, both leg `1`
  (`contactSet_eq_pair_of_clear`,
  `leg_eq_one_of_mem_contactSet_of_clear`); any interior
  contact refutes `NoExtra`
  (`not_noExtra_of_interior_contact`); interior alternative
  is exactly left-`Clear` failure
  (`clear_or_interior_contact`).
- Abstract `T` + phase formalism does not exclude:
  `abstract_T_phase_reversed_minimizer` adjoins to pass-22
  abstract contact data a compact preconnected `T` joining
  wall parents, strict order, floored height/leg, periodic
  phase gap turn `1`, unique minimizer interior reversed
  leg `1/2`.

### Computational, exact in Q(sqrt3)

Three designs, same marks/contacts `C = {b, t0, r}` reversed
minimizer leg `1/2`, right contacts endpoints only, wall
predictions interior:

- Original pass-22 polygon: simple, winding `-1`, no
  segment `P--P*R` contact either arc (no `Reading` by
  `segment_contacts_of_reading`), phi turn `0` numerical.
  Pred-interior locus 37 subpieces; `L` component size 2,
  `Rr` size 11, not joined; closures meet only at
  `(2/5, 7/10 - sqrt3/20, -3/20 + 3sqrt3/20)`, prediction
  `R` on curve, height-zero square triple. Independent
  analysis concurred: bottleneck leg
  `(1/2)sqrt(5-2sqrt3)`.
- Split-lobe redesign: `r--c` arc loops around `P*R` only,
  far arc around `P` only. Simple, winding `+1`, exactly
  one segment crossing per arc, phi turn `-1`/`+1`
  numerical, `(1+i)a` now interior. Locus 420 subpieces;
  `L` size 4, `Rr` size 2, not joined, no shared closure
  endpoint. Gap + interior predictions + reversed
  minimizer compatible at polygon level; `T` joining fails.
  Corridor-parameter tweaks and `c--s` bulge did not join
  (float search, negative evidence only).
- Original + northwest `c--s` bulge
  `M = (-sqrt3/4 - 1/40, 3/4 + sqrt3/40)` at parameter
  `.65`: contacts/interior/no-crossings preserved, locus
  39 subpieces, wall parents in one component size 15:
  `T` joining gained, `Reading` still fails. Mechanism:
  bulge shifts bottleneck prediction northeast of `R`,
  interior side.

Caveats: pivot restricted `[-3/5, 3/5]` in enumeration;
rank-deficient segment triples and collinear prediction
overlaps not enumerated; adjacency only through valid
parent triples; chart bundle (`ChartData`) not constructed
for any design; phi turn numerical.

### Remaining obstruction

`T` alone (bulge) and gap alone (split-lobe) are each
compatible with the reversed minimizer at polygon level;
both together not obtained. Either a design with gap +
interior predictions + reversed minimizer + joining `T`
(killing exclusion without `NoExtra`), or proof that `T`
joining plus Reading/chart bundle derives left `Clear`.
Next attacks: phase/height chart-compatibility lemma;
repaired polygon by global spiral redesign (now: split-lobe
plus `T`-joining modification); phase/pivot bound lemma.
C4/ROOT open.

## Pass 30: phase/height chart-compatibility lemma

Conditional, with the strong forms false or square-strength.
`PhaseHeightChart.lean` (526 lines). Criteria in advance:
close = scale-invariant lemma connecting phase at parent
coordinates to height/leg/pivot sign, strong enough that
forced `Φ` variation yields non-collapse end / half-subfamily
/ square; kill = phase and height independent (`Φ` variation
at floored height in both halves, by model or exact design);
conditional = exact extra hypothesis named, shown sufficient,
strength identified. Outcome: conditional. An independent
read-only analysis concurred and supplied the `ψ` identity,
the wing-increment algebra, and the split-lobe numerics below.

### Proved

- Exact chart identity (`phi_eq_psi_sub_add_int`): both wall
  predictions interior, so sector lift `ψ` applies at `P`,
  `P*R`; chart phase `α (γ t)` cancels in the difference;
  `bearing (P - γ t) / bearing (P*R - γ t)` is the bearing of
  `(γ t - P) / (γ t - P*R)`, whose lift is `φ`. Hence
  `φ t = ψ (γ t) P - ψ (γ t) (P*R) + j`, fixed integer `j`
  (integer constancy of the continuous difference), and
  `Φ` is a difference of `ψ`-differences
  (`phaseDiff_eq_psi`). Height enters only through signs
  `ρ P > 0`, `ρ (P*R) > 0` licensing `ψ`; integer part of the
  lift is winding freedom `Sectors` axioms do not bound
  (`{ρ ≥ 0}` not axiomatized as a disk; spiraling around `P`
  makes `ψ` unbounded even for genuine Jordan interior).
- Level geometry (`half_integer_iff_inside`): half-integer
  phase iff open segment `P--P*R` contact (converse of
  `inside_of_half` new: on segment, `cross` is negative real,
  `τ(τ-1)|P*R-P|²`). Contact never a locus prediction
  (`pred_ne_curve_point_of_mem_parentLocus`): height zero
  there. As `x`/`y` coordinate at pivot `d` a contact would
  need partner `iγu` / `-iγu` and prediction `Pγu` / `(1-i)γu`,
  existence/interiority not supplied; `Φ ∈ 1/2+ℤ` does not
  imply either coordinate half-integer. Contacts are linking
  data, not parent coordinates.
- Wing algebra (`phaseDiff_wall_eq`): `Φ_L = α - n`,
  `Φ_Rr = β - n` with wing increments `α = φ r - φ b`,
  `β = φ s - φ c`, gap turn `n ≠ 0`; forced variation is
  `β - α`. `NoExtra` fixes which complementary component the
  rotated wing arcs lie in (opposite signs), not their winding
  around the predictions. Tentacle mechanism (paper-level,
  design only): spiral tentacle of wing arc around `P` shifts
  `α` by `±k`, preserving leg/height-sign/pivot of `L`,
  `NoExtra`, gap in design; does not preserve `T`-joining or
  square exclusion. Pointwise `Φ` bounds false at design level.
- Quantitative forms false (`sectorsScaleConst`):
  `ρ ↦ cρ`, `c > 0`, same chart/`ψ`, parent locus unchanged
  (`parentLocus_sectorsScaleConst`), `UnitPair` preserved
  (`unitPair_sectorsScaleConst`), height at left wall parent
  (leg 1, fixed `Φ`) below any `ε > 0`
  (`height_sectorsScaleConst_lt`). No bundle-independent
  `height ≥ ε(Φ, leg)`. Only sign / infimum-zero /
  level-crossing-relative-to-`Φ_L` conclusions scale-invariant.
- Crossing exists (`exists_phase_crossing_of_gap`): vanishing
  wing turn `m = 0` + `|Φ_L| ≤ 1/4` give `Φ` attaining
  `|Φ t - Φ_L| = 1/2` on maximal component (IVT, `Φ`
  continuous, variation at right wall parent pass 27).
  Crossing triple has positive height, no leg floor supplied.
  Localization to one pivot half cannot pay: variation attained
  at right wall parent in both halves; level-set localization
  would disconnect, not join; `Φ`-lemma can only pay via square.

### Conditional / sharpness

Named hypothesis `PhaseHeightCompatibility`: half-turn `Φ`
crossing on maximal component implies `HasNonCollapseEnd`.
Then square (`square_of_phaseHeightCompatibility`). Under
square exclusion with same `m = 0`, `|Φ_L| ≤ 1/4`, compatibility
is false (`not_phaseHeightCompatibility_of_no_square`):
crossing exists, non-collapse end cannot (pass 28). So
compatibility is exactly exclusion of protected incoherent
branch -- incoherent subcase of route (2), not elementary
chart lemma. Segment contacts + `NoExtra` + prediction
interiority, as formalized, do not supply it.

Tests: unit circle no `UnitPair`, `Parents` empty, height
identically zero on equation locus, `φ` turn zero -- lemma
must be vacuous/sign-only there. Pass-23 polygon: `T` joined,
incoherent, `Φ_L ≈ -0.003`, `m = n = 0`, no `Reading` --
small `Φ` + floored height + incoherence compatible exactly
when gap fails. Split-lobe (pass 29 script vertices,
numerical): `α = -1/4`, `β = +1/4`, `n = 1`, `m = -1`,
`Φ_L = -5/4`, `Φ_Rr = -3/4`, variation `1/2` realized as jump
between locus components at interior height; normalizations
`m = 0`, `|Φ_L| ≤ 1/4` fail in genuine gap regime.

### Remaining obstruction

Proof of `PhaseHeightCompatibility` from `γ`-linkage, or
repaired design (gap + `T`-joining + `NoExtra` + incoherence,
floored height) killing it. Next attacks: split-lobe plus
`T`-joining modification / repaired polygon global spiral;
phase/pivot bound lemma (bound `β - α` or wing turn from
`NoExtra` + interiority -- now seen to need winding control,
not sign data); linking invariant for prediction path around
segment contacts. C4/ROOT open.

## Pass 31: phase/pivot bound lemma

December 25, Collin's choice. New module
`PhasePivotBound.lean` (421 lines). Criteria in advance:
close = bound on `β - α` / wing turn / `Φ` variation from
`NoExtra` + prediction interiority + `T`-joining, or
`Φ` variation localized to one pivot half in a paying form,
or normalizations `m = 0`, `|Φ_L| ≤ 1/4` derived; kill =
tentacle/spiral design realized with `T`-joining + `NoExtra`
+ gap + unbounded `β - α` at floored height, exact
verification, or bound shown independent/false; conditional
= exact extra hypothesis named/shown sufficient with
strength identified. Outcome: conditional, bound killed as
a formalism and incompatible with the normalizations.

Proved. Wing algebra completed (`wing_turn_eq`):
`m = α + β - n`, wall variation exactly `β - α`; bounding
variation, `β - α`, or `m - n - 2Φ_L` are the same
statement. Named bound `PhaseVariationBound`
(`|Φ t - Φ_L| < 1/2` on maximal component) is false under
normalizations (`not_phasePivotBound_of_normalizations`,
pass-30 crossing attains `1/2`); bound + normalizations
give square only by contradiction
(`square_of_bound_of_normalizations`). Right wall parent in
both pivot halves (`right_mem_both_halves`), so localization
cannot separate wall parents or pay toward `HalfSubfamily`.

Abstract unboundedness (`abstract_unbounded_wing_variation`):
for every `C`, folded arc (compact, preconnected,
sign-incoherent, ordered, height/leg floors) with continuous
periodic phase, gap turn `1`, wing turn `0`, marks
`b=7/20, r=9/20, c=11/20, s=13/20`, yet `β - α < C` and
`Φ_L > C`. Phase = bump at `r` (values `0,1,0,0` at marks,
quadratic in `cos (2π (t - 9/20))`) plus
`a cos (2π (t - 1/2))`, `a = (|C|+1)/δ`,
`δ = cos (π/10) - cos (3π/10) > 0`; tentacle direction mark
values `cos (3π/10), cos (π/10), cos (π/10), cos (3π/10)`
move wing increments oppositely, preserving gap and wing
turns, shifting `Φ_L` by `aδ`. Hence neither bound nor
`|Φ_L| ≤ 1/4` follows from T-topology, order, floors,
periodicity, gap turn, wing turn.

Computational (numerical, bounded):
`research/2026-12-25-phase-pivot-bound.py` -- naive spiral
wing arc `1 -> R` with `k` extra turns around `P`, outer-arc
completion. Every `k=0..3`: self-crossings `3,4,7,10`,
winding around `P` `2,3,4,5` (not Jordan interior `1`),
left `NoExtra` rotated-arc crossings `1,3,5,7`, `α`
`0.944, 0.944, 1.944, 1.944` (spiral also winds `P*R`, so
`α` grows every other turn), `β = 0.056`, gap arc increment
`1.000`. Search evidence about the naive design only; no
tentacle realization, no exclusion.

Open: genuine bound from `φ`-`γ` linkage (wing-arc winding
around predictions constrained by Jordan separation,
`NoExtra`, `T`-joining); tentacle design preserving
simplicity/`NoExtra`/joining; split-lobe plus `T`-joining;
linking invariant for prediction path. C4/ROOT open.

Independent analysis addendum (paper-level): Jordan-loop
coupling -- `NoExtra` makes `γ[b,r] ∪ (-i γ[c,s])` an
embedded Jordan loop, so `α` minus the opposite wing's
rotated-prediction increment `Δ_B arg((γ-iP)/(γ-iPR))/2π`
is `wind_J(P) - wind_J(PR) ∈ {-1,0,1}`; tentacle in one
wing forces matching tentacle in the other (double spiral),
locus sheets indexed by turn are where `T`-joining breaks
(height-zero square, leg collapse, or pivot wrapping).
Winding sectors `α = -δ+u`, `β = δ+v`: normalizations with
`n=1` force `(u,v)=(1,0)`, `δ≤1/4`
(`normalizations_asymmetric_sector` formalizes the
increment form); split-lobe `u=v=0` violates both; unit
circle values are exterior/gap-free regime.  Full variation
attained in each half (`variation_mem_both_halves`).
Decisive experiment proposed: split-lobe plus one spiral
turn in each wing (`u=1` sector, realizing normalizations),
exact locus enumeration, then bulge for `T`-joining.

Pass 32 (December 25, Collin's choice) ran wing-arc
winding bound from Jordan separation: conditional, sector
bound killed even granting coupling.  WingWinding.lean
(559 lines): wing loop embedded (wing_loop_meet,
wing_loop_meet', injOn_left_wing, injOn_right_wing),
either Clear half of NoExtra alone suffices, each rotated
wing arc meets whole curve only at endpoints
(wing_rotated_mem_range).  Cross-rotation identities
cross_neg_I_mul / cross_I_mul exact.  Rotated increments
rotIncRight = beta^(i), rotIncLeft = alpha^(+i) defined
via Mirror.change/(2pi).  Integer coupling proved
(alpha_sub_rotIncRight_int, beta_sub_rotIncLeft_int) by
endpoint bearing comparison, conditional on avoidance of
rotated predictions iP, i(P*R) on right wing and -iP,
-i(P*R) on left wing; avoidance not supplied by package,
exactly missing sector signs rho(iP) != 0 etc.
(avoid_iff_rho_ne_zero); rotated arc can a priori pass
through P, winding undefined; psi chart cannot state
coupling when iP exterior (split-lobe: iP exterior,
iPR interior).  {-1,0,1} bound = Jordan winding for
embedded loop, named hypothesis JordanLoopBound, no
Jordan/winding API in Mathlib/repo; consequence tentacle
matching |alpha - beta^(i)| <= 1
(abs_alpha_sub_rotIncRight_le_one), tracks alpha not
beta.  Exact coupling does not bound sector
(abstract_coupling_no_bound): folded arc gap turn 1, wing
turn 0, exact coupling alpha-beta^(i)=0,
beta-alpha^(+i)=0, floors, beta-alpha below any bound,
Phi_L above any bound; tentacle sector (k,0) consistent,
algebraically u=v=k also consistent (double spiral,
variation 2delta).  Independent analysis: split-lobe
beta^(i) = alpha = -1/4, alpha^(-i) = beta = 1/4,
coupling difference 0, wind_J(P)=wind_J(PR)=0 numerical;
alpha-beta=-1/2 refutes alpha-beta reading; pass-23
polygon coupling predicts beta^(i) approx alpha approx
-0.003 principally, no Reading distinction.  Falsification
tests: NoExtra polygon with gamma[c,s] through iP
(avoidance independence); double-spiral u=v=k with
T-joining at floored height/leg.  Thirty-two modules,
snapshot pass32 verified restore.  Next attacks:
split-lobe plus one spiral turn in each wing (u=1 sector)
with T-joining bulge; linking invariant for prediction
path around segment contacts; double-spiral design /
T-joining sheet separation.

Pass 33 (December 25, Collin's choice) ran double-spiral
design / T-joining sheet separation: conditional, mechanism
formalized.  SheetSeparation.lean (357 lines): prediction
map q(t) = gamma x + gamma y - gamma p, q(L) = P,
q(Rr) = P*R (predPoint_left/right).  SeparatesPredictions:
every preconnected set containing P, P*R meets J.
Right loop J_R = gamma[b,r] union (-i gamma[c,s])
separating + exterior right sign => every preconnected
joining family contains height <= 0
(exists_height_nonpos_of_separates_right; meeting gamma[b,r]
height 0, meeting -i gamma[c,s] exterior sign or endpoint
1, R); mirror J_L.  No joining family in parent locus
(not_joining_parent_of_separates_right/left).
WingLoopWinding named hypothesis: coupling != 0 =>
separates (winding difference, no API in Mathlib/repo).
Conditional on it, T-joining forces exterior coupling
exactly 0 (exterior_coupling_eq_zero; sign case
UnitPair.opposite): tentacle matching on exterior side is
consequence of joining.  Tight double spiral both couplings
nonzero impossible with package
(not_unitPair_of_couplings_ne_zero); fat evasion
beta^(i) = alpha resp. alpha^(+i) = beta necessary.
Avoidance automatic on exterior wing
(avoid_right/left_of_exterior: gamma z = iP would give
rho P = rho(-i gamma z) < 0), supplying pass-32 caveat
where separation applies.  Independent analysis concurred,
supplied mechanism and fat-design trajectory.  Computation
(research/2026-12-25-double-spiral.py, float, validated vs
exact pass-29: original 37 pieces L2/Rr11, split 418/420
L4/Rr2, bulge 39 joined 15): split-lobe wing vertex moved
(0.45,0.35) removes reversed contact (contacts endpoints
only, gap crossings 1/1, predictions interior, T not
joined, components 4/3); 72-point c--s bulge grid, 15
admissible analyzed, 0 joined.  Search evidence only; no
realization.  Thirty-three modules, snapshot pass33
verified restore.  Next attacks: fat right-wing polygon
(beta^(i) = alpha) exact enumeration; linking invariant
for prediction path; prove fat impossible via
rotated-prediction signs + nesting.

Pass 34 (December 25, Collin's choice) ran fat right-wing
polygon: conditional, interior connectedness isolated.
FatRightWing.lean (220 lines): interiorSet {z | 0 < rho z}
preconnected => exterior wing loop does not separate
predictions (not_separates_right_of_interior_preconnected,
mirror left), no joining family used; conditional on
WingLoopWinding exterior coupling vanishes
(exterior_coupling_eq_zero_of_interior_preconnected) --
fat equality beta^(i)=alpha is Jordan-connectedness
consequence, not joining consequence; Sectors axioms do
not state interior preconnectedness.  Contrapositive:
separating exterior loop forces interior disconnected
(not_interior_preconnected_of_separates_right/left).
Computation float (research/2026-12-25-fat-right-wing.py):
split-lobe already alpha=beta^(i)=-1/4, beta=alpha^(+i)=1/4,
gap/interior/endpoint contacts, T not joined, bottleneck
0.0693; dumbbell double-fat alpha=beta^(i)=3/4, beta=5/4
arc assembly fails nesting (4 simplicity crossings, wind
P=2, interior rotated contacts); bottleneck hill-climbing
800 random perturbations 129 admissible best 0.0107, rounds
167/161/229/173 admissible best 0.0005 then 0.00013, no
joining candidate, halves unjoined throughout.  Independent
analysis concurred: fat equality not hard part, sector gain
nesting obstruction, spiral corridor possible escape,
nesting lemma missing.  Thirty-four modules, snapshot
pass34 verified restore.  Next attacks: linking invariant
for prediction path; fat impossible via rotated-prediction
signs + nesting (gap-arc crossing lemma); threaded spiral
corridor design with exact enumeration.

Pass 35 (December 25, Collin's choice) ran fat
impossible via nesting / gap-arc crossing lemma:
conditional, crossing lemma killed as stated in the
package.  NestingCrossing.lean (430 lines): gap arc
meets right wing only at shared endpoint gamma c
(gap_arc_meet_right_wing, injectivity), neither rotated
wing interior (gap_arc_avoid_rotated_left/right, Clear
halves), each wing loop only at one endpoint
(gap_arc_meet_wingLoopRight/Left, G cap J_R = {R},
G cap J_L = {i}), gap contact on neither loop
(gap_contact_not_mem_wingLoopRight/Left).  Forced
crossing equivalent to impossibility of configuration,
no intermediate conclusion; fat equality alone does
not force it (split-lobe), double gain m=+1 + joining
+ incoherence open, square-strength in that sector.
Segment form proved: separating loop meets prediction
segment (segment_meets_wingLoopRight/Left), never at
gap contact, exterior side rho<=0
(exists_segment_nonpos_of_separates_right/left), two
distinct segment exits under separation
(exists_two_segment_nonpos_of_separates_exterior).
SegmentInterior vacuous (not_segmentInterior_of_gap_contact:
gap contact curve point on open segment).  Computation
float (research/2026-12-25-nesting-crossing.py):
dumbbell crossings classified two gap/right-wing
(0.377,1.289), (-0.491,1.164), one left/right-wing
(1.171,0.2), one right/far (-1.6,0.5), gap vs
i*left-wing (-0.75,1.6), gap vs -i*right-wing
(0.287,1.6); split-lobe none, cheap_ok.  Independent
analysis concurred: common winding w!=0 conditional
segment lemma is ceiling, exterior w=0 forced by
Jordan geometry, threaded corridor sketches evade
local nesting, obstruction is locus topology.
Sector summary m=-1 fat realized except joining,
m=0 tight killed conditional winding, m=+1 open.
Thirty-five modules.  Next attacks: linking invariant
for prediction path; threaded spiral-corridor design
exact enumeration; common-winding pocket position /
contact-order lemma.

## Pass 36 (December 25): common-winding pocket / contact-order lemma

Conditional, with pocket and contact order killed as
closers.  `PocketContactOrder.lean` (488 lines).
Common winding is not separation: separation is the
winding difference (coupling); a sphere surrounding
both predictions does not separate them
(`not_separates_sphere`); joining already excludes
separation of the exterior loop unconditionally
(prediction image in interior, avoiding loop:
`predImage_avoid_wingLoopRight/Left`,
`not_separates_right/left_of_joining`).  Both
predictions in pocket w != 0 compatible with joining
path inside pocket; excluding pocket needs Jordan
bounded-face-misses-interior, unstated in Sectors;
common winding value unstatable without winding API.
Contact order strict (contact_params_ne,
contact_order_dichotomy) but unforced; segment sign
dichotomy nonnegative or two zeros bracketing negative
(segment_rho_dichotomy); either order + interior/
exterior/interior pattern compatible with incoherence
(abstract_contact_order_incoherent).  Rotation
exchanges loops (rotate_wingLoopRight); separation
forces third segment exit distinct from both contacts
when far contact off loop
(exists_three_segment_nonpos_of_separates_right).
Float (research/2026-12-25-pocket-contact-order.py):
split-lobe moved contacts tau far 0.2914 (t .9397)
before gap 0.333 (t .527), signs [1,0,1], J_R/J_L
common winding 0/0; best candidate far 0.2876 before
gap 0.3157, signs [1,0,1], winding 0/0, admissible,
unjoined; dumbbell contacts tau .0403/.4277/.652,
signs [2,1,2,1], J_L winding P=1 PR=0 (nonzero
coupling), nesting fails.  Independent analysis
concurred: pocket/order independent of interior
preconnectedness and separation exclusion; no
plane-topology hypothesis sees liftability of
prediction path to parent triples with pivot control,
which is square-strength under exclusion (pass 30).
Thirty-six modules.  Next attacks: linking invariant
for prediction path; threaded spiral-corridor design
exact enumeration; lift/pivot coupling for prediction
path (PhaseHeightCompatibility mechanism).

## Pass 37 (December 25): threaded spiral-corridor design

Conditional; no realization obtained, bay/pinch
mechanism formalized.  `SpiralCorridor.lean`: bay
`IsBay` (rho <= 0), pinch strands a bay
(isBay_pinchBay); separating bay forces height <= 0
in every joining family
(exists_height_nonpos_of_bay_separates), no joining
parent family (not_joining_parent_of_bay_separates,
not_joining_parent_of_pinch_separates), generalizing
sheet separation to arbitrary bays.  Sharpness: {P}
separates not bay, empty bay not separates.
Joining threads plane corridor free
(predImage_corridor); compact joining family positive
height clearance (exists_height_clearance); disjoint
compact strands positive separation
(exists_strand_separation).  Float
(research/2026-12-25-spiral-corridor.py): best
candidate optimal route direct two pieces, prediction
segment through exterior slit between gap initial
strand t [.50,.53] and far return strand t [.92,.94],
worst q (.589,1.187) depth 0.00013 -- bay closing,
limit strands touching height-zero at positive leg
(square completion), not corridor opening.  Threaded
contact-order-reversed design: crossings 1/1, left
contacts endpoint-only, but simplicity crossing
left-wing/far-return, interior right contact .6885,
winding P/PR 0/0; 108-variant grid 0 admissible.
Far-arc insertions bottleneck unchanged 0.000133;
gap insertions worse; east/north far replacements
winding -1/0 or simplicity fail.  Recorded: 600
threaded perturbations 0 admissible; 600 best
perturbations 86 admissible 0 joined best bottleneck
0.00764; single-vertex scan 128 moves 112 admissible
none joined best 0.000122.  Independent analysis
concurred: bottleneck is bay width, threading forces
halves join / NoExtra contact / simplicity clip /
predictions exterior.  Thirty-seven modules.  Next
attacks: linking invariant for prediction path;
lift/pivot coupling; pinch-bay separation from
contact order + NoExtra barriers (barrier-clip lemma).

Pass 38 (December 25, Collin's choice) ran pinch-bay
separation / barrier-clip lemma: conditional, pinch
separation killed as package statement.  PinchBay.lean
(427 lines): joining is a UnitPair hypothesis, prediction
image interior corridor avoiding every bay, so no bay
separates predictions in package
(not_separates_bay_of_joining,
not_separates_pinchBay_of_joining) whatever contact order
or NoExtra barriers; design pinch separation is joining
failure restated.  Maximal bay {rho<=0} separation iff
no interior corridor (separates_maximalBay_iff_not_corridor,
InteriorCorridor, corridor_of_joining,
corridor_of_interior_preconnected); sub-bay separation
strictly stronger (separates_mono,
separates_maximalBay_not_empty_of_not_corridor).
Exterior rotated wings are bays
(isBay_rotatedWingRight/Left_of_exterior).  Route
trichotomy clip pinch / clip maximal elsewhere / corridor
(route_clip_trichotomy); segment route always clips at
contacts (segment_route_meets_maximalBay,
segment_between_contacts_dichotomy,
segment_clip_dichotomy).  Pinch strands design range
disjoint arcs (pinch_strands_disjoint); two disjoint arcs
do not separate plane (Alexander, paper-level); interior
preconnectedness refutes every bay separation
(not_separates_bay_of_interior_preconnected) -- Jordan
input wrong way.  Pinch loop closing strands with
between-segment: bay under segment-nonpos, separation is
linking content (pinchLoop,
isBay_pinchLoop_of_segment_nonpos,
not_separates_pinchLoop_of_joining); winding difference
would supply, no winding API Mathlib/repo, simple arc
difference zero.  Float (research/2026-12-25-pinch-bay.py):
best/split-lobe far tau .2876/.2914 before gap
.3157/.3330, signs [1,0,1], strand distance 0.0002,
bottleneck 0.000133 unjoined halves (False,False);
threaded winding P/PR 0/0 clip.  Independent analysis
concurred: separation false/circular, barrier-clip
excluding joining is protected-exclusion strength,
reversed-order clip at most forces order.  Thirty-eight
modules.  Next attacks: linking invariant for prediction
path; lift/pivot coupling; pinch-loop linking from
phase/pivot data.

Pass 39 (December 25, Collin's choice) ran linking
invariant for the prediction path: conditional, plane-
linking candidates killed as package invariants.
LinkingInvariant.lean (456 lines): closing segment
P--P*R passes through contacts it would link
(closing_loop_meets_contact), winding undefined,
push-offs differ by contact contribution.  Sector lift
psi unconstrained off curve: modifying psi off range
gamma by arbitrary constant preserves Sectors/
calibration/UnitPair/parent locus/maximal component,
shifts psi (q t) Z by constant (sectorsPsiOffCurve,
unitPair_sectorsPsiOffCurve,
maximalComponent_sectorsPsiOffCurve,
psi_predPoint_sectorsPsiOffCurve) -- no argument lift
along q in package data.  Corridor data does not
determine linking: upper/lower semicircle corridors same
endpoints avoid contact bay {0}, link opposite sides
(abstract_corridor_linking_independent); component
invariant both predictions one interior component
supplied by joining (same_interior_component_of_joining),
no pivot/height content.  Blindness package
predImage_maximalComponent_blindness: maximal prediction
image interior corridor disjoint every bay incl exterior
segment piece; intersection parity bay identically zero
(predImage_disjoint_bay); Phi pivot-blind
(phaseDiff_eq_of_fst_snd_eq).  Surviving invariant Phi:
canonical maximal component, preconnected image both wall
values, subfamily image contained, wall variation beta-alpha
(phaseDiff_image_maximalComponent,
phaseDiff_image_subset_maximalComponent).  Coupling =
PhaseHeightCompatibility exactly
(linkingCoupling_iff_phaseHeightCompatibility,
square_of_linkingCoupling,
not_linkingCoupling_of_no_square), square-strength
incoherent subcase.  Labelled PinchLoopWinding only
forces winding difference zero under joining
(pinchLoop_winding_eq_zero_of_joining).  Exact symbolic
script research/2026-12-25-linking-invariant.py: lifts
differ one turn, segment through contact tau=1/2.
Independent analysis concurred: q-image invariants
undefined-or-trivial, next attack triple space lift/pivot.
Thirty-nine modules.  Next attacks: lift/pivot coupling
for prediction path; pinch-loop linking from phase/pivot
data; triple-space separation of halves.

Pass 40 (December 25, Collin's choice) ran triple-space
separation of halves: conditional, separation killed as
a closer.  TripleSeparation.lean (489 lines): halves
relatively closed, closures meet inside T exactly in wall
slice (closure_halves_inter_inter, half_inter_half,
closure_half_subset_half); off-wall = two open halves
(offWall_eq_union), pivot sign constant on preconnected
off-wall subsets (sign_constant_offWall).
HalfSubfamily iff wall parents in one connected component
of one closed half (halfSubfamily_iff_connectedComponent);
separation in both halves = failure restated
(not_halfSubfamily_separates).  Failure forces extra wall
triple + both pivot signs
(exists_extra_wall_of_not_halfSubfamily,
exists_pivot_signs_of_not_halfSubfamily); every joining
family meets both open halves and contains extra wall
triple (joining_meets_both_open_halves).  Maximal
component halves' closures meet only wall slice /
collapse / square (closure_halves_inter_maximalComponent,
closure_halves_inter_maximalComponent_of_no_square) --
separated modulo collapse ends under exclusion, still no
joining.  Paying conditionals already isolated: Only
(halfSubfamily_of_only), off-wall component closure meets
both parents (halfSubfamily_of_offWall_component_closure,
Only-strength, sin^2 arc joins through extra wall point
without it).  Sharpness: sine arc compact, halves closed,
closures meet exactly three-point wall slice
(wallSlice_signFamily), no half-subfamily
(signFamily_no_half_subfamily,
signFamily_separation_no_halfSubfamily) -- separation
compatible with protected incoherence as formalism over
T; genuine realization violates NoExtra, gamma-linkage
remains open core.  Independent analysis concurred:
separation tautological / equivalent / Only-strength.
Forty modules.  Next attacks: lift/pivot coupling for
prediction path in triple space; pinch-loop linking from
phase/pivot data; chart bundle for a polygon.

Pass 41 (December 25, Collin's choice "Chart bundle for a
polygon"): conditional.  PolygonChart.lean (837 lines).
ChartData not constructed for explicit polygon -- Jordan
plus covering-lift formalization, Mathlib/repo lack input.
Proved necessity: winding dichotomy
(chartData_winding_interior/ext), ext forced
(chartData_ext_eq), rho>0 nonempty
(chartData_exists_rho_pos), alpha continuous on ext
(chartData_alpha_continuousOn_ext).  Equivalence
chartData_iff_jordanLiftData: signed test + winding signs
+ calibrated phase continuous on {rho<=0} + chi/psi lifts
with normalizations = irreducible remainder.  Reading
algebra: change_mul, change_cross, reading_of_windings,
gap_change_int, change_eq_neg_two_pi_of_crossing
(single-crossing criterion, exit condition necessary).
Split-lobe script research/2026-12-25-polygon-chart.py:
exact Q(sqrt3) marks/avoidance/winding +1/+1/one crossing
per arc/cross third quadrant/criterion signs (contact
param approx 0.527032, exit vertex 53/100); numerical
change -2pi/+2pi/0.  Reading modulo polygon curve data
not formalized in Lean; NoExtra/T-joining fail regardless.
Independent analysis concurred: coupling is Jordan
strength; rho/alpha constructible given gamma + one
winding-1 point, lifts + gap_norm named remainder.
Forty-one modules.  Next attacks: lift/pivot coupling for
prediction path in triple space; pinch-loop linking from
phase/pivot data; rho/alpha construction from gamma +
winding-1 point (sign-by-winding distance + Tietze);
PL polygon curve data for split-lobe (Reading in Lean).

Pass 42 (December 25, Collin's choice) ran lift/pivot
coupling for the prediction path: conditional, pivot-sign
/ height-floor / leg-floor coupling killed as formalisms.
LiftPivotCoupling.lean (413 lines).  Phi pivot-blind
(phaseDiff_eq_of_pivot_eq); crossing triple height > 0
(phase_crossing_height_pos), pivot trichotomy exact
(phase_crossing_pivot_trichotomy), and under
normalizations |Phi| >= 1/4 at crossing vs Phi = 0 at
collapse, so never collapse point, leg > 0
(phase_crossing_not_collapse) -- protection direction,
crossing stays away from ends, does not produce one.
Abstract kill abstract_crossing_both_pivot_signs: folded
arc + bumpPhase (values 0,1,0,0 at b,r,c,s, periodic,
gap turn 1, wing turn 0, Phi_L = 0;
bumpPhase_foldArc_values Phi = 0 / >1/2 / -1 at wall
triples), compact/preconnected/sign-incoherent/ordered,
height/leg floors 1, half-turn crossing attained in both
open pivot halves.  Crossing location = where phi
accumulates along arcs; pivot sign = branch pairing;
alpha,beta net increments only.  Paying coupling =
PhaseHeightCompatibility, square-strength incoherent
subcase.  Independent analysis concurred (profile-shape
models crossing only in one half; genuine designs
complementary: split-lobe gap without joining, pass-23
joining without gap).  Forty-two modules.  Next attacks:
pinch-loop linking from phase/pivot data; rho/alpha
construction from gamma + winding-1 point; PL polygon
curve data for split-lobe (Reading in Lean).

Pass 43 (December 25, Collin's choice) ran rho/alpha
construction from gamma + winding-1 point: conditional,
pass-41 suggestion corrected in both directions.
RhoAlphaConstruction.lean (920 lines).  windingRho
(sign-by-winding infDist) continuous, zero exactly on
curve, rho>0 => winding 1 definitional, for any
continuous periodic gamma; wind_neg equivalent to
WindingDichotomy (winding 0/1 off curve), exactly
necessary for ChartData (windingDichotomy_of_chartData),
Jordan content: double cover winding 2
(winding_doubleCover), reversed circle strip-injective
winding -1 (winding_reversedCircle).  Given dichotomy,
exact signed test (continuous_windingRho,
windingRho_eq_zero_iff, winding_eq_zero_of_windingRho_neg,
exists_windingRho_pos_iff).  Alpha: paramPhase continuous
on curve (quotient from I); Tietze extends C-valued phase,
nonvanishing on {rho<=0} exact obstruction for that route
(alphaExtension_iff_exists_nonvanishing_extension,
exists_complex_extension_paramPhase); bearing correction
around winding-1 point Z0 constructs alpha exactly
(alphaExtension_of_winding_one: ratio lifts to real phase
on curve, Tietze extends, calibration pointwise);
converse not_exists_alpha_univ degree vs contraction, no
winding-1 => {rho<=0}=univ, so
alphaExtension_iff_exists_winding_one, no dichotomy
needed, alpha not Schoenflies-strength.  Narrowed exact:
curve hyps + dichotomy => ChartData iff RemainingLiftData
(alpha paired with chi/psi + gap_norm/agree_norm, rho
constructed; chartData_iff_remainingLiftData).  Alpha
alone does not give chi for fixed alpha; chi carries
dichotomy.  Independent analysis concurred, supplied
bearing correction; also noted gap_norm/agree_norm
derivable from lifts (paper-level, not formalized) and
chi-pair implies dichotomy.  Forty-three modules.  Next
attacks: pinch-loop linking from phase/pivot data; PL
polygon curve data for split-lobe; chi/psi lift existence
/ gap-agree redundancy formalization.

Pass 44 (December 25, Collin's choice) ran chi/psi lift
existence / gap-agree redundancy: redundancy closes with a
correction in each direction, lift existence isolated as
monodromy.  LiftRedundancy.lean (662 lines).  gap_norm
derivable for a given chi, no normalization: gap defect
constant integer n on strip (gap_defect_int), swapped pair
(1/2,1) vs (0,1/2) gives -n by periodicity, n=0, exact gap
formula every exterior lift (gap_eq, gapNorm_of_twoLifts);
chi self-normalizing, constant shift cancels antisymmetric
difference.  agree_norm NOT derivable given psi: psi+1
unit-circle bundle same cont/lift fields, agreement fails
everywhere (agreeNorm_not_of_psi_add_one); agree defect
constant integer strip (agree_defect_const), shift psi by
it, RemainingLiftData exactly TwoLifts alpha paired lifts
no normalizations (nonempty_remainingLiftData_iff_twoLifts,
toRemainingLiftData).  windingRho continuous / zero exactly
curve under curve hyps alone, no dichotomy
(continuous_windingRho, windingRho_eq_zero_iff; winding
locally constant integer off curve).  Dichotomy consequence
of lifts: chi at X off curve forces winding 0 s-loop
(winding_eq_zero_of_chi_at), winding !=1 => rho<=0 =>
winding 0 (windingDichotomy_of_twoLifts); psi at Z forces
winding 1 (winding_eq_one_of_psi_at), sign domains maximal.
Curve hyps alone: ChartData iff TwoLifts
(chartData_iff_twoLifts, chartData_of_twoLifts).  Lift
existence open exact monodromy: degree zero every loop in
lift domains; dichotomy settles fixed-point loops, not
chord-loop deg bearing(gamma(u+delta)-gamma u)=1 (odd +
constant in delta only), exterior X-loop boundary vs
interior winding equality, interior Z-loop boundary winding
vanishing -- filling Jordan/Schoenflies statements;
sufficiency needs covering-lift + local path-connectedness
dichotomy does not supply; alpha pairing matters (transfer
needs ratio lift on exterior).  Independent analysis
concurred, supplied degree decomposition.  Forty-four
modules.  Next attacks: pinch-loop linking from phase/pivot
data; PL polygon curve data for split-lobe; chord-loop
degree / filling degree identities for lift domains.

Pass 45 (December 25, Collin's choice) ran pinch-loop
linking from phase/pivot data: conditional, winding
difference defined exactly and forced zero for canonical
contacts.  PinchLoopLinking.lean (475 lines).  pinchWind /
pinchWindDiff defined (arc change + segment return change,
turns); exact formula pinchWindDiff_eq: difference =
phi v - phi u.  Segment return zero around both predictions
(segReturn_change_P/PR, positive real multiple of fixed
vector); arc contribution phase excursion (arc_change_diff,
phi lift of Mobius ratio, change_div).  Contact order
absent from formula.  Contacts: difference = level
difference (pinchWindDiff_contacts); same-level gap/far
pair always exists (exists_same_level_contacts, pass-27
proof pair), hence exists_pinchWindDiff_eq_zero.  Nonzero
needs different-level contacts = phi overshoot, not forced
by beta-alpha (wing arcs disjoint from contact arcs),
order, or pivot.  pinchWind_int at genuine contacts;
complementary loop negates under calibration
(pinchWindDiff_complementary, phi_periodic_of_calibrated).
Granting named PinchLoopWinding, joining + bay segment =>
levels agree (phi_eq_of_joining_of_bay_segment);
different-level contacts require between-segment interior
re-entry.  Pass-39 hypothesis vacuous as stated: quantifies
over empty loop pinchLoop A 1 0 1 0, forces w=0 alone
(pinchLoopWinding_eq_zero).  Float script
research/2026-12-25-pinch-loop-linking.py: best/split-lobe
unique same-level contacts tau far<gap, pinch winding
1/1 around P/PR, 0 slit midpoint, phi excursion 0,
complementary 0/0.  Loop separates slit from predictions,
not predictions from each other; surviving common winding
coupling square-strength.  Independent analysis concurred,
supplied vacuity.  Forty-five modules.  Next attacks:
PL polygon curve data for split-lobe; chord-loop degree /
filling degree identities; common-winding pocket coupling
to pivot/height.

Pass 46 (December 25, Collin's choice) ran chord-loop
degree / filling degree identities: conditional,
identities formalized and proved necessary, chord degree
a sign, sign not forced by curve hypotheses.
ChordDegree.lean (836 lines): chordDeg integer on (0,1)
(chordDeg_int), continuous in delta
(continuousOn_chordDeg via change_cont), constant
(chordDeg_const, IVT integer lemma
eq_of_continuousOn_int), periodic in delta
(chordDeg_add_one), symmetry/reversal corollaries
(chordDeg_one_sub, chordDeg_neg) -- not oddness.
exists_chordDeg_eq_pm_one: transport
ChordAngle.directed_degree (strip lift, signed half-turn
swap) along Gamma(exp theta)=gamma(theta/(2pi))
(Gamma via arg, continuity quotient I->Circle,
injectivity arg bounds + exists_int_sub_of_apply_eq);
chord lift s|->T(2pi s,2pi(s+delta)) changes by two swaps
2m pi.  Sign unforced: chordDeg_circle=1,
chordDeg_reversedCircle=-1 with all curve hyps
(reversedCircle_curve_hypotheses), dichotomy fails
(not_windingDichotomy_reversedCircle).  Filling predicates
ChordDegreeOne/ExteriorFilling/InteriorFilling
(loopWind, alphaDeg); TwoLifts implies all:
chordDeg_eq_one_of_twoLifts (chi along chord loop +
calibration degree 1), chordDegreeOne_of_twoLifts,
not_nonempty_twoLifts_of_chordDeg_neg_one, alphaDeg_curve,
exteriorFilling_of_twoLifts (loopWind xi (gamma t) =
alphaDeg alpha xi), interiorFilling_of_twoLifts
(loopWind xi (gamma u)=0).  Open: dichotomy/winding-1 =>
m=1 sign identification (Jordan-lite rotation index);
sufficiency loop identities => lifts (covering lift +
local path-connectedness).  Independent analysis concurred,
located directed-degree machinery.  Forty-six modules.
Next attacks: PL polygon curve data for split-lobe;
common-winding pocket coupling; sign identification
m=1 from winding-1 point (support-point first/last
crossing).

Pass 47 (December 25, Collin's choice) ran common-winding
pocket coupling: conditional, coupling killed as a
formalism, exact formula proved.  CommonWinding.lean
(408 lines): commonWind = pinchWind at P; contact positions
and order invisible (pinchWind_tau_indep_P/PR, segment
return change zero).  arc_change_eq_psi: calibration makes
t |-> psi (gamma t) Z + t + 1/2 an argument lift of
gamma t - Z in turns (rho Z >= 0, curve avoids Z), so
pinchWind_eq_psi_add_P/PR: w = psi-excursion over arc +
(y - x).  Thresholds pinchWind_P_eq_one_iff (excursion
1 - (y - x)), pinchWind_P_eq_zero_iff (-(y - x)): package
constrains excursion only mod 1 at endpoints, total over
period.  Complementary sum w + w' = 1 no contact hypothesis
(pinchWind_add_complementary_P/PR,
commonWind_add_complementary); same-level common integer
equal both predictions (exists_commonWind_int).
Height blindness concrete: rho-rescaling wall height < eps
genuine UnitPair, same locus, same w formula
(commonWind_height_blind).  Abstract folded arc incoherent
floors 1 carries assigned loop winding 0 and 1 around P
(abstract_commonWind_incoherent, loopWind computed).
Jordan bound named PinchJordanBound + PinchLoopEmbedded
(arc meets segment portion only endpoints); both loops
embedded dichotomy (1,0)/(0,1)
(commonWind_dichotomy_of_jordanBound), alternative =
pocket position, Reading plane data blind to T as Phi
pivot-blind.  Float research/2026-12-25-common-winding.py:
designs w=1 complementary 0 far before gap; toy Jordan bay
polygons same contact order tau_u<tau_v total winding 1
both predictions realize w=1 (bay up, long arc) and w=0
(bay down, short arc); non-simple spiral w=2 complementary
-1 total 1, bound needs Jordan input not sum.  Toys do not
satisfy marks/NoExtra.  Coupling to pivot/HalfSubfamily
needs T-liftability linked psi-excursion contact arc,
PhaseHeightCompatibility-strength.  Independent analysis
concurred.  Forty-seven modules.  Next attacks: PL polygon
curve data for split-lobe; sign identification m=1 from
winding-1 point (support-point first/last crossing);
tentacle phi-excursion realization / exclusion.

Pass 48 (December 25, Collin's choice) ran sign
identification m = 1 from a winding-1 point: conditional,
reduction to local winding proved, local statement isolated
as Jordan content.  SignIdentification.lean (437 lines):
winding constant along segment avoiding curve
(winding_eq_on_segment, continuous integer-valued);
winding zero strictly east of curve
(winding_eq_zero_of_re_gt, lift arg (-(gamma s - Z)) + pi;
exists_winding_eq_zero_east); nonzero winding points
approach curve with same winding (exists_winding_near_range,
first crossing segment to far east;
exists_winding_one_near_range).  Named LocalWindingSign:
near every curve point winding off curve is 0 or
chordDeg gamma (1/2).  Implies sign identification
(chordDegreeOne_of_localWindingSign), contrapositive
degree -1 excludes winding 1
(winding_ne_one_of_chordDeg_neg_one), globalizes to all
values 0 or chord degree
(winding_eq_zero_or_chordDeg_of_localWindingSign), at
degree 1 exactly WindingDichotomy
(localWindingSign_iff_dichotomy_of_chordDeg_eq_one).
TwoLifts implies it (localWindingSign_of_twoLifts), not
vacuous.  Not proved from curve hypotheses: Jordan-arc
separation; support first/last crossing pins outer arc
argument change, middle arc change uncontrolled, where
winding-1 east of level registers.  Next attacks: PL
polygon curve data for split-lobe; tentacle phi-excursion
realization/exclusion; local winding sign via Jordan-arc
separation / polygonal approximation.

Pass 49 (December 25, Collin's choice) ran PL polygon
curve data for split-lobe: close.  SplitLobe.lean: the
21-segment split-lobe polygon as PL curve gamma with
continuity (continuous_gamma), period 1 (gamma_periodic
via AddCircle.liftIco), strip injectivity (gamma_inj),
marks gamma (1/2) = Rsl, gamma (3/5) = i, prediction
avoidance (gamma_avoid).  Segment combinatorics exact
Z[sqrt3] decide certificates on scaled-by-20 vertices:
supporting-line separation nonadjacent pairs, adjacent
and wrap determinants, predictions off supporting
lines; no native_decide.  Cross argument change gap
arc -2pi (gap_change; segment-4 contact re<0, segment-6
zero re>0), far arc +2pi (far_change; reversed
segment-16 contact, segment-14 zero re>0), real-part
signs at imaginary zeros by Z[sqrt3] resultant
certificates; change_split/change_reverse give
full-period change 0 (cross_change_full);
reading_of_data yields unconditional Reading r=1/2
c=3/5 R=Rsl (splitLobe_reading).  Chart data only:
NoExtra reversed contact and T-joining still fail, no
UnitPair promotion, ChartData unconstructed.  Exact
mirror research/2026-12-25-split-lobe-pl.py.  Next
attacks: tentacle phi-excursion realization/exclusion;
local winding sign via Jordan-arc separation /
polygonal approximation; chart-bundle lift existence
for an explicit polygon (chi/psi monodromy).

Pass 50 (December 25, Collin's choice) ran tentacle
phi-excursion realization/exclusion: conditional, exterior
fat equality unconditional, no sector bound, no
realization.  TentacleWinding.lean (912 lines):
wingWindRight/Left integers off loops
(wingWindRight_int/Left_int endpoint bearings, no Jordan);
difference at predictions = coupling
(wingWindRight_sub_eq_coupling beta^(i),
wingWindLeft_sub_eq_coupling alpha^(+i), rotated avoidance);
constancy on preconnected avoid sets
(wingWindRight_eq_of_preconnected_avoid change_cont +
int_const).  Corridor avoids exterior loop =>
exterior_coupling_eq_zero_unconditional deletes
WingLoopWinding pass33; tight double spiral killed no
named hyps (not_unitPair_of_couplings_ne_zero_unconditional).
Rotation wingWindLeft Z = -wingWindRight (-iZ);
interior coupling = rotated winding difference
(interior_coupling_eq_rotated_winding); both zero if
-iP,-iPR one preconnected avoid J_R
(both_couplings_eq_zero_of_rotated_avoid) -- rotated pocket
exact obstruction, dumbbell interior coupling 1 genuine.
WingLoopJordanBound named => matching each prediction
(abs_wingWindRight_le_one).  Excursion contacts
exists_contact_of_level_between half-integer levels.
Abstract pass32 sector unbounded consistent.  Float
research/2026-12-25-tentacle-winding.py: wing windings
8 points split/best all zero, dumbbell wL(P)=1
wR(-iP)=-1; right finger iPR beta^(i)=3/4 cheap admissible
unjoined halves unjoined pieces 1005; left finger PR
alpha=3/4 simple windPR=0 contacts 4/4; compensated
alpha=beta^(i)=3/4 simple windPR=0 contacts 6/8.
Independent analysis supplied corridor-constancy coupling.
Fifty modules.  Next attacks: local winding sign via
polygonal approximation; chart-bundle lift existence
split-lobe; threaded tentacle template / rotated-pocket
position from NoExtra + joining.

Pass 51 (December 25, Collin's choice) ran chart-bundle
lift existence for split-lobe: conditional.  Alpha
component constructed, chi/psi lifts not.
SplitLobeChart.lean: quadrant-tracking infrastructure
(change_affine_mem_Ioo_of_det_pos/neg sine-of-lift + IVT;
arg_mem_Icc_of_quad_signs strict q=-2/1 sides;
change_eq_of_quadrant_tracking propagation tables).
Winding gamma around P = 1 and P*Rsl = 1 in Lean
(winding_P, winding_P_mul_Rsl, exact sign tables
quadP/detP/quadPR/detPR interval_cases + nlinarith sqrt3).
Hence alphaExtension_splitLobe (pass43 construction at P)
and windingRho_P_pos / windingRho_P_mul_Rsl_pos:
predictions strictly interior for windingRho.
Remainder exact: chartData_splitLobe_iff_twoLifts,
sectors_calibrated_of_twoLifts conditional.  Chi/psi =
Jordan content: psi via shelling contraction of triangulated
disk, chi via exterior collar PL homeomorphism paired with
its own alpha (alpha above not automatically paired);
dichotomy via explicit triangulation (19 triangles,
numeric ear-clipping from independent analysis, not Lean)
is the gate.  Exact script
research/2026-12-25-split-lobe-chart.py: quadrant tables
P/P*R, ray windings 1/1, chord half-period tracking
chord degree 1 exact (not Lean), float probes labelled.
Independent analysis child concurred on route ranking
(winding+alpha feasible; full TwoLifts needs
dichotomy+contraction+collar) and supplied triangulation/
shelling/collar plan.  Fifty-one modules.  Next attacks:
chord degree formalization via tracking; triangle winding
lemma + split-lobe dichotomy via triangulation; local
winding sign via polygonal approximation; threaded
tentacle / rotated-pocket.

## Pass 52 (2026-12-25): triangle winding + split-lobe dichotomy

Close for the dichotomy.  TriangleWinding.lean (1,406 lines):
segChange segment argument change (sign/magnitude/
antisymmetry/det-zero); triangle_segChange_sum CCW triangle
boundary change 2pi inside, 0 outside, SegClear excludes
edge cases.  tri 19 CCW ear-clipping triangles (tri_ccw
decide), sepTriCheck separating-edge certificates all 171
pairs, not_triInside_both via barycentric coordinates,
indSum in {0,1} from disjointness alone.
winding_eq_sum_segChange polygon decomposition;
sum_tri_segChange diagonal pair cancellation;
winding_eq_indSum_of_clear off curve+diagonals.
exists_perturb_off_diagonals along (10,1) transverse to all
18 diagonals (diagDetCheck), winding unchanged.
windingDichotomy_splitLobe unconditional;
windingRho_pos_iff / windingRho_neg_iff {rho>0}=interior,
{rho<0}=exterior off curve; winding_eq_one_iff_exists_
triInside / winding_eq_zero_iff_forall_not_triInside.
Exact script research/2026-12-25-triangle-winding.py all
checks passed.  Dichotomy gate removed; TwoLifts chi/psi
still not constructed.  Split-lobe fails NoExtra/joining.
Fifty-two modules.  Next attacks: chart-bundle lift
existence via triangulation (psi shelling contraction, chi
exterior collar paired alpha); chord degree formalization
via tracking; local winding sign via polygonal
approximation; threaded tentacle / rotated-pocket.
