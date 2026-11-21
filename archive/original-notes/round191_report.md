# Square Peg Conjecture — Round 191
## A sharp line-flatness obstruction, moving-center escape, and disjoint square-scale shells

**Date:** 17 October 2026. **Status:** Exact elementary geometric statements for arbitrary compact subsets of the plane, plus exact rational checks on the nested Jordan family of Rounds 178–190. This is **not** a proof of the unrestricted Square Peg Conjecture. The universal flatness condition is necessary, not sufficient, for the existence of a square. No new global topological degree or square existence theorem for arbitrary Jordan curves is claimed.

### 1. An intrinsic location-scale observable

For a compact curve `Γ`, a point `x∈Γ`, and `R>0`, define its **local line-flatness number**

\[
\beta_\infty(\Gamma;x,R)=\frac{1}{R}\inf_{\text{affine lines }L}\sup_{z\in \Gamma\cap\overline B(x,R)}\operatorname{dist}(z,L).
\]

The line is not required to pass through `x`; this normalization matches a conventional one-sided Jones-type beta number. The supremum includes all geometry of Γ lying inside the stated closed ball. An affine line `L` always gives an upper bound for β by using its maximal observed distance.

**Theorem 1 (sharp square forcing of non-flatness).** If `x=P_0` is a vertex of an inscribed square of side `s>0` on `Γ`, then

\[
\boxed{\beta_\infty(\Gamma;P_0,\sqrt2 s)\ \ge\ \frac{1}{2\sqrt2}=0.353553390593\ldots.}
\]

*Proof.* All four corners `P0,P1,P2,P3` lie inside `B(P0, √2s)` (the opposite one lies on its boundary). For any fixed line `L`, let `n` be its unit normal. The width of the square under projection onto `n` is `s(|n_x|+|n_y|)` after rotating coordinates with the square. This is at least `s`. Therefore any strip between two lines parallel to `L` enclosing all four corners has thickness at least `s`, and `max_j dist(P_j,L)≥s/2` for **every** affine line. Dividing by `√2s` proves the claim. The constant is sharp for a four-point square as a finite compact set; for an entire Jordan curve, the corresponding β can be larger.

Thus, for any `r0>0`, if `β_∞(Γ;x,R)<1/(2√2)` for all `x∈Γ` and all `0<R≤r0`, **Γ has no inscribed square of side `s≤r0/√2`**. This is a *negative-scale criterion*, not an existence result.

### 2. Quantitative consequence for approximating curves

**Theorem 2 (moving-vertex localization for approximate curves).** Let `Γ` and `Γ~` be nonempty compact plane curves with Hausdorff distance at most `ε`. If `Γ~` contains a square of side `s>2ε`, then there exists `a∈Γ` such that

\[
\boxed{\beta_\infty\big(\Gamma;a,\sqrt2s+2\varepsilon\big)\ \ge\
\frac{s/2-\varepsilon}{\sqrt2s+2\varepsilon}.}
\]

*Proof.* Match each square vertex `Q_j∈Γ~` to a `P_j∈Γ` with `|P_j-Q_j|≤ε`; set `a=P0`. Then every `P_j` is inside `B(a,√2 s+2ε)`. The range of projections onto any unit normal changes by at most `2ε` under these perturbations, so the four `P_j` have projected width at least `s−2ε`. Any line incurs maximal distance at least half that. Divide by the ball radius. The result is entirely elementary, valid without tangent, rectifiability, differentiability or a Jordan assumption.

**Corollary (family-dependent side-length barrier).** Suppose `β_∞(Γ;x,R)≤δ` for every `x∈Γ` and `R≤r0`, with `δ<1/(2√2)`. Every square of `Γ~` with `2ε<s≤(r0−2ε)/√2` obeys

\[
\boxed{s\le\frac{1+2\delta}{\tfrac12-\sqrt2\delta}\,\varepsilon.}
\]

The bound is a direct rearrangement of Theorem 2; no assertion of existence follows. Example: for `δ=1/8`, the coefficient equals `~3.867`. Notice this bound involves **both** location and scale, and cannot follow merely from a tangent at one predetermined point.

### 3. Exact nested module model and witnessed shells

Use the same rational 48-node reference module `M` as Round 190, located on the bottom of the asymmetric heptagon used in Round 180. Level `n≥3` has center

`x_n=2/5+2^(-n)`, size `σ_n=4^(-n)`, and translated/scaled points `(x_n+σ_n x, σ_n y)`.

The exact reference square witnesses are

\[
A=\left[(-77/400,2/25),(-77/400,6/25),(-141/400,6/25),(-141/400,2/25)\right]
\]

with side `4/25`, and `B` formed from the four points of `A` by `(x,y)\mapsto(x/2−1,y/2)`, side `2/25`. All four vertices in each case lie on **strict interiors** of designated module edges. Fraction arithmetic certifies the four-corner square equations for the reference module and levels `n=3,...,18`. The similarity formula proves the assertions for every `n≥3`.

Therefore, for every level, two exact square sides are

\[
\boxed{s_{n,A}=\frac4{25}4^{-n},\qquad s_{n,B}=\frac2{25}4^{-n}.}
\]

A *different smooth-connector variant* from Rounds 177–178 also contains at least one selected cubic-branch square with side `0.18523 4^{-n}<s_{n,C}<0.18524 4^{-n}` (the detailed identity was established in Round 178). This additional branch is not asserted for the undeformed polygonal spine: it depends on that smooth connector modification. The roof squares A/B persist in either variant because their supporting edges are unchanged.

Define annular scale shells

\[
\boxed{\mathcal S_n=[(3/40)4^{-n},\ (19/100)4^{-n}].}
\]

These contain the two polygonal witness sides and also contain the selected cubic-branch sides in the modified family. Shells are disjoint:

\[
\max\mathcal S_{n+1}=\frac{19}{400}4^{-n}
<\frac3{40}4^{-n}=\min\mathcal S_n.
\]

Hence there are infinitely many **disjoint side-length bands with known exact squares**, simultaneously localized to disjoint moving module slabs. Nothing here establishes that the gaps between these bands have no *other* squares.

### 4. Fixed-point versus moving-point flatness

The module has `|x|≤1037/800`, `|y|≤819/2000`. Its scaled copies satisfy for all points on the polygonal spines (and the unmodified connecting horizontal segments)

\[
|y|\le (x-2/5)^2
\]

near the accumulation point `z*=(2/5,0)`. The inequality was checked not only at the vertices but on whole line segments by comparing the **largest** possible `|y|` with the **smallest** possible positive `x−2/5`. For small `R`, the rest of the heptagon is outside `B(z*,R)`.

Choosing the horizontal axis as the fitting line immediately yields

\[
\boxed{\beta_\infty(\Gamma;z_*,R)\le R\ \longrightarrow\ 0.}
\]

On the other hand, at the **first vertex** `a_n` of witness `A` at level `n`, with `s_n=(4/25)4^{-n}`, Theorem 1 gives

\[
\boxed{\beta_\infty(\Gamma;a_n,\sqrt2s_n)\ge1/(2\sqrt2)\quad\text{for every }n.}
\]

The moving vertex is

\[
a_n=\left(\frac25+2^{-n}-\frac{77}{400}4^{-n},\ \frac2{25}4^{-n}\right).
\]

Consequently, with `d_n=|a_n−z*|`, we have

\[
\boxed{\frac{s_n}{d_n^2}\longrightarrow\frac4{25}},\qquad
\boxed{\frac{d_n}{s_n}\longrightarrow\infty.}
\]

This is the sharp conceptual distinction: the curve becomes asymptotically a line under **fixed-center** blow-up at the accumulation point, while **moving-center** blow-ups at square-vertex scale retain a unit square and the nontrivial 48-node module geometry. For every fixed bounded viewing window around the normalized moving vertex, other modules recede to infinity after dividing by `σ_n` because their gaps are of order `2^{-n}` rather than `4^{-n}`.

### 5. Compactness interpretation for hypothetical square-free limits

If `Γ_n→Γ` in Hausdorff distance `ε_n→0` and `Γ_n` contains squares of sides `s_n→0` such that `s_n/ε_n→∞`, then Theorem 2 guarantees a sequence of **moving points** `a_n∈Γ` and radii `R_n≈√2s_n` with

`liminf_n β_∞(Γ;a_n,R_n) ≥1/(2√2)`.

Moreover, the rescaled closed sets `(Γ−a_n)/s_n` contain four points tending (along a subsequence) to the vertices of a unit square. Local Hausdorff precompactness for closed subsets of `R²` then gives a *moving-center weak tangent* of Γ containing an exact unit square. It need not be a Jordan curve, and a square on this weak tangent need not yield an exact square on Γ at any fixed positive size.

This exposes a two-case obstruction for a would-be square-free limiting curve:

1. Approximation squares stay comparable in size to approximation error, `s_n=O(ε_n)`: then the limit's flatness says little about them.
2. Some squares are large relative to error, `s_n/ε_n→∞`: their geometry forces a square-bearing moving-center weak tangent of the limit.

Neither case alone produces a contradiction. To prove the unrestricted conjecture, additional global topological information would have to force at least one square to remain at positive size or show that these two escape channels cannot exhaust the required parity.

### 6. Scope and relationship with literature

All inequalities are elementary and may overlap with standard ideas in quantitative rectifiability. They are not asserted to be novel to the literature. The central Square Peg Conjecture remains open for arbitrary Jordan curves. Relevant existing results:

- Gregory Chambers, *On the square peg problem*, Discrete & Computational Geometry (2025), https://arxiv.org/abs/2203.02613, proves square existence for curves suitably close to a smooth reference curve using a related no-intermediate-square mechanism.
- Terence Tao, *An integration approach to the Toeplitz square peg problem*, https://arxiv.org/abs/1611.07441, explicitly discusses the failure of naive approximation when small squares collapse.
- Xiangfei Li and Yichen Pan, *Rectangular Pegs on Jordan Curves of Finite p-Variation* (September 2026), https://arxiv.org/abs/2609.04918, treats finite p-variation curves for p<2.

**Next experiment:** formulate a *two-parameter topological ledger* in square size and square center. Test whether the signed square degree can leave any compact positive-size region solely by crossing the small-size boundary, and determine whether the moving-flatness concentration can be used to retain an annular class. An ordinary sum of selected local degrees is not a well-defined global invariant without the untracked configurations.

### 7. Reproduction and caveats

Run `python verify191.py` (standard `fractions`, plus `numpy`, `matplotlib`). The program reconstructs the exact rational 48-node module, verifies two exact square witnesses for 16 levels, checks disjoint scale bands, checks the quadratic flatness inequalities and module separation, and produces `scale_location_ledger.csv` and three graphics. The sharp line-flatness inequalities are proved above rather than computed by sampling. The cubic branch is carried forward from the separately verified Round 178 variant. None of the plots is a complete global square census.