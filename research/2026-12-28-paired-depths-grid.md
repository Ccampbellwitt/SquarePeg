# From an outer angle lift to exact action

December 28, 2026 · [Dependencies and notation](../docs/paired-depths.md) · [Lean audit](../scripts/lean/PairedDepthsChecks.lean)

This is a local result. The global selection of a nonzero chart for a Jordan curve, the fourth boundary contact and the unrestricted conjecture remain open.

## Inputs and conclusions

Use the extended cone profiles of the [December 27 handoff](../docs/codex-c4-handoff-2026-12-27-paired-depths.md), continuous on the real line with primitives $F,G$. Fix a nonvanishing outer field with a continuous real argument meeting the two strict axis inequalities in [CornerLift](../SquarePeg/PairedDepthsLift.lean). Let its chart size be $L$, and take $T>0$ with $12T\le L$.

1. [Index transfer](../SquarePeg/PairedDepthsTransfer.lean) and [inheritance](../SquarePeg/PairedDepthsInherited.lean) give the same signed inner index. The comparison uses a common small grid on the interpolation, with the same orientation on both end faces. A positive inner chart of size $4T$ suffices here. The outer index dichotomy by itself permits zero.
2. [Forced cuts](../SquarePeg/PairedDepthsForcedCuts.lean) gives the failed shortening for every smoothing parameter in $(0,T)$. Passing to the limit supplies both the common-cut inequalities and the sign rule. The smaller cutoff in `forced_three` has two distinct positive placements and one negative placement.
3. [Exact action](../SquarePeg/PairedDepthsExactTrace.lean) gives $0<a<T$ and $d>0$. For each $c\in[0,d]$ and continuous function $R$ of the depth triple, assume $R\ge c$ everywhere and $R=c$ for $\max(s,t)\ge T$. Then a compact connected family of triples in $a\le\max(s,t)\le T$ has
   $$
   0<h<\min(s,t),\quad q=0,\quad p>0,\quad A,B\ge0,\quad W\ge R.
   $$
   All obey $A=0$ for $t>s$ and $B=0$ for $s>t$. One triple meets $W=R$ and one meets $\max(s,t)=T$. They may coincide. The band works uniformly, while the family may depend on the request.
4. [Fixed shift](../SquarePeg/PairedDepthsFixedShift.lean) sets $R=0$. The point with $W=0$ is an exit using the entire retreat. There is another genuine placement with the same signed shift $D=t-s$, both inner marks strictly earlier, and $p=q=0$. Its outer cutoff is less than three times the original one. The lift gives $A=-B\ne0$ there.

## Why a failed shortening must occur

The proof uses the scalar action
$$
W=F(s)-F(s-h)+G(t)-G(t-h)+\tfrac12(D^2-h^2).
$$
With $x$ in the unit cube, set $y=Tx_0$, $h=2Tx_1$ and $D=12T(x_2-1/2)$. The smooth maximum chart has
$$
 t=y-\tfrac12(\sqrt{D^2+\varepsilon^2}-D-\varepsilon),\qquad s=t-D .
$$
Before rescaling the coordinates the partials are $p+q$, $-q$ and $-(1-\alpha)A+\alpha B$ with $\alpha=(1-D/\sqrt{D^2+\varepsilon^2})/2$. Only the primitives need derivatives. The functions $f,g$ need continuity.

[RegularBox](../SquarePeg/PairedDepthsTerrain.lean) states the precise boundary and critical-point conditions. A positive point away from the two shift ends with no available direction of strict coordinate increase must be a tangential zero on $x_0=1$, with strictly positive normal derivative. At both shift ends the action is positive and the derivative points out. A full critical point must have $x_0=0$ and zero value. The proofs are in [the face estimates](../SquarePeg/PairedDepthsTerrainActionFaces.lean).

[Selection](../SquarePeg/PairedDepthsSelection.lean) uses separation of inner bands. The continuous sign function $m$ is positive at every top tangency with positive normal and never zero at a tangency. Its closed nonnegative region misses the bottom, the two retreat walls and both shift ends. The same separation later keeps the projected connected family a positive distance in cutoff from zero.

Suppose no positive retreat can be shortened to a nonpositive value at a selected top tangency. Choose an arbitrarily short rail at fixed retreat across the top. Compactness gives a common strictly positive threshold below the two end faces, the rail and all segments from top tangencies to the rail. This is [the margin lemma](../SquarePeg/PairedDepthsMargins.lean). Including the zero retreat in these segments would invalidate this step.

### A finite count

Subdivide each coordinate into $n$ parts. Order vertices by action, breaking ties injectively. A cell belongs to its least vertex and contributes $(-1)^{\dim}$ there. Above a fixed threshold, the sum of counts over high vertices equals the Euler characteristic of the induced complex. The same is true in one [edge-connected component](../SquarePeg/PairedDepthsComponent.lean) because every corner of a high cell is connected to every other one.

- [Cancellation](../SquarePeg/PairedDepthsCancel.lean) pairs a flat cell with its forward prism. It needs strictly increasing comparisons on the parallel edges in the vertex star and a lower predecessor when one is present. A single higher neighbor is insufficient.
- At an [outward face](../SquarePeg/PairedDepthsWalls.lean) there are only flat contributions. Each end face contributes one.
- The [Euler bound](../SquarePeg/PairedDepthsEuler.lean) is at most one if both the vertex set and its complement in the full integer lattice are connected by edges. The proof is over the rationals. Edge boundaries contain every vertex difference. A lattice potential [fills closed face chains](../SquarePeg/PairedDepthsEulerFill.lean) using cubes of the induced complex. Rank-nullity gives the bound.
- For positive thresholds, a low interior vertex can move downhill or down a low column near a critical limit. This gives [exterior connectivity](../SquarePeg/PairedDepthsDownhill.lean). Under the assumed failure of the conclusion, high vertices can climb or reach the end faces along [the rail](../SquarePeg/PairedDepthsRail.lean). The proof uses one ultrafilter refining the tails of the natural numbers to choose a common subdivision satisfying finitely many estimates. It requires no explicit numerical mesh size.

### The missing unit

Compare the ordered face grids on adjacent horizontal slices. Near the boundary of the mask the tangential gradient is nonzero, hence one parallel direction increases strictly for both orders. [Order transport](../SquarePeg/PairedDepthsReorder.lean) changes the order using consecutive inversions while preserving every strict comparison shared by both orders. A change of owner across the mask can only involve vertices whose counts cancel. A change of mask membership has the same property. Thus the selected sum at the top equals the empty sum at the bottom.

All contributions to the high count are now on the two shift ends and the selected top. Its value is $1+1+0=2$, contrary to the bound of one. This proves [the failed shortening](../SquarePeg/PairedDepthsBoxFailure.lean).

## Reaching equality on one connected set

We now drop the assumption about shortening. Above a positive threshold below the rail and ends, retain only the high component joining them. Its complement is still connected. The two end contributions still sum to two, so the [selected top contribution in that component](../SquarePeg/PairedDepthsSpan.lean) is at most $-1$.

Suppose the top and the equality set can be separated in the compact set of selected tangencies with $W\ge R$. A clopen separation and a continuous sign function distinguish the part containing the top. Retain only vertices with the chosen signs and belonging to the high component. Use the **same three-dimensional component** on every slice. Near a limiting point strictly above threshold, two nearby grid points are joined by the full coordinate rectangle in the high set. Thus a boundary of the modified mask cannot pass through a selected tangency in that part. The [transport argument](../SquarePeg/PairedDepthsTraceCollar.lean) again gives zero on top, a contradiction. For the zero threshold, strict separation would persist at a small positive threshold by compactness. This avoids using a downhill argument at zero.

The resulting [connected component](../SquarePeg/PairedDepthsLevels.lean) meets both the prescribed action and the top. A uniform positive rail and the separation of the inner bands allow a [closed connected limit](../SquarePeg/PairedDepthsClosedLimit.lean) as the smoothing tends to zero. The bounds $DA\le\varepsilon p$ and $-DB\le\varepsilon p$ imply the desired sign rule in that limit. The tie condition follows from $A,B\ge0$.

## The earlier stationary point

At the zero-action point let $r=s-h$, $x=t-h$. Keep these inner marks fixed and vary the retreat $z$ by moving the outer pair to $(r+z,x+z)$. The derivative of the action in $z$ is $f(r+z)+g(x+z)-z$. The action starts at $D^2/2$, ends at zero and has strictly positive derivative at the end. A negative-action point with negative derivative exists in the interior. The resulting deficit interval gives two distinct outer-gap roots at the original inner marks.

The [two-segment construction](../SquarePeg/PairedDepthsEarlierSegments.lean) continues to a point with $q=0$ and $p<0$ at the same shift. Along the actual inner equation, moving back toward the starting marks gives an earlier root of $p$. The [negative family](../SquarePeg/PairedDepthsEarlierFamily.lean) controls $p,q$ and their sum. It does not control the separate signs of $A$ and $B$.

**Remaining implication.** The sum $A+B=0$ at a stationary point allows cancellation. [Three stationary points](../SquarePeg/PairedDepthsEarlier.lean) require an extra hypothesis about two ordered retreats on opposite sheets of the inner angle. Even then the opposite signs of $A$ are at different points. A connected family preserving both equations between opposite signs would suffice, with the chart on the actual graph arms. Establishing that continuation, or another common zero, is open.

## Team and review record

The December 28 continuation started at the previous checkpoint in PR #266, now on main after PR #265. Work ran in batches. During the grid proof the team shifted effort from the planned 60/20/20 split toward Lean implementation and independent checking.

| Role | Contribution and review |
| --- | --- |
| Lead | Integrated the two index calculations, formalized the cell counts, limiting grid estimates, component transport and action conclusions. |
| Degree | Checked the signed transfer and implemented the continuous selection. |
| Connector | Reviewed the grid argument and implemented the finite reordering, linkage and component results. |
| Turn | Computed the gradient and boundary conditions, proved the rail estimates and translated the top failure. |
| Scale | Proved the uniform margins and the connected limiting argument. Checked the action-level endpoints. |
| Euclid | Independently found the earlier fixed-shift construction and formalized the stationary and negative-family implications. |
| Gauss | Developed the finite cubical alternative, proved its Euler bound and reviewed the limiting count and fixed-shift argument. |
| Ramanujan | Explored a separate moving-probe argument for general C4. |
| Cusp | Checked the moving-probe route and the obstruction to collapse in a single local graph chart. |
| Erdős | Challenged the stationary comparison, checked the distinction between the two scalar boxes and reviewed the sign dependencies. |

The moving-probe route and proposed stronger multiplicity statements are separate paper investigations. They are not inputs to the Lean theorems. The team checks are internal. The [roadmap](../docs/proof-roadmap.md) keeps the unconditional conjecture open.
