# C4 · Barriers from the two angular bounds

**Paper result.** In the single-label regime, the
[ordinary-cut argument](2026-12-16-c4-ordinary-cut.md) rules out
even interleaved exceptional starts whenever the degree summed over signs
vanishes on the two pieces. The key is to transport *one* of the
actual signs from a fine cut to a fixed positive gap. Which sign
we use may depend on the cut.

## 1. Statement

Use the [actual-sign selection](2026-12-15-c4-actual-sign-parity.md)
with fixed order ABC, fixed winding vector and nested closed
middle-parameter bins of odd degree for each actual sign, shrinking
to p. Use the [acute gap comparison](2026-12-15-c4-linked-diagonal-classes.md#4-a-second-choice-retaining-opposite-actual-signs)
and the [ordinary-cut notation](2026-12-16-c4-ordinary-cut.md#1-statement).
In particular b is the start of the acute diagonal, c=b+g its end,
A*=γ(b)+α(γ(c)−γ(b)), G=ρ(A*) and H is the other residual.
We assume square exclusion.

Suppose there is a continuous argument θ of G+iH in quarter turns
on the open triangle of increasing chords in a chart about p, with

    −3 ≤ θ ≤ 3.

Suppose further that on every row of fixed start at least one
of these bounds holds throughout the row:

    P:  θ ≤ 1,                      N:  θ ≥ −1.

Here is a sufficient condition using **only G tests**. Suppose all
chords with G>0 in the chart have a single label, normalized so
their angles lie in (−1,1). Suppose no fixed start admits both
a strict G+ and a strict G− test. These are crossings of G with
H strictly positive and strictly negative, respectively, with
all orders of the right vertex allowed. The single label gives
the strip [−3,3] by continuity on the connected chord triangle:
leaving through either end from a positive sample would give a
positive sample with another label. There are positive samples by
the [two-disk construction](2026-12-15-c4-shared-vertices.md)
in the chosen left domain. Indeed the diagonal prediction lies
within the chord length divided by √2 of a full-shift endpoint
whose left clearance divided by that length tends to one.
No simultaneous sample with H<0 is needed. A row going from
strictly below −1 to strictly above 1 crosses both −1 and 1.
Trim the passages to disjoint small bands about those levels.
The other residual has constant strict sign on each band, negative
at −1 and positive at 1. This gives the two forbidden tests even
if a whole interval maps to a level. Hence every row has P or N.

This sufficient condition uses a different label from the
fourth-quadrant label in the example of
[ordinary cut §5](2026-12-16-c4-ordinary-cut.md#5-a-one-sided-consequence-at-the-actual-sign-limit).
That example used [−3,2]. Here the strip allows both outer levels. The
proof below uses only [−3,3] and the row alternatives P and N.

Then p must have **both** bounds on its row. Thus G≥0 on the
outgoing axis at p and the ordinary correction d is defined. If
p is an endpoint of any of the nested support bins, the hypotheses
are impossible. Otherwise in the original positive orientation the
only possibilities left by this argument are

* d>0 and 1≤n_B≤d, or
* d<0 and d+1≤n_B≤0.

In particular d=0 is excluded. The proof uses neither an incoming
axis condition nor H≤0 on the outgoing axis.

## 2. Transport between two starts with a common bound

Work in one fixed parent chart. Write a=b−t with 0≤t≤δ as in
[ordinary cut §3](2026-12-16-c4-ordinary-cut.md#3-a-displaced-degree-and-an-avoiding-path).
Choose the short parameter window δ first, then a fixed g₀>0
small enough that A=A* is excluded on t=δ for all b near p
and all 0<g≤g₀. This uses injectivity at separation δ and
uniform continuity. At t=0 equality is impossible for positive g.
On every compact positive slab we can thus perturb A* sufficiently
little to preserve these barriers. Work in one oriented Jordan chart
around γ(p), so that an upward displacement of the prediction puts
a closed-left point in the open left domain. The missing sign uses
the original H.

Here is the transport assertion. Take any two distinct starts near
p, each either a #229 support cut of the selected list or an ordinary
cut with both bounds and the upward convention. Take the bottom gap g>0 sufficiently
small for these particular endpoints. If both starts satisfy P,
the bottom degree on the interval between them for **H positive**
is zero. If both satisfy N, the same holds for **H negative**.
The neighborhood of p is fixed before choosing the starts. The
smallness threshold on g and the subsequent displacement size can
depend on them.

At an original root with H positive the angle equals 1 or −3,
and at one with H negative it equals −1 or 3. On the compact slab
[g,g₀] these levels, the two signs and the winding labels can be
localized on every sufficiently small perturbation by fixed disjoint
neighborhoods of the original classes. More explicitly use disjoint
small angle bands about the four levels, evaluating θ on the
original diagonal. The root set stays inside the bands by compactness,
and the continuations of the winding integers exist by noncollinearity
at all original roots. The equation and its perturbations here are
the two real coordinates of A minus the prediction.

First remove the outer levels **at the bottom**. For H positive
the outer level is −3 and for H negative it is 3. Neither has a
selected root at an endpoint. A support excludes the selected
vector at this gap. An ordinary endpoint here satisfies both bounds
and therefore has angle in [−1,1]. For each outer selection remove
the ordinary displacements by compactness and then push the
prediction slightly downward. In small bands about −3 and 3 the
original G is nonpositive by the global strip, including equality
at the endpoints. Thus the downward push kills the selected roots.
The degree of each outer selection was zero. The homotopies here
are localized separately on the outer selections. Other roots,
including those with other winding vectors, do not require boundary
avoidance on these homotopies.

It remains to transport level 1 for P, or level −1 for N. Use a
common small positive upward displacement over the entire rectangle
of b,t and the entire slab of gaps. At the bottom this computes
the conventional degree by interpolation. At a support this uses
only its exclusion at the bottom. At an ordinary cut keep the
displacement positive. Throughout the slab a P endpoint has G≥0
in a narrow band about 1, and an N endpoint has G≥0 in a narrow
band about −1. Hence there is no displaced root of the transported
level at either endpoint, even for gaps too large for the particular
support test. Homotopy invariance takes the degree to g₀.

## 3. Why the top degree is zero

Shrink the neighborhood of p using only g₀. If at b=p there is
no root of the transported level in the permitted t interval,
compactness gives the assertion. Otherwise there is exactly one
such t by injectivity, in the interior. At all sufficiently close
starts and small displacements, all roots at this gap have that
same level, missing sign and winding vector by continuity. Thus
either none are selected or every root is selected.

In the latter case all intersections of the displaced prediction
with Γ lie in the permitted open a interval, by continuity of
the curve inverse at the original point. At each of the two starts
the appropriate bound and proximity to the level imply G≥0 before
the displacement. Both endpoint predictions are now strictly left.
Extend a to the whole parameter circle by excision, cutting at a
parameter away from this neighborhood. The two cut edges cancel.
The remaining winding is up to sign the difference of the two
indices of Γ at these predictions, zero since both are on the same
side. The coordinate change from t to a has a constant orientation
sign. This proves transport, even when a whole interval of
unperturbed predictions at the top lies on Γ.

## 4. Applying transport to the nested bins

If p violates one row bound, that violation persists at a single
fixed chord end for every sufficiently nearby start. All those
starts therefore have the other bound. Apply transport to the
two supports of a sufficiently fine odd bin, contradicting one
of its two odd degrees. Hence p satisfies both bounds.

If p is a support endpoint of a nested bin, it remains one in
every finer bin containing it. Its bound can be matched to either
bound of the opposite support, so the same contradiction applies
without an ordinary displacement at p.

Otherwise split a sufficiently fine odd bin at p. Both pieces
have zero degree for at least one actual sign by transport.
Use the same positive displacement at p on the two pieces, taking
a common sufficiently small gap and displacement. The support
criterion of [ordinary cut §§1–4](2026-12-16-c4-ordinary-cut.md)
makes the two sign parities equal on each piece except in the
listed ranges. Outside those ranges both parities are zero on
each piece. Adding across p gives the contradiction.

For an original CBA selection reverse the parameter, keeping
the same physical vertices and the same physical supporting
disks. The new ABC coordinates use the new left domain, hence
both sign names swap. The sign degrees are still odd modulo two.
All three winding integers negate because each oriented loop is
reversed. If the original middle label was n and the winding
about a chosen support center was m, the new label is −n and the
new center winding is −m. In particular these still differ.
Apply the argument with the angle bounds in the new coordinates.
The general criterion of ordinary cut §4 then uses −m outside
the interval with endpoints −n and −n−d. This always holds at
d=0, which suffices to exclude that case in either orientation.
No relabelling of the original support lists by an interior or
exterior test on the negated winding is justified. The integer
exceptions in §1 are stated only for the positive ABC convention.

## 5. The exact partition of nearby supports

Keep the selected order and winding vector. Take **all** nearby
support cuts of the kind prescribed for this vector, including ones
outside the original lists. We may insert any finite collection
into a sufficiently fine partition by the same support argument in
[#229 §3](2026-12-15-c4-actual-sign-parity.md#3-coordinates-and-barriers).
For two such cuts let D be the mod-two degree of the interval
between them at sufficiently small positive gap for either missing
sign. The two degrees agree by #229 and the acute gap comparison.
The threshold may depend on the cuts. By using a common small gap
for each finite calculation, D is additive on adjoining intervals
and thus satisfies D(x,z)=D(x,y)+D(y,z) in any order, with
D(x,x)=0.

If two nearby supports have one bound in common, §2 gives D=0.
The two ends of a sufficiently fine odd bin therefore have opposite
bounds, each satisfying just one. No nearby support can satisfy
both, since it would have D=0 to both ends. Comparing any pair to
these ends by additivity proves that D=1 **exactly** for opposite
types. In particular the two disjoint open sets of starts

    U = {some θ > 1},       V = {some θ < −1}

contain all these supports, and both accumulate at p. Openness here
uses one fixed witnessing chord end. Since these supports are dense,
the two closures cover a neighborhood of p.

Every nearby point in the intersection of the closures has both
bounds and G≥0 on its outgoing row. The outgoing correction d has
the same value there as at p, after shrinking the neighborhood.
Indeed fix a common small positive gap and use one oriented chart
for all these starts. The two ends of the path in ordinary cut §2
vary continuously in the closed upper half of the chart. Join them
via a fixed upper interior point by straight segments in the chart,
and measure the change of physical argument about the varying
start. Neither endpoint equals the start and the path interior
lies strictly above the chart axis. This change is continuous and
belongs to 45°+360°ℤ, so is locally constant on the indicated set.
No continuity of first-hit times is involved.
