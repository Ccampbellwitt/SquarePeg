# Moving a support vertex to bring the diagonal midpoints together

December 28, 2026. The unrestricted conjecture remains open. The proofs below distinguish what follows from one support gap with a winding change, what Lean checks, and what two exact polygon computations rule out.

## What changed

The earlier [midpoint bound](midpoint-margin.md) kept all six distances positive while measuring the midpoint difference. The new method starts from a side $BU$ of the proposed square and lets **both marks move on the original curve**. This gives exact squares under an upper motion condition. A lower motion can instead force two disjoint families of genuine triangles. We exhibit the failure on a simple hexagon.

A separate [four-contact argument](../research/2026-12-28-defect-sweep/horizontal-expansion.md) on paper uses the same two arcs. It gives one connected family of actual equal perpendicular diagonal pairs with a horizontal base, uniform separation and controlled division of the overhang under square exclusion. Its existence proof uses three-dimensional degree. Lean checks the formulas and the lower bounds. The missing step is forcing the *sum* of the overhangs to vanish.

## Input and definitions

Put the Jordan curve $\Gamma$ in $0\le x\le D$. The opposite support point is $B_0=0$. A segment minus its endpoints on $x=D$ is missing from the curve. Let $J$ be the recessed arc between its endpoints with $0<x<D$ on its open part. The other arc is $K$ and contains $B_0$. Use signed distance $\rho$, positive inside. For $B=(b,c)$ and $U=(x,y)$ write
$$
 s=x-b,\quad d=c-y,\quad
 P=B+i(U-B)=(b+d,c+s),\quad Q=U+i(U-B)=(x+d,y+s).
$$
Write $A=\rho(P)$, $C=\rho(Q)$ and $F=A+iC$. A simultaneous zero with $B\ne U$ is an exact square in the geometric order $B,U,Q,P$. Its diagonal midpoint identity is $B+Q=U+P$.

**Input to the new Lean theorems.** On the initial row $B=B_0$ the corner test along the chosen arc has a nonzero relative winding. With the cut along the positive real ray, the lifted argument minus the cut argument has different endpoint values. This is the repository predicate "Changes". A nonzero jump does not require simple crossings.

The earlier [paired support theorem](../SquarePeg/PairedSweep.lean) gives an odd jump in one order under its winding and square-exclusion hypotheses. The [support note](../research/2026-12-16-c4-support-winding.md) explains the input from [Hugelmeyer, Lemma 1](https://arxiv.org/abs/2301.01340). If $U$ comes first, reflect in the horizontal axis and swap the base labels to restore the displayed formula. This interchanges the readings and preserves nonvanishing of the jump because both initial endpoints avoid the closed first quadrant. Reversing the arc parameter only changes the sign. The entire passage from an arbitrary Jordan curve to the geometric inputs is not part of this new Lean check.

## Two ways to move the anchor

Use a parameter rectangle $p=(u,v)\in[0,1]^2$, with $U=U(u)$ and $B=B(v)$. Write $\eta>0$ for a common separation bound.

**Three edges avoiding a cut.** If the two vertical edges and final row all avoid the nonnegative real ray, $F$ has a zero. Otherwise its phase would have a real lift on the whole rectangle. Along the three joined edges the difference from the cut argument is a constant multiple of $2\pi$. The initial lift would have equal endpoint corrections, a contradiction. See [GapDeformation](../SquarePeg/GapDeformation.lean) and [MovingVertex](../SquarePeg/MovingVertex.lean). For instance, if $d\ge\eta$ and the final $x+d>D$ for every mark, $Q$ lies beyond the right support on all three edges.

**Moving toward a highest point.** Assume $B$ starts strictly to the left of the entire arc and ends at a global height maximum. Suppose $d\ge\eta$ throughout. If every horizontal chord from a point $U$ to the right has length strictly below $\eta$, then a square with side at least $\eta$ exists in these two arcs.

To prove this choose continuous $w(u)>0$ so that $w(u)s(u,0)\ge A(u,0)$, for instance $(|A(u,0)|+1)/s(u,0)$. Apply the preceding argument to
$$
                \min(A,ws)+iC .
$$
On the two vertical edges $C<0$. At the final row, $s>0$ puts $P$ above the curve and $s<0$ makes the real part negative. Wherever $s=0$, $Q$ lies directly to the right of $U$ by distance $d\ge\eta$, so $C\ne0$. Thus a zero of the modified test is an actual zero of $F$ with $s>0$. This proves [upper_square](../SquarePeg/UpperSweep.lean). The initial jump alone does not guarantee that this upper path or this bound exists.

There is a useful alternative even without the height separation or the chord bound when the two arcs remain disjoint. Put $g=\min(d,ws)$. Initially $A\le d$ because signed distance is at most the horizontal coordinate of $P$ in the supporting strip. The initial row is therefore unchanged by clipping at $g$. At an original endpoint of $J$, $g>0$ gives $C<0$. At the highest anchor, $g>0$ gives $A<0$. By [upper_track](../SquarePeg/UpperTracks.lean), either a square occurs with both $s,d>0$, or a compact connected set with $g\ge0$, $C=0$ and $A\ge0$ joins the initial row to $g=0$. At its exit, the base is horizontal or vertical. In the vertical case $Q$ is a genuine rightward horizontal return. The abstract theorem is formalized. This choice of coordinates and its application are given here on paper.

**Moving toward a lowest point.** Use the [record selection](../research/2026-12-28-defect-sweep/horizontal-record.md) to get disjoint arcs, shortening $J$ if the endpoint is the unique bottom. On the two vertical edges and final row we need only
$$
             d\ge0\ \Longrightarrow\ C\le0,\qquad
             d>0\ \Longrightarrow\ C<0 .
$$
The record proof gives these signs. It does not assume any continuity of the first hit of a horizontal line. For any continuous positive $k$ on the rectangle, form
$$
 m=\min(A,d),\qquad H=m+i\big(C-k(A-m)\big).
$$
The initial row is unchanged. Unless an actual square already occurs with $d\ge0$, the three remaining edges avoid the cut. In particular at $d=0$, $A>0$ and $C\le0$, the imaginary part is strictly negative. The forced zero is an actual square with $d\ge0$ or satisfies $d=0,\ A>0,\ C=kA$. The nonnegative sign restriction in the square alternative is important.

[LevelContacts](../SquarePeg/LevelContacts.lean), [HorizontalBases](../SquarePeg/HorizontalBases.lean) and [TriangleTracks](../SquarePeg/TriangleTracks.lean) give the following conclusions if no such square occurs.

* On one compact connected family of horizontal bases, both predictions lie in the closed domain. Each reaches the curve somewhere.
* For any continuous positive ratio $k$, a compact connected family on $d\ge0$ with $C=kA$ and $A>0$ meets both the initial row and $d=0$.
* For **each** of the two genuine third contacts, a compact connected family retains that contact from the initial row to $d=0$. The other corner stays strictly inside. Connectedness does not imply path connectedness.

For the last assertion, suppose the required contact set has no such connecting component. Compact separation provides a continuous $f$ in $[0,1]$, zero on the starting edge, one on that contact set at level zero, and binary throughout the contact set. Replace $d$ by $d-f(|d|+1)$. The edge inequalities persist. The horizontal crossing argument for this modified level forces that same contact on the new level zero. There $f=0$ would give an old level-zero contact with $f=1$, and $f=1$ would make the modified level negative. This also proves persistence for any closed condition meeting every connected crossing of the two axes in the nonnegative region.

## Two exact tests

**The eleven-vertex polygon.** The [original example](../tests/test_support_kite.py) has no square through the origin. A connected family has $B=0$, $Q=(20,0)$, $U=(5+5|t|/4,-10+t)$, $P=U+(0,20)$ for $-4\le t\le4$. Both diagonals have length 20. Its midpoint difference is $(-5+5|t|/4,t)$ of minimum norm $20/\sqrt{41}$. For every continuous finite slope request $\ell(t)$, the quantity $t-\ell(t)(5-5|t|/4)$ has opposite endpoint signs. These direction tests can all succeed while the midpoint difference stays away from zero.

The [new exact tests](../tests/test_support_escape.py) check the winding on the arc of edges 1–4. The only positive imaginary crossing uses edges 3 and 7. Moving the anchor along edge 0 toward the unique minimum requires the endpoint record argument. At every noncollapsed horizontal first-corner contact on that entire product the other corner is exterior, so the lower alternative forces a square. Of the 484 systems for edges of $U,P,Q$, exactly one genuine solution has $d\ge0$. Its points $B,U,Q,P$ are
$$
 \frac1{325}\big((40,-96),(3030,-2126),(5060,864),(2070,2894)\big).
$$
Their common diagonal midpoint is $(2550,384)/325$ and side squared is $104488/845$. The tests also exhibit a different square on the upward motion.

**The hexagon.** Use vertices
$$
 (0,0),\ (2,-16),\ (14,-13),\ (3,-8),\ (14,-1),\ (10,14)
$$
in this order. Edge $i$ runs from vertex $i$ to its successor, starting at zero. Use edges 2 and 3 for $J$. The lower motion is edge 0. There is one contributing initial crossing of the positive imaginary ray, at fraction $41/104$ on edge 3 with $P$ at fraction $99/208$ on edge 5. All 72 choices of edges for $U,P,Q$ exclude a square on that product, even without the sign restriction on $d$.

On horizontal bases $B=(-y/8,y)$, a boundary hit of $Q$ at fraction $3/373$ on edge 2 of $U$ is followed by a boundary hit of $P$ at fraction $74/201$ on edge 3 of $U$. Both predicted corners are inside between these hits. This refutes the inference that the two third-contact families must intersect on this product.

Move instead from vertex 0 to vertex 5. The separation in height is at least one. Every mark of $J$ is rightmost at its height, so the upper theorem applies. A square occurs with $B$ at fraction $9071/9304$ along edge 5 and $U$ at fraction $7999/18608$ on edge 3. The [hexagon tests](../tests/test_horizontal_hexagon.py) use exact rational arithmetic on the whole edges.

## Open problem

A general support gap can have long horizontal returns, or the complementary path to the top can dip back into the heights of the recessed arc. The lower motion can fail even when the upper motion succeeds. Neither example is a counterexample to the square peg conjecture. To complete this route, use the global absence of squares to exclude the remaining motions together, or force zero total overhang on a family whose base stays positive. The arguments supplied here do not establish either assertion.
