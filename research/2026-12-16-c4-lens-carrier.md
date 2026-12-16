# Carrying an ordered lens mark to the exchange locus

**Paper result under square exclusion.** Fix any exact exchange
carrier K of length e on the positive Jordan curve. Use the normalized
triangle Q=0,C=1,B=i, with missing corner A*=1+i and physical leg
L=|CQ|. Use the lens, real scan F and four-point elegance convention
of the lens proof. For this selection there is **no extra X on CA***.
The moving arc begins at C.

## 1. A mark on the circular side

For every sufficiently small δ>0 there is a compact connected
family with L≥δ, with positive order Q,C,Y,S,B allowing Y=S,
such that

    (C,Y)∈K,     |CS|=L,     |BS|<L.

Here S is an elegant mark on the open circular side F=1 of
the lens. The family meets L=δ and Y=S. At every merger,

    (C,S)∈K,     L=e.

On the same connected family, after taking a connected cover,
one can keep two earlier elegant marks Z,W in positive order
Q,C,Z,W,S,B with

    F(Z)=−1,    F(W)=0,    |BZ|=L,    |CZ|<L,
    |BW|=|CW|<L.

In particular a **single terminal triangle at L=e** has a prescribed
carrier chord CS and three more equal lengths ZB,BQ,QC. In this
geometric chain Z,B,Q,C,S the directed parameter gaps sum to one
period plus the gap Z to S. The two length-e chords ZB and CS
have interlacing parameter endpoints. We have only required CS
to belong to K. The contact Y=S leaves six distinct points
Q,C,Z,W,S,B.

At each fixed parent there is also a proper elegant lens crosscut
from a Z through a W to a point S′ on the other circular side,
where S′ may precede S or equal S. It is entirely on the positive
prefix C to S. In particular one can sweep **all** interior levels
of the lens on a single triangle at L=e while CS remains in K.
This gives an arc of further marks on that triangle, without
requiring an arc of distinct parent triangles.

Two caveats are relevant. The continuation need not stay in
L≤e. The parameter of Y is constrained only to lie in (C,S]
along the positive arc, independently of Z,W. It may pass
either of these marks before the merger. At L≤e such a
collision with Z or W is impossible by |CY|=e. The argument
does not identify this family with the earlier one retaining
an edge mark X.

## 2. A clopen prefix count

Use an eligible marked point M on the positive C-to-B arc
at level r with −1<r≤1. For any fixed t strictly between
−1 and r let k(M) be the signed scalar degree on the **positive
prefix C to M** at the level F=t, retaining eligible contacts
in the open lens. This integer is independent of t in this
range. The starting endpoint C is outside the lens and the
last endpoint has F=r. No path to the lower threshold meets
the boundary values ±1. More precisely vary t over any compact
subinterval of (−1,r) and use the same lens isolation as in
the scalar scan. The prefix stays off Q and A*. Eligibility
is clopen near all hits. Therefore k is locally constant on
the marked roots, including when r varies near 1 and including
the merger with Y. At r=1 we may take t=0.

For a compact connected family with k(M)=1, the ordered
fiber calculation of the lens proof applies to **any**
finite list of levels in (−1,r) on C to M. The only change
is a possible last eligible interval ending at M. Its final
value r lies above all tested levels, so its affine replacement
has the same ordered count as if its final value were +1.
The generating function of the ordered degrees is again
(1−z)^(−1). Thus there are compact connected ordered covers
with all the desired levels. Include the initial level −1 by
a Hausdorff limit. In particular for r=1 this gives Z,W.
In that case the endpoint M itself is on the boundary and
the sum of oriented interval crossings is +1. A single
ascending interval gives the proper crosscut stated in §1.
As before, the ordered covers need not select all their
points on one confined subarc continuously over the family.

## 3. Transport to the merger

Use the continuous carrier equation f(C,Y) of the carrier
calculation, negative near gap zero and positive near gap
one. Take Q,C,M,B in strict cyclic order with Y independently
on the positive arc (C,M]. In this five-dimensional chamber
use the four real equations

    B−Q−i(C−Q)=0,       F(M)−r=0,       f(C,Y)=0,

where the lens expression uses normalized coordinates. Retain
eligible M with k(M)=1. This is a clopen restriction on roots.
Near the closed lens away from Q,A* use the open chart
u+v>0 of the lens formula F=(v−u)/(u+v). For r=1 the
level equation in this chart is u=0, v>0, precisely the
required open circular side. Thus it is an ordinary equation
in an open neighborhood even at r=1.

For L≥δ all roots are compact, allowing the merger Y=M.
Indeed Q,C,B stay distinct. The point M stays in the closed
lens and away from C,B. A limit M=Q would shrink a parameter
arc containing either C or B, and M=A* is excluded by square
exclusion. Hence the denominator of F stays positive. Y misses
C by |CY|=e and can meet no other mark except M by its order.
The same protections apply for r in compact subintervals of
(−1,1]. The merger requires L≥e because |CM|≤L. For r<1
it requires L>e.

At the face L=δ take δ sufficiently small. First project to
the genuine parent Q,C,B at that leg. On its fiber, the scalar
Y degree on C to M of f(C,Y) is one modulo two if the forward
gap C to M is long and zero otherwise. Indeed C,M are close,
so the gap is in one of the two end collars, and the endpoint
values of f give this degree. No zeros of f are counted at
the ends. This is a degree calculation on the fixed fiber,
even for nonisolated carrier contacts.

It remains to compute the M degree with this long-gap weight
and k(M)=1. Only parents with C to B long can contribute. Take
the far cut of the six-families argument. All eligible lens
hits on this arc are either on its C-half or on its B-half,
since every point of the lens is within L of C and within L
of B. Only the B-half has long CM gap. Let q,p be the signed
eligible degrees at level zero of the C-half and B-half,
respectively, both traversed in the positive direction.
For an elegant parent the signed arm bounds in six-families
give

    p,q∈{0,1},      p+q≤1.

An ineligible triangle cannot acquire an eligible fourth mark.

For clarity, first take r<1. On the B-half the eligible open
lens intervals meeting level r or a chosen lower level t
are finite in number, since the union of these two compact
hit sets is covered by their intervals. Keep also the finitely
many intervals meeting zero if necessary. All other intervals
contribute zero to the totals in question. Let N denote the
running signed level-t count before one of these intervals,
including the C-half contribution q. Write N′ for its value
after the interval. At **every** r hit in that interval the
prefix count k is

    N + [the initial boundary value is −1].

This follows from scalar degree at t on the partial interval
ending at the hit, since r>t. It holds even if r is attained
on a nontrivial subinterval. The signed r degree of the whole
interval is N′−N. Hence its weighted contribution keeping k=1
is

    [N′≥1] − [N≥1].

For an ascending or descending interval this follows by
substituting N′=N+1 or N−1, and for equal boundary values
both sides are zero. Telescoping gives

    [q+p≥1] − [q≥1] = p.

The same selected degree holds at r=1 by compact continuation
in the open chart above, using a common lower level t near
this endpoint. No transversality on the circular arc is needed.

Thus the mod-two degree on the L=δ face is the parent degree
weighted by the B-half indicator p. The two projections use
the compact fiber product calculation from the elegant slit,
first eliminating Y and then M, with clopen labels and local
isolators on the protected cut. The weighted count is exactly
the CW-in count of six-families, which is odd. This identifies
the count at a small cut only.

The relative boundary formula on L≥δ now yields odd merger
degree with k=1. As in the carrier-order argument one may
use a nonnegative slack variable for L−δ, and the gap Y
to M for the other face. They are disjoint. Compact clopen
separation would give a piece with odd lower degree and
empty merger if no component joined the two. This proves
the claimed continuation, including all the earlier marks
from §2.

## 4. Changing the prescribed rank

For every compact interval [r₀,1] with r₀>−1 the **merger**
equations with k=1 have odd degree for each r. Consequently
a compact connected set of mergers covers the interval,
by the same clopen degree argument. One may include r=−1
by Hausdorff limits, dropping the prefix index at that
endpoint. All geometric marks stay distinct there by the
same compact protections, since |CM|=e.

This gives different scale information from the fixed
terminal crosscut. Along this sweep it is M itself that
has (C,M) in K. At every strict interior rank one has
|CM|<L, hence L>e. Even at r=−1 the same strict inequality
holds. Thus varying the rank of the carrier endpoint in
this construction cannot be a sweep at constant L=e.
At r=0 it gives |BM|=|CM|=e, without establishing carrier
membership for BM. At r=1 the carrier is on CS and the
extra marks of §1 can vary at constant leg.

## 5. Retaining the other side of the mark

We can keep signed degree **+1 on the full C-to-B arc** in all
these selections. This degree uses the eligible lens test at level
zero. It is locally constant on the positive-leg parents, since C
and B miss the lens and Q,A* miss the tested arc. Impose the
restriction before the count in §3. At the tiny cut it removes only
parents of zero weighted contribution. Indeed a nonzero contribution
requires p=1, q=0, with full degree p+q=1. This argument does not
assign the full degree by inspecting a single M.

For −1<r<1 the signed prefix count at any level strictly **above**
r equals k(M)−1. To see this, separate the last open eligible
lens interval ending at M from the earlier complete intervals.
The complete intervals give the same count at either level by
their endpoint signs. On the last interval the final point M
is above a lower test and below an upper one, giving a difference
of one. Only finitely many intervals meet either fixed test.
Hence the selected prefix has count zero at the upper levels.
This is also a clopen way to continue the selection through r=−1.
Fix one interior test level above r on a neighborhood of that
endpoint. Its prefix count remains zero by compact continuation
and determines the same restriction whenever r>−1. Thus the
merger degree is odd at −1 even **with** this extra restriction.
There is no need for a lower test at −1.

Subtract from the full degree. The positive suffix M to B has
degree +1 at each level strictly above r. The ordered calculation
on this suffix works just as in §2, with the possible first
interval starting below all its tests. Consequently, over a
compact connected set of mergers on a closed rank interval, one
can retain ordered lists of marks at fixed ranks strictly below
the interval and strictly above it, on the respective sides of M.
Take successive connected covers. Levels −1 and 1, when strictly
separated from M, follow by compact limits. At the single rank
−1 there is even a proper crosscut in the suffix by the ascending
interval argument. We do not glue these choices through a collision
of a prescribed test rank with the moving rank.

**Dependencies.** The [ordered lens count](2026-12-16-c4-lens.md),
the [six small-leg counts](2026-12-16-c4-six-families.md) and
the [carrier boundary argument](2026-12-16-c4-carrier-order.md)
are used on paper. The real sweep is parameterized by level and
controls the same genuine contact M with (C,M) in K throughout.
It does not force the missing vertex onto Γ.
