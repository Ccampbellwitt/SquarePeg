# Simultaneous returns at the depth of a square contact

Use the [marked exterior barrier](2026-12-16-c4-exterior-barrier.md)
for the same hypothetical square-free embedded circle Γ. The
[Lean construction](../SquarePeg/ExteriorBarrier.lean) takes as
input a continuous defining function with compact nonnegative
region and the absence of a real lift of the signed side test
on a parameter half-turn. For signed distance the latter follows
from the [paper winding result](2026-12-16-c4-support-winding.md).

Normalize Q to zero and the outward normal to one. Use signed
ordinate y=σ Im with σ the sign of the quarter-turn. Let x=−Re.
The support strip is 0≤x≤W. On the same compact connected set
K of marked pairs (P,u) we have

    P=(−p,t),      C=J(u)=(c,t+p+b),
    B=(b,t−p−c),   M=(c+p+b,t+b−c),
    p,b≥0,         c≥δ>0,          c+p+b≤W.

The actual marks are Q,C,B,M. Here B=P+σi(C−P) and
M=C+σi(C−P) in the original complex convention. P is uniformly
exterior and the side length is bounded below. The boundary
values u=0,1 force c=W and hence p=0. Two members of K have
p=0 with t of opposite signs. The marks C range in the closed
gap J. No surjectivity onto J is assumed.

## A connected set for every prescribed height

Let T be a compact connected metric space and F any continuous
real function of a control in T, the marked pair and two additional
points X,Z in the plane. There is one compact connected set
projecting onto T on which all of the following hold simultaneously.

* (P,u) belongs to K, p>0 and 0<u<1.
* The additional points lie on opposite complementary branches
  from Q to the ends of J. Both belong to Γ and
  x(X)=x(Z)=c, with y(Z)<y(C)<y(X).
* The line from P through Q meets the depth c at ordinate F.
  Equivalently p F+t c=0.

[Barrier.track](../SquarePeg/DepthTrack.lean) states the
projection, memberships, inequalities and determinant identity
using ordinary imaginary coordinates. Take q=σ and use σ F for
the imaginary part. The proof uses the two actual branches
given by [Frame.branches](../SquarePeg/SupportBranches.lean).
The final Lean statement retains the range memberships and
the two strict signs. It does not record branch parameters.

For instance take T=[0,1] and F=(1−s)y(Z)+s y(X). The line
meets the moving segment XZ at every interpolation fraction on
one connected incidence. It also passes through C somewhere on
that incidence since F−y(C) changes sign. This conclusion
allows the marked pair to vary.

## Why the signs can be chosen together

1. The two complementary arcs from Q meet only at Q. A return
   of the upper branch to x=W below the lower endpoint would
   force an intersection. Apply the half-plane crossing lemma
   to the tail of that branch and the other branch in reverse.
   Equality would already be a forbidden intersection. The
   [strip order proof](../SquarePeg/BranchOrder.lean) and its
   reflection give both strict signs at the support. Compactness
   gives a [reference parameter](../SquarePeg/ChosenBranch.lean)
   just inside the opposite end of the gap where all matches on
   a specified branch have the desired sign.
2. First take gap parameters in a compact subinterval of (0,1)
   containing the reference and strictly surrounding the range
   of the desired indices. On the selected branch the depth
   passes from 0 to W. A connected set of equal-depth matches
   covers the subinterval by [scalar crossing](../SquarePeg/RootProjection.lean).
   The ordinate difference never vanishes by injectivity.
   Its sign is fixed by the reference. A second scalar crossing
   matches the index on this connected set to the moving index
   over the whole base. This is [height_match](../SquarePeg/HeightMatch.lean).
   Apply the same construction with reversed sign over the new
   connected base. The resulting two matches project together
   onto the original base.
3. To allow gap endpoints, temporarily replace u by a
   [clamped index](../SquarePeg/HeightClip.lean). For each member
   and proposed index v form the closed condition that the
   determinant p F+t x(J(v)) can vanish for some control and
   some branch parameters. This projection is closed by
   compactness. At an original endpoint p=0 and t≠0, so the
   condition fails. Consequently the clamp can be chosen so
   that every determinant zero at a clamped index already has
   v=u. In particular the two matches from step 2 are genuine
   at every selected collinearity.
4. On the connected set of pairs from step 2 the determinant
   has opposite strict signs above the two tangents, uniformly
   in the control. Apply scalar crossing once more. This gives
   [height_track](../SquarePeg/HeightReturn.lean). At a zero
   one has p>0 since P≠Q and c>0. Neither continuous
   single-valued selections nor finitely many returns were used.

## Five distinct curve points

In [Barrier.five](../SquarePeg/EqualDepth.lean) choose F=y(X).
Then Q lies strictly between P and X. The relation p y(X)=−tc
and y(X)>t+p+b give

    t < −p(p+b)/(p+c) < 0.

Now y(B)<0 and x(M)>c, x(M)>b. Also y(B)<y(C)<y(X).
These give [pairwise distinctness](../SquarePeg/FiveMarks.lean)
of Q,X,C,B,M. We retain the other return Z at this very member.
The proof allows Z=B. The point X is on the line through the
missing corner, strictly beyond the anchor. Thus X cannot be
substituted for P in the square with C,B,M.

The [open set of actual pairs](2026-12-16-c4-exterior-joint.md)
and [four ordered returns](2026-12-16-c4-depth-layers.md)
use an odd degree input and continue across configurations in
which C can also be exterior. They are paper arguments. They
do not identify an inside and an outside completion on a
connected set of genuine triples. C4 and ROOT remain open.
