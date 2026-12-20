# Both radial orders on one connected family

## The verified implication

Use the [neutral parent hypotheses](2026-12-19-c4-track-proof.md),
including the two real long-gap limits, and bound c on each fixed
positive b+1−c slice. Rename the two real limits x and y. The
[calibrated angles](../SquarePeg/JumpParam.lean), continuity and
injectivity modulo one, and square exclusion concern one curve.
The existence of the required parents remains open.

For this application, use the [projection](../SquarePeg/RunNeutral.lean)
of those parents. In fact [Projected.whole](../SquarePeg/RunWhole.lean)
only needs one preconnected projected set with the hypotheses of
[the radial argument](2026-12-19-c4-radial-proof.md) supplying **both**
limit sequences. In the new pair coordinates write

    a<b<a+1,     A=γ(a),    B=γ(b),
    G=A+(1+i)(B−A)/2,       H=A+(1−i)(B−A)/2.

In the input G is exterior and H actual. The predictions change
roles on the resulting families.

[Theorem two_orders](../SquarePeg/RunJoint.lean) gives L>0 depending
only on the calibrated data. For each sufficiently small σ>0 it gives
one connected union K of increasing compact connected sets in the
full strip with the following properties.

* At every pair of K, G is actual and H has one fixed strict sign.
  Write m=a+gap(A,G)=b+s for the actual lifted mark. Throughout K,
  b<m<a+1. All three actual opposite-arc indices vanish. In turns,

      χ(A,G)−χ(A,B) = 1/8,
      χ(B,A)−χ(B,G) = 1/8,
      χ(G,B)−χ(G,A) = 1/4.

* The span s takes every value in (0,1). At s=1/2 there is a pair
  with |B−A|≥L. The actual G mark m takes every value in
  (max(x,y),min(x,y)+1). For x=y this covers every mark other
  than the tip. These conclusions follow from [visits](../SquarePeg/RunMarks.lean)
  on the same K. Each comparison can use its own compact connected
  subset of K through both extremes and the protected half span.
* For **every** sufficiently small d>0 the following two rows
  occur in K with b−a<σ. They may be different triangles.

| Order | Mark | Center | Exact maximum distance from the center |
| --- | --- | --- | --- |
| earlier, s>3/4 | γ(g)=G, g<a<b | B | d over [g,b] |
| later, s<1/4 | γ(t)=G, a<b<t | A | d over [a,t] |

In the first row one can move at most one of g,a arbitrarily little,
keeping order and the full maximum d, and make the distance at the
second mark strictly greater than √2 times that at the first. In
the second row do the same for b,t, making the distance at the first
strictly greater than √2 times that at the second. The actual
triangles give equality. The nearby marks need not form triangles.
See [the two scale statements](../SquarePeg/RunReturn.lean).
Take the smaller of the two cutoffs to use the same d.

## How both counts reach the same union

1. Use [the fixed positive cuts](../SquarePeg/RunParents.lean)
   to obtain p and q in the short strip, with G exterior, in open
   exterior components approaching (x,x) and (y,y). The readings
   −χ(G,A)+χ(B,A)+1/8 are above and below 1/2 respectively.
   The input connects p and q in G exterior in the full strip.
   This last connection is the extra information beyond two
   separate projected sets.
2. On the short strip use the earlier jump j of the radial argument.
   On **all** G contacts in the full strip use the characteristic
   function J of the class with −ψ(A,G)+χ(A,B)+1/8=0 and s>0.
   It is [relatively clopen](../SquarePeg/RunClass.lean). On short
   contacts nonzero j means j=J=1 and s>3/4. Nonzero j−J means
   j=0, J=1 and 0<s<1/4. The [complement calculation](../SquarePeg/RunLate.lean)
   also handles contacts outside the chosen class.
3. In a sufficiently large compact convex window in the full strip,
   test a clopen subset of its G zeros by pulling it back to any
   included short window containing p and q. The resulting index
   for j is independent of the smaller window by
   [compatibility](../SquarePeg/RunTransfer.lean). Subtracting the
   count for J leaves it unchanged on **every** such clopen. Indeed
   the full window includes a compact exterior connection, so its J
   count vanishes even after localization. This is the content of
   [Window.translate](../SquarePeg/RunDifference.lean).
4. The total for j is nonzero. Take [nested supported components](../SquarePeg/RunGlobal.lean)
   for the transferred count on a full exhaustion. Each such component
   receives an entire supported component from each included short
   comparison window for each of the two counts. This follows by
   lifting support along the inclusion, with a possibly different
   preimage for each count. The union of the full components gives
   the connected K above. The label J=1 and the sign of H persist
   by connectedness and square exclusion.
5. For the earlier count use the exact level proof on each sufficiently
   large short window. For the later count use the same theorem
   [after reversing](../SquarePeg/RunReverse.lean) the pair to
   (−b,−a) and the parametrization to γ(−t). The prediction at the
   original pair stays fixed. The comparison weights, marks and
   full running maximum transform with the reversal. This step
   requires no new orientation assumption on the angular charts.
6. [Every compact connected comparison](../SquarePeg/RunMeets.lean)
   joining the two exterior components in the short strip meets both
   orders in K. On the straight comparisons sufficiently near the
   diagonal the two spans tend uniformly to opposite ends of (0,1).
   One full compact stage contains both hits and hence gives the
   [sweep](../SquarePeg/RunSweep.lean). K itself can leave the short
   strip.

## Two persistent short branches

A stronger [component statement](../SquarePeg/RunLinked.lean) holds.
In a single connected component F of genuine G contacts containing K,
one can choose two connected increasing unions entirely within the
short strip. One has only the earlier order and the other only the
later order. Each works for every sufficiently small radius in its
row and meets every compact comparison from p to q. Given one such
comparison S in advance, each union can be chosen to meet the closure
of K on S. F is fixed before choosing S.

Here is the compactness issue. At each stage choose a supported short
component inside K. [Descend](../SquarePeg/RunAncestry.lean) through
the smaller short windows using compatibility and saturated support.
This gives a point on S in K supported at every preceding stage.
Intersect the corresponding decreasing compact conditions on
S∩closure(K). A limit point is now supported through **all** stages.
Its [nested local components](../SquarePeg/RunBranches.lean) give
the branch. Adjoining this branch to K preserves connectedness
because it meets the closure at a genuine point. Repeat for the
other count. The argument gives neither a compact connected
exhaustion of the enlarged F nor connectedness of K in the short
strip.

## Why the actual indices vanish

In fact [one end suffices](../SquarePeg/RunZero.lean). On any connected
G family with J=1 and s arbitrarily close to 1, the continuous integer

    N = ψ(B,G)−χ(B,A)+1/8

is constant. Swap gives χ(G,B)−χ(G,A)=1/4+N and
χ(B,A)−χ(B,G)=1/8−N. For N≠0 both absolute changes exceed 1/2.
Then [the hull criterion](../SquarePeg/OuterTurns.lean) at both
ends of the arc m<a+1<b+1 forces a nondegenerate
real [interval common to every](../SquarePeg/OuterGap.lean) [m,b+1]. But its length 1−s can tend
to zero. Hence N=0, giving the displayed equalities also on F.

Even for the [local family](../SquarePeg/RunLocalZero.lean)
from **separate** projected sets, s>3/4 and d arbitrarily small
give this limit by the uniform angular collar. The same vanishing
therefore holds. Global transfer in the argument above still needs
a suitable connection.

## Open implication

Two orders on a common connected family do not give opposite strict
signs of its missing H. A matching second endpoint, a genuine
sign change away from collapse, or a contradiction using the same
curve at these radii is still needed. Neither the gain above √2 nor
the local chord length as a fraction of d has a positive uniform
lower bound in this argument. Hollow concentration and uncontrolled
radial returns remain possible. C4 and ROOT are open.
