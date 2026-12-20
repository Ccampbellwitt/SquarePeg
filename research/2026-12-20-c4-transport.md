# Opposite signs at a common acute endpoint

[Lean statement](../SquarePeg/TransportSigned.lean) ·
[Return barrier](../SquarePeg/TransportRetreat.lean) ·
[Conditional lens argument](2026-12-20-c4-lens.md)

## The precise alternative

Use a single [unit encounter](2026-12-20-c4-reflected.md).
Normalize by a direct similarity. Write d for the **earlier**
lift of the common vertex, one less than the last coordinate
of the triples in the [joined argument](2026-12-20-c4-joined.md).
The same real shift is applied to the last coordinate everywhere.

    d < b < r < c < s < d+1
    D=Γ(d)=0, B=Γ(b)=1, R=Γ(r), C=Γ(c)=i, S=Γ(s)=iR
    |R|=1, P=1+i, P′=(1+i)R.

Assume [UnitPair](../SquarePeg/TransportUnit.lean). Its inputs are

* a [Reading](../SquarePeg/MirrorReading.lean) of the actual
  traversal, avoiding P,P′ and carrying the periodic real lift φ
  of arg((Z−P)/(Z−P′)) in turns, with n=φ(r)−φ(c) nonzero,
* [two compatible charts](../SquarePeg/JumpChart.lean) with signed
  test ρ, zero exactly on Γ, positive on the interior in the Jordan
  application, and [parameter calibration](../SquarePeg/JumpParam.lean),
* one [preconnected set](../SquarePeg/TransportParents.lean) of
  triples (x,y,h), h<x<y<h+1, containing (b,c,d),(r,s,d), with

      Γ(y)−Γ(h) = i(Γ(x)−Γ(h)),    ρ(Γ(x)+Γ(y)−Γ(h)) > 0.

Assume global exclusion of a centered square on the curve.
For the opposite signs alone also assume **NoExtra**. On open B→R,
iX is never actual, and on open C→S, −iX is never actual.
Quarter pairs elsewhere are allowed. [TransportJoint](../SquarePeg/TransportJoint.lean)
gives the alternative without this condition, allowing arbitrary
fixed strict missing signs.

For j=±1 the child test is on the chord from A=Γ(h) to X=Γ(x),
h<x<h+1. Its other vertices are

    Y=A+(1+ji)(X−A),    H=A+ji(X−A).

On a genuine child Y=Γ(y) with h<y<h+1. The diagonal is AY.
On the two bottom edges take h=d and let x go from b to r
for +, from c to s for −. Denote the respective paths of Y
by W₊ and W₋, both from P to P′. Write τ(Z)=iR conjugate(Z).

At least one of the following conclusions holds.

1. **Matched acute endpoints.** There is a closed interval I
   in (d,d+1) with r or c in its interior. For each j there is
   a compact connected family Kⱼ of genuine children in the
   strip. It has fixed order of x and y and a positive lower
   bound for |X−A|. Two contacts of this family with the open
   bottom edge have y strictly below and above I. Throughout
   one family H is strictly inside and throughout the other H
   is strictly outside.

   One compact connected subset of K₊ × K₋ consists of pairs
   with **exactly equal y** and covers I. On that set h₊ and h₋
   have a fixed strict order. The two points Γ(h₊), Γ(h₋)
   have a common positive lower bound on their distance.
2. **Short returns.** A compact connected set inside the closed
   unit disk, avoiding D, meets every path in the disk from D
   to C. Every point Z of this set is on W₊, W₋ or one of their
   τ images. Its witness X is on the corresponding open arc
   and |X|=|Z|/√2. The obstruction can be a point at C if C
   belongs to one of the four traces.

More specifically, a connected set from D to C disjoint from
all four traces gives 1 directly. For instance this holds if
both closed arcs have |X|>1/√2 throughout. One deep return
by itself need not block the construction. These bounds are in
units of DB. The positive floors are for the particular
compact families and can depend on the encounter.

## Computing the signed count

The following proof is formalized. Write ψ for the interior
chart with actual first argument, χ for the exterior chart
with actual second argument. They agree for distinct actual
marks. Both exponentiate to the direction of the second minus
the first, divided by the phase of the first. For a bottom
path W avoiding D and Γ(z), d<z<d+1, define

    N(z) = Δ arg(W−Γ(z)) + ψ(Γ(z),P) − ψ(Γ(z),P′).

Here and below increments use turns. Subtract N(d).
Take a continuous lift l of arg((W−Γ(z))/(W−D)).
On the closed inside and outside sets respectively the functions

    ψ(Γ(z),W) − ψ(D,W) + z−d − l
    χ(W,Γ(z)) − χ(W,D) − l

are [continuous integer potentials](../SquarePeg/TransportPotential.lean).
Their difference at an actual hit Γ(y) is 1 for y<z and 0
for y>z, by the [gap identity](../SquarePeg/TransportGap.lean).
The initial minus final interior potential is N(z)−N(d).
This is the signed count for **−ρ(W)** restricted to y<z,
positive for inside to outside. Switching to ρ negates it.

Both parents project to one preconnected positive set in
each strip. In the + case use the pair (h,x), in the − case
(x,h+1). The positive open set has a path joining the endpoints.
Close the bottom edge by this path and fill in the convex strip.
If the count is nonzero, [one connected part](../SquarePeg/TransportCarry.lean)
of the compact zero set meets both types of bottom hits.
Indeed if the two compact parts were in separate components
pairwise, compact separation would extend the bottom jump
as a continuous integer on all zeros. The [disk lemma](../SquarePeg/TransportDisk.lean)
then makes the count zero. This handles arbitrary tangencies
and infinite or connected sets of contacts.

## Choosing a common cut despite radial returns

Adjoin to the clear set from D to C its reflection. They share D.
On the union the increments about an observer Z and about τ(Z)
for either W are equal. Indeed their exponentials agree since
τ exchanges P and P′ and reverses orientation. The increment
difference is continuous, integral and antisymmetric. It vanishes
by connectedness and the involution. The difference of increments
for the two W paths is constant there by their common endpoints.
See [TransportWindows](../SquarePeg/TransportWindows.lean).

Now [compare the real lifts](../SquarePeg/TransportAngle.lean).
For either W the value N(r)−N(c) equals

    n + Δ arg(W−R) − Δ arg(W−C) = n.

For both r and c the differences relative to d agree across
the two paths. Thus the [same cut](../SquarePeg/TransportShared.lean)
works for both. Compact separation keeps a closed neighborhood
of it free of both bottom traces in the y coordinate. The
two connected parts obtained above each span the neighborhood
with strict bracketing, since the [absolute reading](../SquarePeg/TransportBase.lean)
y=h+gap(A,Y) is continuous on genuine children.

If no such clear set exists, use [signed distance](../SquarePeg/TransportSeparator.lean)
to the component of the complement containing D and to its
complement. Every path in the closed disk from D to C meets
the zero set, contained in the four traces. Vary the path
through the convex space of paths in that disk. The
[common separator](../SquarePeg/TransportObstruction.lean)
gives a single compact connected part meeting them all.
The four endpoint norms are √2, so each witness of a small
return lies strictly within its own arc.

## Comparing the actual missing signs

Run X from B to R and T from S to C. Put U=iX and V=−iT.
By NoExtra the signs of U,V are strict and constant on the
open interval. At the ends (U,V)=(C,R),(S,B). The vectors

    U−T,    V−X = i(U−T)

never vanish. Thus any two continuous readings of their
directions, each up to a fixed factor, have the same change.

If both rotated points are inside, the readings are
ψ(T,U)+t and ψ(X,V)+x with t,x the real parameters of T,X.
Using ψ=χ at the ends and
χ(A,B)−χ(B,A)+1/2=gap(A,B), their changes are −1/2 and +1/2.
This [excludes two interior signs](../SquarePeg/TransportReverse.lean).
For two exterior signs use instead

    χ(U,T) − χ(U,D) + χ(D,X)
    χ(V,X) − χ(V,D) + χ(D,T).

These [measure the directions](../SquarePeg/TransportMeasure.lean)
up to constants since U and V are fixed rotations of X and T.
Subtract the second change from the first. The pair gaps
on CS and BR contribute s−c−1/2 and r−b−1/2 with negative
sign, and the four D gaps contribute (s−c)+(r−b). The result
is 1, [again impossible](../SquarePeg/TransportExterior.lean).
Hence the signs are opposite. The identity at just one bottom
contact per family and the strict fixed sign on the family
[propagate the result](../SquarePeg/TransportCompanions.lean).

## Matching without a continuous selection

Restrict the first connected family to a continuum crossing
the chosen interval with readings in it. In the product with
the second family, subtract the two readings. The second
family has witnesses below and above every first reading.
The [continuum projection theorem](../SquarePeg/TransportOverlap.lean)
gives a compact connected part of equality projecting onto
that first continuum. This proves [matching](../SquarePeg/TransportPairs.lean)
for one whole interval. A common second endpoint forces the
[complementary right vertices](../SquarePeg/TransportDiagonal.lean)
of the same nondegenerate diagonal. Consequently square
exclusion gives strict [order and separation](../SquarePeg/TransportOrder.lean).

## Scope and review

Euclid proposed the count on a clopen part of the disk and
the two transports to a common old mark with straight closing
segments. Connector reviewed the construction and Euclid
responded. The proof above uses the real phase comparison,
which also applies without a clear straight segment. The
lead supplied the extension to a connected return barrier,
the paired continuum and the two direction arguments. Cusp
and Connector developed the related [lens](2026-12-20-c4-lens.md)
and [three-slot](2026-12-20-c4-quarter.md) tests. Degree,
Euclid and Turn checked the geometric proposals and the
possibility of nested contact orders. Scale and Cusp separately
studied short tails with uncontrolled radial returns.

Realizing the hypotheses on a square-free curve remains a
paper step. An additional quarter pair may have different
labels. A common acute mark alone gives no equality of the
other endpoints, even with the opposite missing signs.
The next question is whether the joined parent forces a
crossing of the two projections (h,y) on a common side of
h=d. No compactness here prevents the original leg from
tending to zero. C4 and ROOT remain open.
