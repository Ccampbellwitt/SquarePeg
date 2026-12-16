# Nested diameter disks on one family of perpendicular chords

**Lean result.** Fix a Jordan curve and normalize a diameter to
0 and 1 by a direct similarity. Let P and R be the two arcs from
0 to 1. For each q with |q|<1 put b=√(1−q²). There is a compact
connected nonempty family W of pairs of directed chords A,D of
the curve with all these properties.

* Both chords have one endpoint on each arc. Write L for length,
  m for midpoint. Their unit directions satisfy d(D)=i d(A).
* One constant c>0 works on W. We have c≤L(A)≤L(D), and every
  endpoint of A is at distance at least c/2 from both ends of D.
* Both chords lie on the same cut
  2 Re m−1=q(L−1). In every pair the closed disk with diameter A
  lies in the closed disk with diameter D.
* Every t in the **closed** interval [−b,b] occurs in W with

      2(m(D)−m(A)) = (q+it)(L(D)−L(A)).

  Either W consists of square configurations or L(A)<L(D) everywhere.
  The first alternative can be represented by a singleton.

In particular q=t=0 gives four genuine points on the original
curve of the form Z±V, Z±riV, where V≠0 and r≥1. This is a
rhombus in geometric order. No assertion about their parameter
order is needed. Its diagonals agree in length precisely when
r=1. In the [ordered kite theorem](2026-12-16-c4-perpendicular-carrier.md)
the lengths already agree and the midpoints may differ. These
two conclusions use different families. Identifying their
configurations remains open.

## 1. The cut reaches both diameter chords

Write A=(P(u),R(v)), L=|R(v)−P(u)|. On the square of parameters set

    F(u,v) = Re(P(u)+R(v))−1−q(L−1).

At u=0 or v=0 the projection of the other endpoint is at most L.
At u=1 or v=1 the corresponding projection is at least 1−L.
Since L≤1, these give F≤0 and F≥0 respectively. At the two
same-end corners the signs are strict by |q|<1. There is no
other place for a zero chord, by injectivity. No projections
or radial distances along the arms need to be monotone.

On each line u−v=s, −1≤s≤1, sweep from its lower to its upper
endpoint, using a constant path at s=±1. The weak-sign
[connected root theorem](../SquarePeg/RootProjection.lean)
gives a compact connected family of zeros meeting both extreme
slices, each of which is a single mixed corner. Map to directed
chords and adjoin their reversals. These two images meet at both
diameter orientations, giving one compact connected invariant
set K. All lengths on K are bounded below by its positive minimum c.

The [arc construction](../SquarePeg/DiameterArcs.lean) and
[cut proof](../SquarePeg/DiameterCut.lean) start from the actual
injection of the circle. The same [rectangle argument](../SquarePeg/DiameterTilt.lean)
also applies to a logarithmic level under the explicit small-length
and tilt bounds in `macro_level`. The linear cut above needs no
input lower bound.

## 2. One family for all vertical coefficients

Apply the [quarter-turn theorem](../SquarePeg/QuarterPair.lean)
to K with its odd unit direction. There is one compact connected
invariant set S of pairs with d(D)=i d(A). The step (A,D)↦(D,−A)
reverses the first chord in placing it second. Both readings

    x=L(D)−L(A),      y=2 Im(m(D)−m(A))

change sign at every step. The real displacement is already qx
on this set. Thus a common zero is a pair with equal lengths
and coincident midpoints, which gives a square directly.

Otherwise the [open half-plane theorem](../SquarePeg/QuarterSector.lean)
yields one connected subset of x>0 realizing every slope y/x.
On its compact closure x≥0 and bx+|y| is positive. Restrict the
continuous coordinate y/(bx+|y|) to the strip [−1/2,1/2] using
the [closed crossing theorem](../SquarePeg/StripCrossing.lean).
This gives one compact connected W with |y|≤bx reaching both
equalities. In particular x is strictly positive on W. The
intermediate value theorem gives every t in the indicated
interval. See [CompactSlopes](../SquarePeg/CompactSlopes.lean)
and [TiltedPairs](../SquarePeg/TiltedPairs.lean).

## 3. All four contacts stay separated

Since q²+b²≤1, twice the distance between the centers is at
most x. This is the usual disk containment inequality. If z,w
are any endpoints of A,D respectively, write

    2(w−z) = 2(m(D)−m(A)) + d(A)(is−t)

for real s,t with |s|=L(D) and |t|=L(A). The second term has
norm at least L(D). Hence 2|w−z|≥L(D)−x=L(A)≥c. This includes
internal tangency of the disks. It proves separation without
choosing any cyclic order.

[Separation](../SquarePeg/NestedSeparation.lean),
[the joint sweep](../SquarePeg/NestedChords.lean) and
[the centered specialization](../SquarePeg/CenteredChords.lean)
complete the Lean argument. The bound c is selected for each cut.
The proof gives neither a common positive bound as q tends to
±1 nor a continuous choice of W across q. Even on a fixed W,
a change of sign of y can leave x strictly positive. C4 and
ROOT are open.
