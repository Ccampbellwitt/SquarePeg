# A genuine compact parent component defeats phase–height compatibility

**Result, on paper with exact rational checks.** There is a polygonal
Jordan curve carrying a [UnitPair](../SquarePeg/TransportUnit.lean)
with [NoExtra](../SquarePeg/TransportWings.lean) and
[Only](../SquarePeg/NestedParents.lean) on its entire
[maximal component](../SquarePeg/ComponentEnds.lean). That component
is a circle. The prediction stays strictly inside, at distance greater
than 1/100 from the boundary. Every leg exceeds 1/5. Both pivot signs
occur, each on a joining arc. After reflection this same example has
zero wing turn and absolute left phase difference less than 1/4.
It violates [PhaseHeightCompatibility](../SquarePeg/PhaseHeightChart.lean)
even with those normalizations.

The polygon has a square elsewhere. This example rules out deducing
compatibility just from the listed hypotheses. It does not rule out
an argument using square exclusion, and it admits both half-subfamilies.
C4 and ROOT remain open.

## Curve, marks and signs

Run [the exact checks](compact-component.py) with the [shared coordinates and rational geometry](compact_parent_data.py).
Let Γ be the affine interpolation of the listed W from index 0 to
index 30, extended periodically. The normalized parametrization is
γ(t) = Γ(30t)/10000. Nonadjacent edges are strictly separated by a
line containing one of the edges. Successive edges have nonzero turn
except at 0, where they run straight through. Hence γ is Jordan.
Write

    (d,b,r,c,s) = (0,9,12,17,20)/30,
    γ(d) = 0,  γ(b) = 1,  γ(r) = R = (3+4i)/5,
    γ(c) = i,  γ(s) = iR,  P = 1+i,  Q = PR.

The winding at both P and Q is 1. Use signed distance ρ positive
inside, and calibrated sectors from the [two-anchor construction](c4-two-anchors-and-crosscuts.md).
A continuous argument φ in turns for
(γ(t)−P) conjugate(γ(t)−Q) can be chosen periodic because the winding
difference vanishes. The two rotated open wings iγ(b,r) and −iγ(c,s)
miss the boundary and have winding values 0 and 1 respectively.
The checks separate all wing edges from all boundary edges except at
shared wing endpoints, where the two edge lines are nonparallel.

The loop from r to c closed by the straight chord has winding
difference +1 at P and Q. The endpoint cross products are equal.
On any chord in the closed unit disk each target argument changes
by at most a quarter turn, since the target has modulus √2. Thus
the closing change is an integer of magnitude at most 1/2 and is zero.
This gives φ(c)−φ(r) = 1 and the required Reading gap.

Two more such loops, from b to s and from r to s, have winding
difference zero. Again the cross products agree at b and s. At r
and s their dot product and oriented determinant are both positive.
The respective arc changes are the negatives of the chord changes
and hence have magnitude at most 1/2. It follows that

    φ(s)−φ(b) = 0,      θ = φ(s)−φ(r) ∈ (0,1/4).

The script computes these winding numbers by signed horizontal-ray
crossings, including the lower endpoint and excluding the upper one.
It checks that none of the targets is on any edge of the loops.

## Isolating the full component

For this section use index and coordinate units of the script. A
triple (x,y,z) represents the normalized parameters (x,y,z)/30.
Consider the open box

    6 < x < 13,      16 < y < 23,      −1 < z < 1.

It enforces z < x < y < z+30. Put X = Γ(x), U = −iΓ(y),
v = (5,−3), w = −(1+i)v = (−8,−2). In this box Γ(z) = 6zv.
The parent equation Γ(y)−Γ(z) = i(X−Γ(z)) is exactly

    U−X = λw,      λ = 6z.

Consequently X and U have the same projection q under
π(a,b) = −a+4b. Conversely equal projections determine the unique
coefficient λ, since the kernel is the line spanned by w.

The X projection decreases strictly from index 6 to 9, then
increases strictly to 13. The U projection increases strictly
from 16 to 20, then decreases strictly to 23. The two X ends
are above 26000 and the two U ends below −10000. The X minimum
is −10000 and the U maximum is 26000. Thus their common range
is exactly [−10000,26000]. The inverse branches, in increasing
projection order and restricted to this common range, are

| branch | indices in order |
|---|---|
| X₀ | 9,10,11,12 |
| X₁ | 9,8,7,6 |
| U₀ | 17,18,19,20 |
| U₁ | 23,22,21,20 |

Each X branch meets each U branch in projection throughout that
interval. Within a branch pair all three parameters are piecewise
affine in q. The only internal breakpoints are −3000 and 2000.
Exact evaluation at the four levels gives −6 < λ < 6 in all cases.
Thus all pairs give actual solutions inside the box. They exhaust
its solutions. At the low end the two X branches join for each U
choice, and at the high end the two U branches join for each X
choice. There are no other identifications in parameter space.
The four closed intervals therefore form a circle.

For (X₀,U₀) the four λ values are 0,1,1,0. For the other three
pairs λ is strictly negative except for their shared endpoints
with (X₀,U₀). So precisely the left and right wall triples have
pivot zero. This proves Only. Each complementary arc between the
two triples lies in a single closed pivot half.

On these same affine pieces the leg vector is X−λv and the
predicted corner is X+iU−λv. The exact checks give, after scaling,

    min leg² = 494217/10000000,
    min dist(prediction, boundary)² = 248004/605250425.

For each disjoint pair of planar segments a nearest pair includes
an endpoint of at least one segment, since even a parallel minimizing
pair can be slid until it reaches an endpoint. Thus the four
endpoint-to-segment checks used here suffice. All predictions are
interior by winding at the first point of each branch and absence
of boundary intersections.

The circle is therefore exactly the intersection of the
[parent locus](../SquarePeg/ParentPath.lean) with this open box,
and is compact. It is relatively open and closed in the locus,
connected and contains both wall parents. This proves maximality
in the actual real parameter space, without identifying any triples
modulo the period. In particular there is no sequence in the
component with height tending to zero.

## Reflection gives both phase normalizations

Let F(Z) = iR conjugate(Z), so F is an isometric involution exchanging
P and Q. Take γ′(t) = F(γ(−t)), with

    (b′,r′,c′,s′) = (1−s,1−c,1−r,1−b),      d′ = 0.

These are again the normalized marks 1,R,i,iR. The new curve still
has winding 1 inside. Its signed distance pulls back under F.
Use calibrated sectors for this parametrization. NoExtra is preserved
because F exchanges the two quarter-turn directions. The map

    (x,y,z) ↦ (1−y,1−x,−z)

in normalized parameters is an involution between the two parent
loci. Indeed it preserves the strict cyclic inequalities, swaps
the two legs under reflection, and sends the prediction to its
image under F. Thus it takes the original maximal circle onto the
new maximal component, interchanging the wall parents and reversing
pivot signs.

The cross product at F(Z) equals the one at Z, since F conjugates
and swaps the two targets. Take φ′(t) = φ(−t). The new gap is +1
and the new wing turn is zero. The [phase difference](../SquarePeg/GapWinding.lean)
Φ′ at the left and right parents is respectively −θ and θ−1.
In particular |Φ′(left)| < 1/4 and the absolute change is
1−2θ > 1/2. On **each** of the two joining arcs the intermediate
value theorem now gives a change of exactly half a turn from the
left value. The component has no end at all. Hence the antecedent
of PhaseHeightCompatibility holds and its conclusion fails.

As a check on scope, the final four edge parameters in the script
give a separate nondegenerate square. It survives the reflection.
An argument forcing a square outside this component remains possible.
