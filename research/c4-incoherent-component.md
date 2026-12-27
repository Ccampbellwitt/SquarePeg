# Compact maximal component with no half-subfamily

**Paper result with exact arithmetic.** Modify the [30-edge polygon](c4-compact-component.md) near the marks 1 and i. The entire maximal component of the two
wall parents is again a circle of genuine positive parents. Now
**neither closed pivot half contains a connected joining subset**.
NoExtra still holds. This realizes the protected incoherent alternative
at the level of the entire component, including the Reading gap.
The stated hypotheses alone do not force a half-subfamily or a
noncollapse end. A separate square leaves the square-free case open.

## Polygon and hypotheses

Run [the certificate](incoherent-component.py) with assertions enabled. The initial
polygon is [Euclid’s polygon](compact_parent_data.py) in units of 1/10000.
The construction of W replaces two small portions with affine images of
the two arrays named first and second. Think of these
as two piecewise linear graphs with common horizontal parameter and vertical
coordinate proportional to the projection −x+4y. Their crossing at
t₀=5+17/44 fixes the new marks exactly. The new coordinates are rational.
Use the resulting W, indices 0 through 51, affine interpolation Γ and
γ(t)=Γ(51t)/10000 extended periodically. The indices for d,b,r,c,s are
0,16,23,34,41 respectively. Their images are 0,1,R,i,iR with R=(3+4i)/5.

The script checks separation of every pair of nonneighboring edges,
and nonreversal at neighboring edges, including the straight pivot
neighborhood. The rotated open wings miss all boundary edges by the
same separation and transverse shared-endpoint tests. Their respective
winding numbers are 0 and 1. The interior points P=1+i and Q=PR both
have winding one. Use the calibrated sectors of pass 53.

For completeness take a periodic argument in turns φ of
(γ−P) conjugate(γ−Q), possible since the two winding numbers coincide.
For the arc from r to c with straight return the winding difference is
one. The endpoint cross products agree. Each target argument varies
by at most a quarter turn on a chord of the unit disk, so the return
changes φ by an integer of magnitude at most one half, hence zero.
This gives φ(c)−φ(r)=1. Likewise the b-to-s closed loop has difference
zero, with equal endpoint cross products, so φ(s)−φ(b)=0. The r-to-s
closed loop has difference zero, and its endpoint cross products
have positive dot product and determinant. Hence θ=φ(s)−φ(r)
lies in (0,1/4). All loop winding, chord avoidance and endpoint tests
are checked exactly.

## Entire maximal circle

Use unscaled coordinates and index units. The open box is

    6 < x < 24,  27 < y < 44,  −1 < z < 1.

It enforces z<x<y<z+51. Write X=Γ(x), U=−iΓ(y),
v=(5,−3), w=−(1+i)v=(−8,−2). Since Γ(z)=6zv, the parent
equation is precisely U−X=λw with λ=6z. Equivalently we need

    π(X)=π(U),    λ=(X.re−U.re)/8,    π(a,b)=−a+4b.

In each closed unit grid cell in x,y this equality is a single affine
line clipped by the cell. Both projection slopes are nonzero (the
certificate divides by each). Enumerating its intersections with all
four sides and merging equal rational points recovers every nontrivial
edge. A cell touching the line at just a vertex contributes no new
branch. The graph records these edges before any restrictions on λ
or prediction height. Starting at (16,34), the script follows degree-two
vertices until returning to the start. It checks all vertices are
distinct before closing. In the direction starting toward (754/45,33), there are 91 vertices in
the cycle and vertex 36 is (23,41).
Edges in distinct cells can meet only at shared graph vertices because
neither slope vanishes. Consequently the resulting polygonal circle
is isolated from the remainder of the finite graph and all isolated
points.

At each vertex and thus by affinity on each edge, |λ|≤8990915/2465408<6.
All vertices are strictly within the x,y bounds. The script checks
on each entire edge that the leg vector X−λv has norm >2000, and
the prediction X+iU−λv avoids every boundary segment by strict
line separation. Winding at the initial prediction is one. All
predictions therefore stay interior, at clearance greater than 1/50
in the normalized coordinates. The last bound uses the minimum of the four
endpoint-to-segment distances for each pair of disjoint planar segments.
For nonparallel segments an interior minimizing pair would require a
nonzero vector perpendicular to both directions. For parallel segments
a minimum can be translated along the segments to an endpoint. Lifting by z=λ/6 gives a compact circle relatively
open in the parent locus (finite graph isolation inside the open
box) and closed there by compactness. It is connected and contains
both wall parents, hence it is their entire maximal component in
real triple space.

## Failure of both halves

The vertex signs of λ, starting at the left parent, are

    0+++--++++++++++++++++++++++++++++++0-------------------------------++++-------------------

The two displayed zeros are the marked parents. Four other wall
points occur inside edges with opposite signs at their endpoints.
Their index coordinates, on edges numbered 3, 5, 67, 71, are

    (583/40,1303/40), (369/28,873/28), (1159/106,3067/106), (73/6,181/6).

All four have x < 16 and y < 34, beyond the two marked intervals.
In particular [Only](../SquarePeg/NestedParents.lean) fails here.
Each of the two complementary arcs contains both a strictly positive
and a strictly negative vertex. Delete one strictly negative vertex
from each arc. The two marked parents are then in different connected
components of the punctured circle, which still contains the entire
nonnegative half. The analogous deletion of positive vertices treats
the nonpositive half. This rules out even a nonclosed preconnected
joining subset of either half. By the definition in
[SignCoherence](../SquarePeg/SignCoherence.lean) this negates HalfSubfamily.

One can additionally impose the phase normalizations by the same
reflection as for Euclid's polygon. Put F(Z)=iR conjugate(Z),
γ′(t)=F(γ(−t)), and use marks (0,1−s,1−c,1−r,1−b). This exchanges
P,Q, preserves the cross product under F, and swaps the rotated
wings. The parent-locus homeomorphism (x,y,z)↦(1−y,1−x,−z)
in normalized parameters swaps the parents and reverses pivot sign.
The absence of a half-subfamily is invariant. Take φ′(t)=φ(−t).
The wing turn is zero and the left and right phase differences
are −θ and θ−1. Each joining arc therefore realizes the half-turn
crossing, despite the uniform clearance and absence of an end.

Exact parameters on edges 21,25,27,27 verify a separate nondegenerate
square. Any remaining strategy based on excluding the compact
incoherent case must use more than the local package, for example
a global relation to other components. C4 and ROOT remain open.

## Independent checks

Euclid solved the two parent equations directly in each of the 306
closed cells. The affine clipping reproduced the same graph with 95
vertices and 95 edges before component selection. Winding counts by
an upward vertical ray agreed with the horizontal counts. The normalized
minimum squared leg was 494217/10000000, and the minimum squared
clearance was 19202437232033390721/46861210217853626562500.
The proof of maximality and the phase deductions above are paper
arguments based on the exact tests.
