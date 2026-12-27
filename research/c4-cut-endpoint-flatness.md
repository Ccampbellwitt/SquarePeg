# Pass 54 • Flatness at a cut endpoint and an ordered collapse example

Paper follow-up to [pass 53](c4-two-anchors-and-crosscuts.md). No Lean
certification. C4 and ROOT remain open.

## A necessary condition for collapse

Use a shortest threshold chord AB of length δ ≤ 1 in the closed unit
disk. Suppose a sequence of genuine predicted corners Z on the open
chord tends to A. Put t = |Z−A|. Write the other three corners as
Z+u, Z+v, Z+u+v with u,v perpendicular of equal length ℓ.
Assume ℓ tends to zero.

Eventually t ≤ δ/2. If ℓ < t, both adjacent vertices are strictly
within δ of each endpoint. The pass 53 empty lens forces them outside
the closed unit disk. Averaging their squared norms gives

    t(δ−t) ≤ 1−|Z|² < ℓ² + Z·(u+v) ≤ ℓ² + √2 ℓ.

The first inequality follows by expanding the squared norm along AB.
Thus limsup t/ℓ ≤ √2/δ, including the cases ℓ ≥ t since δ ≤ 1.

Let β(A,r) be the infimum over lines of the maximum distance of
Γ in the closed radius-r ball about A to that line, divided by r.
All three points lie in this ball for r = t + √2 ℓ. Their width in
any unit normal direction is at least ℓ/√2 since their projections
relative to the pivot are 0 and the projections of −u and −v, whose
squares sum to ℓ². Hence

    limsup as r ↓ 0 of β(A,r) ≥ δ / (4(1+δ)).

For |A| < 1 there is a sharper estimate. Near A all vertices lie in
the unit disk and within δ of A. They must therefore avoid the open
ball about B of radius δ. With n = (B−A)/δ, expanding for the two
adjacent vertices gives

    −ℓ/√2 ≤ max(n·u,n·v) ≤ (ℓ²−2δt+t²)/(2(δ−t)).

Using t = O(ℓ) gives limsup t/ℓ ≤ 1/√2 and the β bound improves
to 1/6. This last ball argument need not apply at the disk rim.

Thus if Γ has a tangent line at A in the sense of asymptotically
vanishing relative distance to a fixed line through A, a sequence
as above approaching A forces a square. Otherwise compactness would
force ℓ to tend to zero, contradicting the bound. This does not
establish the existence of an approaching sequence.

## Why the lens and the cyclic order alone are insufficient

Use global A = (−1/2,0), B = (1/2,0), targets P = √2 i and Q = −√2 i.
In the following construction coordinates are relative to A.
For t = 4^(−n), n ≥ 4, define

    Y_t = (−t,2t),   V_t = (−3t,0),   X_t = (−t,−2t).

Start at Y_h with h = 4^(−4). Follow straight segments through
V_h, Y_(h/4), V_(h/4), ... to the limit A. Continue straight to
X_h and then via (−h,−2), (1,−2), (1,2), (−h,2) back to Y_h.
The upper teeth in coordinate a = −x have y = 3t−a on [t,3t].
The returns have y = 2(3t−a)/11 on [t/4,3t]. The returns are parallel
and lie below their own tooth and above the next on overlaps, with
equality only at joined ends. Teeth have disjoint horizontal ranges.
All pieces shrink to A and the remaining segments are clear. Thus
this is a counterclockwise Jordan curve, with the region to the
left of the upward right edge.

In global coordinates the disk meets only the two arms x ≤ −1/2
and x = 1/2. For F(w) = (w−P)/(w−Q) the principal argument works
on the curve since it misses [P,Q]. The argument in (0,2π) works on
the disk since the positive real preimage lies beyond the targets
on the imaginary axis. The sign of Im F is the opposite of the sign
of Re w. Thus the two arms differ by one label and AB realizes their
minimum distance 1. Both targets are inside the curve.

The cyclic order is V_t, X_t, Y_t. Direct subtraction gives
Y_t−V_t = i(X_t−V_t), with leg 2√2 t. The prediction X_t+Y_t−V_t
is (t,0) relative to A, at clearance exactly t by the arm positions.
Hence ordered collapse occurs even on this shortest cut. These are
individual triples. The example supplies neither the normalized
UnitPair marks nor a connected joining family nor square exclusion.

## What connectedness gives

For a connected joining family use signed distance f to [A,B] in
the interior, with opposite signs on the two sides of the crosscut.
Take the compact closure of the graph of f over the physical triples
in Γ³. This graph closure is connected. For ε positive below both
absolute endpoint values at P,Q a component of the closed band
|f| ≤ ε in this closure meets both faces. Otherwise compactness
and equality of components and quasi-components in compact Hausdorff
spaces give a clopen partition of the band separating the faces
(separate each point of one face from the other compact face and
take a finite union). Adjoining the two closed outer portions then
disconnects the graph closure. Here f in the closure denotes the
stored real coordinate, so no extension to boundary predictions is
assumed. As ε shrinks, a Hausdorff subsequential limit lies over the
closed cut but can reduce to a single crossing point. Even a path
transverse to a segment can meet it only once.

Next question: what condition from the parent equations forces this
limit to reach an endpoint with controlled flatness? Connectedness
of a general crossing set alone does not imply such reach.

All ten roles participated. Gauss examined band crossings, Erdős
constructed the example, Connector and Degree checked it, Ramanujan
and Scale derived width bounds, Cusp and Turn checked the rim case,
and Euclid reviewed the collapse argument. Lead integrated the results.
