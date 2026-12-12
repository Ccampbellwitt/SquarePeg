# Fourth completions between successive turns and two-sided exit control

Paper argument extending [the slit sweep](2026-12-12-slit-sweep.md) and
[ordered crossings](2026-12-12-lifted-bank.md). The additional ingredient
is to compare the two possible **turns of the missing contact** while
keeping the other three contacts fixed. [Lean](../SquarePeg/TurnBarrier.lean)
checks the height margin, integer obstruction and finite jump accounting.

## Statement

Let A be a genuine simple passage of the same hypothetical square-free
Jordan curve Γ, trimmed between extrema of its lifted angle about q,
normalized to 0 and H>2π. Write a,b for its actual radial extrema,
0<a≤b<(1+√2)a. No inner or outer access or radial regularity is assumed.
For any 0<2η<H−2π there is a compact connected set K in lifted polar
coordinates spanning [η,H−2π−η], strictly inside a<r<b, whose projection
consists of exact fourth completions from three points of A with side
at least a. Its distance from Γ is positive. At each point of K the
two consecutive angle labels have different below-radius degrees on A.

Consequently, if L>0 and N≥2 satisfy L+2π(N−1)≤H−2π−2η,
there are N−1 distinct genuine A contacts on one ray such that from
**each**, in **either** direction along Γ, reaching **either** radial
edge requires first attaining lifted angular displacement at least L/2
in absolute value. The displacement is measured from that contact,
up to first exit. This also covers paths heading for q. For instance
take L=H/2, η=π/2 and N=floor(H/(4π))−1 for H≥12π.
This applies to the high-oscillation comparable bands of
[the chord grid](2026-12-12-chord-grid.md), including hollow bands.

## Reconstruction on the full annular range

Use squared radii in [u,u+w]=[a²,b²]. In cyclic order starting at
the missing vertex use r,m,p,n with r=m+n−p. On the feasible set where
r also belongs to this interval put ρ=√r, X=(m−n)/(2ρ),
Y=√(p−X²). Indeed w²<4u(u+w) by the annular hypothesis, and with
d=|m−n| we have pr≥u(p+r−u)≥u(u+d). Thus d²<4pr by convexity of
d²−4u(u+d) on [0,w]. The square in the slit sweep has vertices

    D=(0,−ρ), E=((X+Y+ρ)/2,(Y−ρ−X)/2),
    B=(X,Y), F=((X−Y−ρ)/2,(Y−ρ+X)/2).

Its side squared is (r+p+2ρY)/2≥u. The three offsets from the downward
ray are continuous in (0,2π) since Eₓ+Eᵧ=Y, Bᵧ=Y, Fᵧ−Fₓ=Y are positive.
No ordering of these offsets is needed. Extend offsets only to the
whole triple cube by first projecting the triple onto the nonempty
closed convex feasible set by Euclidean nearest point. Keep the raw
r=m+n−p, even if negative, for all comparisons below.

## The cyclic degree identity

Parameterize A from 0 to 1 with lift θ from 0 to H and squared radius s.
Take four independent parameters x₀,...,x₃ and write θᵢ,sᵢ for their
values. For t in [η,H−2π−η] prescribe target angles t and
t plus the three offsets for the triple (s₁,s₂,s₃). Use residuals
actual minus target, with total Brouwer degree +1 by the strict cube
face signs. Write Z=s₁+s₃−s₂−s₀. No zero has Z=0, as that would be an
actual square. Let D₊ denote degree on Z>0.

Now replace **only** target 0 by t+2π. Again degree on Z>0 is defined.
Cyclically list the coordinates and residuals in order 1,2,3,0
(the two permutation signs cancel). Interpolate these lifted targets
linearly to the original rule applied in this new order, starting at t.
All targets stay strictly between 0 and H. On Z=0 the two squares
coincide up to rotation: in the notation c+v,c+Jv,c−v,c−Jv the radii
determine |c|²+|v|² and both c·v,c·Jv, hence |c|²|v|². Since opposite
vertices have dot product −ρY<0, |v|² is the larger root. Aligning v
therefore aligns c. The target differences are a common rotation modulo
2π. They are equal as real numbers by continuity on the convex balanced
slice and equality of the four differences at equal radii. Hence the
interpolation still prescribes a square on Z=0. Square-freeness keeps
all its zeros off that slice. The cyclic permutation reverses Z, so the
second degree on the original Z>0 is **1−D₊**.

For a triple zero of the last three residuals define I(v,r) as the
one-dimensional degree of θ−v on {x in (0,1) : s(x)<r}.
Use v=t,t+2π. These degrees exist because a contact at equality would
give a square. The values are locally constant on the compact triple
zero set including t as a variable. They are 0 or 1: the lifted simple
arc in (θ,s) runs from left to right. Close it by horizontal extensions
beyond the angular walls at the ends and a rectangular detour above its maximum.
The index about (v,r) for r within the radial range is exactly the
signed crossing count below r, by the downward ray formula (or polygonal
approximation away from the point and one-dimensional degree invariance).
The closure is Jordan and positively oriented, as seen on the top edge.
Below the range the degree is zero and above it one.

Let dᵢⱼ denote the triple degree restricted to the clopen class where
the two values are i,j. By excision and the product rule,

    D₊ = d₁₀+d₁₁,      1−D₊ = d₀₁+d₁₁.

For detail, one may uniformly approximate the three residuals at fixed
t by a piecewise affine map with finitely many isolated interior zeros,
keeping the first residual unchanged. Compactness keeps all new zeros
in isolating neighborhoods with unchanged I values and no balanced
quadruple zeros throughout the perturbation. Around each isolated triple
zero the sublevel test s₀<r can be frozen at that triple's r by a small
neighborhood and excision, since no θ₀=v contact has s₀=r. The product
formula then gives exactly its local degree times I. Sum and undo the
perturbation.

Thus d₁₀+d₀₁ is odd. The class degrees persist throughout t by compact
separation and homotopy invariance. In one nonzero mixed class a
connected component spans the interval: otherwise Whyburn separation
splits its compact zero set into disjoint compact parts containing the
respective end slices. Isolating the first part gives constant degree
nonzero at the first end and zero at the second. In a mixed class
u<r<u+w (at equality the degree is still the corresponding outside
value since no angle contact is at equality). Thus the offset extension
is inactive. Map the component to (t,√r) to obtain K. Compactness and
square-freeness give positive separation from Γ.

## Trapping genuine continuations

Take the connected open component containing K in a<radius<b off the
full preimage of Γ. No two points in it can project to the same point
at different lifted angles: join them inside the component and project.
The closed path has nonzero winding about q, hence the same index at
the minimum point of A, but zero index at its maximum. This contradicts
connectedness of A. More generally any path inside the radial band
joining different translates of that component must hit a lift of A,
by closing in the component after translation. This last assertion
concerns paths in the open radial band, not arbitrary connections.

Choose a simple polygonal path inside the component spanning the angle
interval, by open connectedness and loop removal. Intersect the angular
ranges of N consecutive translates and take a common window of length L.
Trim each to a proper crossing. These crossings are disjoint by the
index argument. Order them radially. At the middle angle, between
each consecutive pair take a vertical segment joining the crossings
with open interior between them (first upper hit from below and last
lower hit before it). Each segment contains a point of A by the path
assertion. Choose one such point per segment. These points are distinct
even after projection since they lie on a single lifted ray. The
continuation from any chosen point cannot cross either bounding path
because their projections avoid Γ. Hence it stays in that quadrilateral
until reaching a window wall. Neither radial edge is inside it. This
proves the two-sided claim without following any artificial seam as Γ.

## Radial jumps at a fixed ray

There is also a direct restriction on the zero-net excursions in the
ordered selection of PR #209. For any simple proper crossing in the
polar cover coming from an injective planar arc, choose the minimum
radius f(x) at each lifted angle x. These choices increase in parameter
from left to right by the artificial lower wall argument of PR #209.
Consequently f has one-sided limits. This selection can be made on
both sides of a strip for distance estimates: at each angle the minima
respect radial order by separation, though the segment between them
need not be an interior seam.

Fix a physical ray. List the values fⱼ=f(x+2πj) over the window.
Then the sum over j of both one-sided jumps from fⱼ is at most 2(b−a).
Here a,b bound the crossing radii and only existing sides are counted.
The claim concerns radial change between the ends of omitted intervals,
not the largest excursion inside one.

Indeed for any radial cutoff y the indices with fⱼ≤y form an integer
interval. On the ray up to y the label is continuous on the compact
contact set, and across an empty gap its change has magnitude at most
one: the intervening subarc closed by that gap is Jordan. Interpolation
over gaps proves the assertion. Thus the sequence decreases then
increases, allowing ties. Append b at both ends, preserving this property.

At an interior angle compactness makes both limits at least fⱼ. At
least one equals fⱼ: approach the minimizing parameter by nearby
parameters with a different angle. Such parameters exist, since a
locally constant angle would make radius strictly monotone there by
injectivity. At a window wall the inward limit equals its sole contact.

Neither limit can exceed max(fⱼ₋₁,fⱼ,fⱼ₊₁). Otherwise pick y strictly
between this maximum and that limit, avoiding all listed values. On a
sufficiently close ray on that side label j is absent below y. Join the
minimizing contact to that ray by a tiny circular arc at radius fⱼ.
It avoids all other contacts by injectivity, compactness and absence
of the nearby j label. If the new ray has contacts up to y, move radially
to the first one in a direction with such a contact. The resulting
simple seam and the joining subarc show by Jordan winding that the hit
label differs from j by at most one. This argument applies to the first
hit in either direction. To exclude a disappearing **interior** label,
one must also handle neighbors which themselves disappear.

Here are the details. Write I for the old sublevel interval and J for
the new one. Compactness gives J⊆I for sufficiently small displacement,
with labels transported by that displacement. For **every** lost label
the same circular arc construction works simultaneously (there are
finitely many and the chosen minimizing contacts are fixed). If J is
nonempty every lost label is therefore within one step of J, so only
the two extremes of I can be lost. If J is empty, join any two lost
minimizers by their tiny arcs and the intervening segment on the new
ray. Jordan winding again bounds their difference by one. Thus in
neither case can the interior label j disappear, a contradiction.

The two jumps together are therefore bounded by
(fⱼ₋₁−fⱼ)⁺+(fⱼ₊₁−fⱼ)⁺. Summing charges each adjacent absolute difference
once, including the two virtual edges. The extended valley has variation
at most 2(b−a). Lean verifies the finite charge identity. This is a
pointwise budget at each physical ray. Large jumps at different angles
are not charged to a common budget by this argument.

## Remaining problem

The bound forces displacement before radial exit, not net advance at
exit. A zero-net excursion hitting a radial edge must pay the angular
cost and can then return. Oscillations confined to the interior, thinner
nested bands, and the signed-return alternative without an initial long
comparable passage remain uncontrolled. No scale-independent clearance
is inferred. C4 and ROOT remain open.
