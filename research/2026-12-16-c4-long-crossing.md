# C4 · A strict passage on long diagonals

**Paper theorem.** We give a stronger form of the [long contact
theorem](2026-12-16-c4-long-contact.md) under the same two weak
inequalities on the incident axes of a Jordan germ. We use its
notation, including

    A=αE(u)+βF(v),     H=ρ(A),     G=ρ(βE(u)+αF(v)),
    d=|E(u)−F(v)|,     s=r/√2,     h=(r−s)/(3+√2).

The two arms start at zero. The incoming arm E and outgoing arm F
form the oriented curve in that order, although both parameters run
outwards. Assume G≤0≤H on both axes. The box B stops each arm at
its first hit of r.

For each sufficiently small r and **each** 0<h₀<h there is a path
in the interior of B, with d>h₀ throughout, on which H has strictly
opposite endpoint signs. There is also such a path for G. The
two paths can differ. In fact each residual vanishes on a compact
connected set of these long chords that projects onto a nontrivial
interval on at least one of the acute endpoint axes. Under square
exclusion the other residual has one strict sign throughout that set.

We first establish the angular drift of both arms. This lets us
assign a consistent side to every long component meeting an axis
in the absence of strict passage. We then repeat the mixed degree
comparison with a single variable shift on the original box. This
matters at zeros belonging to an entire component of weak sign.

## 1. Lifted caps and repeated directions

Work in a small orientation-preserving Jordan chart as in the
long contact proof, with left above and outgoing to the right.
On either closed half of the chart with the origin deleted, the
physical polar angle lifts continuously to the reals, since the
half rectangle with this boundary point deleted is contractible.
Measure angles in degrees. Match the two lifts on F. Write e,f
for the left lift on E,F and use subscripts for first radii.

At any sufficiently small radius s the [crosscut and cap
construction](2026-12-15-c4-straddling-diagonals.md#2-two-first-hits-and-the-side-of-a-cap)
gives two more lifts. Each closed cap with the boundary point
zero deleted is homeomorphic to a closed disk with one boundary
point deleted. Choose the cap lifts to agree with f on the initial
F arc. Near zero these lifts agree with the corresponding chart
lifts. Indeed a smaller chart rectangle avoids the circular closing
arcs and all curve points outside the open crosscut. Its two half
rectangles lie in the corresponding caps and the punctured halves
are connected. Along each initial arm the agreement continues
through the first hit. Thus the counterclockwise left circular arc
has lifted interval [fₛ,eₛ], with 0<eₛ−fₛ<360. On the right the
interval is [eₛ−360,fₛ].

Each of the four rotated and scaled paths αE, βE, βF, αF lies in
its specified closed chart half and, through its first hit of s,
in the corresponding closed cap by the crosscut argument. Hence the
cap and chart lifts agree by continuity along that whole punctured
path, even if other parts of Γ have returned inside the circle.
The difference between the chart lift and the original arm angle
plus the rotation is a constant multiple of 360 along each path.
This uses continuity in arm time alone. At s=r/√2 we obtain, with
the **same integers** a,b,c,d₀ for all small r,

    fₛ     ≤ eᵣ+45+360a  ≤ eₛ,
    eₛ−360 ≤ eᵣ−45+360b  ≤ fₛ,
    fₛ     ≤ fᵣ−45+360c  ≤ eₛ,
    eₛ−360 ≤ fᵣ+45+360d₀ ≤ fₛ.

Subtracting within each pair gives a=b and c=d₀+1. Hence

    eₛ−eᵣ ∈ [45,315]+360a,     fₛ−fᵣ ∈ [45,315]+360d₀.

If a and d₀ differ, e−f changes by at least 90 in one fixed
direction at each step, impossible in four steps. So a=d₀.
Both lifts diverge with the same sign along successive first
hits, upwards for a≥0 and downwards for a<0. These times tend
to zero since every fixed punctured initial arc reaches positive
radius. Continuity on each arm gives **every ray arbitrarily near
zero**. No assertion of monotone rotation between the hits is
needed. [LiftedCaps](../SquarePeg/LiftedCaps.lean) proves the
drift and ray deductions from the lifted bounds and continuous
angle data.

Every relative neighborhood in B of a punctured axis point now
contains H>0. Otherwise H=0 on a nontrivial open axis interval.
For example αE is then a simple subarc of Γ. On a shorter open
part there is a point of tangency of an open disk in the left
domain. Choose a left point close enough to an interior point of
the subarc and take a nearest point of Γ. The compact complement
of the open subarc stays away. At that tangency add βF(v) pointing
toward the disk center with arbitrarily small positive length.
This gives H>0 in the specified neighborhood, a contradiction.
The other axis uses αE as the perturbation. The same argument
in the opposite domain gives G<0 near every punctured axis point.

## 2. A common displacement

Fix h₀ and suppose no component of the relatively open set
{d>h₀} in B contains both H signs. Components there are open
and path connected. Give a component sign σ=−1 if it contains
a point of H<0, and σ=1 otherwise. Thus σH≥0 there, allowing
equality. Use σ=1 for d≤h₀. All axis points have σ=1 by §1.

Choose h₀<h₁<h₂<h. Put

    Jⱼ = σ max(d−hⱼ,0)    for j=1,2.

Both are continuous, nonnegative on the axes and have zeros only
at d≤hⱼ. Choose a continuous S on B equal to 1 wherever σ=1 or
d≤h₀, equal to σ for d≥h₁, and between −1 and 1 everywhere.
For example interpolate linearly in d from 1 to σ between h₀
and h₁. [LongSign](../SquarePeg/LongSign.lean) constructs such
an assignment, residuals and continuous shift using a ramp with
a short initial plateau.

Apply [the moving cut](2026-12-16-c4-long-contact.md#2-move-the-cut-past-the-joint-corner)
to J₁. The same b and strips work, with J₁≥0 at corners. More
precisely the E prefix through b has radius at most s+h₁, and
|E(b)|≥s−h₁. On the two outer edges u=U through V′ and v=V
through b we have σ=1 and d>h. Here U,V are the first times at r
and U′,V′ at s. Use R=s+h as before.

Our reference winding D on each box is the winding of A displaced
vertically by εS in the chart, about the **unshifted** origin.
Use one common sufficiently small ε>0 throughout. These rim maps
are nonzero. For d≥h₁ the chart shift puts A strictly on the
assigned side. On the axes the shift is upwards. Elsewhere on
the rims one endpoint has modulus m>s−h, so for d≤2h we have

    |A| ≥ m−√2 h > R/√2.

These arguments still hold on all sufficiently close cuts inside
B. Thus the reference windings survive those changes and cancel
on shared edges. We use exact first hits for the mixed degrees,
and perturb the cuts only for computing the strip windings.

## 3. Weak excursions

Use the [finite replacement](2026-12-16-c4-long-contact.md#4-straighten-only-the-necessary-intervals)
for J₂ on each edge requiring it. Every selected open negative
interval lies in σ=−1, and so do its endpoints since d=h₂>h₀
there. The original residual satisfies H≤0 on the closed interval.
The entire interval misses both axes. Only edges with a fixed
endpoint Y of modulus m>s−h and initial prefix of radius at most
R require treatment. This includes the perturbed cuts of §5.

On a horizontal edge, let K be the loop of the variable E arc
closed by its chord, and let T(x)=αx+βY. The whole loop lies
within h₂ of the fixed F prefix, allowing equality. For the arc
use a J₂ zero on the column from v=0, and for the segment use Y.
In particular K avoids zero since the arc misses the origin and
the segment lies within h₂ of Y. However T(K) **can** meet zero.

Shift the whole loop T(K) down by ε in the chart and apply the
inverse of T, giving Kε. Then Kε stays within distance strictly
less than h of the F prefix. It misses all i(Y−F(w)) on that
prefix. Indeed T takes those targets to βF(w) on the closed left,
whereas the arc has moved into the open right. The closing piece
misses them by their distance at least √2 m−R>2h from Y before
applying T. The [two-disk proof](2026-12-16-c4-long-contact.md#3-winding-of-each-excursion)
now gives zero winding of Kε at iY and at zero. This proves two
facts.

* The downward-shifted T(K) has zero winding about the bare origin.
  On this entire replacement S=−1. Thus the reference winding is
  preserved on replacing the arc by the chord with the same shift.
* The original K has zero winding at zero by compact avoidance.
  The winding at (αY)⁻ therefore vanishes by moving the target
  along the right push of the prefix as in the long contact proof.
  Winding at (1+i)Y vanishes by its norm alone.

Use the conjugate interchange for a vertical interval. All estimates
are uniform for the finitely many replacements at fixed cuts.

On the modified rim use the original S at each parameter to shift
Ã=αĒ+βF̃. On a replacement or an unchanged off-axis part of
d≤2h we have |Ã|>R/√2. On every remaining part σ=1 and H≥0,
since every J₂<0 sample reaching 2h has been replaced. The axes
also have H≥0 and S=1. Hence the displaced Ã misses every target
on the closed right within radius R/√2, with or without a sufficiently
small downward target shift. In particular we can turn on the target
shift at zero **after** straightening. Moving both original bad arcs
and the origin down by the same amount could leave coincidences.

## 4. Mixed degrees including equality

For [the mixed rectangles](2026-12-16-c4-long-contact.md#5-the-mixed-degrees-differ)
only the top of the first and the right edge of the second can
need straightening. The old cylinder calculation applies to the
modified rims by §3. At the constant terminal target αP on the
first top, P=F(V′), restoring a complete interval changes the
limiting argument by zero, by the winding at (1+i)P in §3.
The analogous correction on the second rim is zero by conjugate
interchange. When the outer corner vectors are distinct this gives
D(U,V′)=k−1 and D(U′,V)=l−1 directly. Section 1 gives

    |eᵣ−fₛ+360a|≤45,     |eₛ−fᵣ−360(a+1)|≤45,

so k=−a and l=a+1 in the earlier notation.

At E(U)=(1+i)P use the [backward comparison](2026-12-16-c4-first-hit-length.md#4-exact-corner-equality).
The corner and a whole relative neighborhood have σ=1 and d>h,
by the outer edge estimate. For every sufficiently small backward
radius the backward edges are therefore unchanged. The detour
running rightwards along the top to u_R traverses each selected
interval in full, at the single terminal target αP. Thus its
limiting change is again the original one. The separate comparison
for βE−F uses only the unmodified arms and the axis inequality.
This gives exactly the two backward inequalities there, including
the equality alternatives, and forces D(U,V′)=k−1. The same
argument handles the other corner. In all cases

    D(U,V′)=−a−1,     D(U′,V)=a.

## 5. Removing terminal coincidences

For the three strips perturb all positive cuts slightly, retaining
the order and using the same new cut for any repeated cut. Keep
all cuts within B. We explain how to avoid on every incident edge
the two relations F=βE and E=αF **on the part with σ=1**.

For either fixed coordinate near a positive cut its arm has norm
>s−h. Either relation forces d>(s−h)/√2>h. Therefore the set of
cut values giving such a relation with σ=1 somewhere along the
other arm is relatively closed locally, by compact projection and
local constancy of σ at that length. It has empty interior. For
example, an interval of F=βE gives a continuous injective matching
of the two intervals by the curve inverse. At each matched pair

    A=E/2=αF

is on Γ by H≥0 and the axis inequality. Near an interior matched
pair a whole product has σ=1 and d>h₀. Shorten the matched intervals
into this product. For all x=E(u)/2 and y=E(t)/2 in the resulting
simple subarc,

    ρ(x−i(y−x))≥0,     ρ(y+i(y−x))≥0.

These are precisely the [impossible open-interval inequalities](2026-12-16-c4-first-hit-length.md#5-removing-the-strip-between-two-cuts)
by the two-disk argument on the right. Conjugate interchange treats
E=αF. Choosing in finitely many open dense sets gives the required
cuts. A relation on a negative component need not be excluded.

The choices can be made close enough that J₂≥0 at every corner.
At each old corner either d≤h₁<h₂ or the component is positive.
The bounds m>s−h, prefix radius <R on the required edges and
positivity of the two outer edges for J₂ persist by the margins
in §2. This allows all replacements of §3 on these new strips.

Now apply [the three strip motions](2026-12-16-c4-long-contact.md#6-the-three-strips-give-equality)
on their modified rims. At the terminal unpushed comparison any
coincidence off the axes and outside the short parts or replacements
would be one of the excluded relations with σ=1. On a short part
or replacement the separation is strict, including during linear
interpolation to the modified target. On an axis of a strip the
other endpoint is nonzero. We can thus switch to the right push
of βĒ or αF̃ by compact avoidance. The corrections in restoring
the original rim vanish by §3 at exactly the targets specified in
the strip calculation. Each restored map extends without a zero
through its original strip, so has winding zero. This forces
D(U,V′)=D(U′,V), contrary to §4.

## 6. One varying acute endpoint

We have a long component with both signs. Join the two samples
inside it. A sufficiently small contraction of the path toward
the box center puts it in the interior, retaining d>h₀ and the
two strict signs by compactness. Apply [ProductSigns](../SquarePeg/ProductSigns.lean)
to the corresponding open connected component there.

* Either an open rectangle of long chords consists entirely of
  H zeros,
* or across a whole open interval of one coordinate the same two
  values of the other coordinate give opposite strict signs, with
  the entire intervening rectangle still long.

For the second alternative, in a small box containing both signs,
cross the open row projection of negative samples and the open
column projection of positive samples. Any nonzero at the cross
gives the claimed test by continuity. If no small box has both
signs, the interiors of the two weak signs cover the component
and overlap by connectedness, giving a rectangle of zeros.

In the first alternative use a smaller compact rectangle. In the
second restrict the varying coordinate to a nondegenerate compact
subinterval and apply [root projection](../SquarePeg/RootProjection.lean)
between the two fixed samples. This gives the asserted compact
connected set of genuine H triangles covering the whole subinterval.
If squares are excluded, G is nonzero throughout this connected
set and has constant strict sign. Reflection gives the assertion
for G with H as the other residual. The choice of varying endpoint
and the sign of the other residual may differ for the two families.

## 7. Review and remaining task

The component assignment, lifted inequalities and product test
are Lean deductions. The cap lifts, Jordan chart motions, degree
calculations and their application to the curve are paper arguments.
Degree and Euclid independently checked the weak signs, bare reference
target, cut perturbations and backward corners. There is no general
local consequence giving a common diagonal, as shown by the
[spiral test](2026-12-16-c4-spiral-test.md). A further implication
using the global selection on the same curve is needed. C4 and
ROOT remain open.
