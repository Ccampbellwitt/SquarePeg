# C4 · Two strict signs across a change of label

**Paper theorem.** We strengthen the [first-hit obstruction](2026-12-15-c4-straddling-diagonals.md)
to require only one of the two side conditions away from the axes.
This excludes **accumulating** as well as isolated changes under the
simultaneous failure hypotheses of [§7 of the moving anchor argument](2026-12-15-c4-moving-acute-anchors.md#7-both-endpoint-directions-at-a-change-of-label).
The argument allows arbitrary radial returns.

## 1. Local theorem and consequence

Take two short arms of an oriented Jordan curve Γ meeting at 0,
incoming E and outgoing F, both parametrized **away** from 0.
The left domain can be the exterior. Write α=(1+i)/2, β=(1−i)/2,
and use signed distance ρ positive on the left. Put

    G(u,v) = ρ(βE(u)+αF(v)),    H(u,v) = ρ(αE(u)+βF(v)).

Suppose G≤0≤H on both axes, i.e. when at least one parameter
is zero. Then on every sufficiently small positive parameter
rectangle 0<u,v<b there is a point with G>0 and a point with H<0.
The points can differ. This local statement needs no square exclusion.

Here is the application under square exclusion. At the limit of
the **actual-sign** selection in [§5](2026-12-15-c4-moving-acute-anchors.md#5-recovering-signs-without-identifying-the-two-selections),
arbitrarily nearby and with arbitrarily small positive gaps, there is
a common acute endpoint with one of the following strict lists.

* G and H with opposite missing signs, with no prescribed gap order.
* G,H,G or H,G,H with one and the same missing sign on all three.

In each list the common parameter is either initial throughout or
terminal throughout. Every test has a strict crossing interval,
and the intervals are strictly separated and ordered by gap.
The signs are those of the **other** residual at a crossing.
The conclusion persists on an interval of common parameters, so
one has a compact connected family of simultaneous genuine triangles
as in [§1](2026-12-15-c4-moving-acute-anchors.md#1-what-is-forced).
No single order class for the triangles is claimed. The second acute
parameters differ. C4 and ROOT remain open.

## 2. Comparing two first-hit radii

For the local theorem assume H≥0 throughout the closed box, shrinking
it first. Reflection without changing parameter order exchanges the
predictions and the two domains, so excluding this case suffices.
We use G≤0 **only on the axes**.

Use real argument lifts e,f in degrees on the positive arms. A radius
subscript on E,F means the first point at that radius, and on e,f
the angle there. At every sufficiently small r normalize

    eᵣ−fᵣ = δ(r) ∈ (0°,360°).

One choice works for all r. The vector E−F has a lift on the
parameter rectangle minus its origin. Going from the E axis to the
negative F axis on the outer two edges of the first-hit rectangle
changes the angle by strictly less than 180° in absolute value.
In fact each edge stays in the open positive half-plane about its
axis vector, by the first-hit norm bound and distinct corner points.
Thus the change is fᵣ+180°−eᵣ with one fixed choice of the two
arm lifts. This is [§5 of the first-hit argument](2026-12-15-c4-straddling-diagonals.md#5-order-cannot-reverse-even-with-returns).
We use the same edge estimate for other pairs of paths, always
checking whether their endpoint vectors agree.
[FirstHitAngle](../SquarePeg/FirstHitAngle.lean) proves the strict
bound for continuous edge lifts agreeing at the corner, in radians.

Fix r and put r′=r/√2. Suppress r in the angles and use primes
for r′. By [the cap argument](2026-12-15-c4-straddling-diagonals.md#2-two-first-hits-and-the-side-of-a-cap),
the closed counterclockwise arc from f′ to e′ contains e+45° and
f−45°. The complementary closed arc contains e−45° and f+45°.
Indeed the four axis paths stay in the specified closed domains
and first reach radius r′ at those directions. In particular

    e−f′, e′−f ∈ [−45°,45°] modulo 360°.

From e−45° to e+45° counterclockwise one must pass the right-to-left
endpoint f′, and from f−45° to f+45° the left-to-right endpoint e′.
A passage at either endpoint of these intervals counts.

At least one of the two **lifted** differences is ≤45°. Otherwise
both are ≥315°, so δ(r)+δ(r′)≥630°. This requires δ(r)>270°.
But then [the reflected axis comparison](2026-12-15-c4-straddling-diagonals.md#4-the-forced-reversal)
gives δ(r′)≤450°−δ(r). Explicitly the short arc from e−45° to
f+45° containing f−45° and e+45° contains both left samples strictly
inside. The right cap must contain the other arc. This proves
the bound.

If necessary reverse the parameter **and** conjugate the plane.
This preserves the left and right assignments and each residual,
replacing e,f by −f,−e. We can therefore assume

    e−f′ ≤ 45°.

## 3. The three-variable comparison

Take a small oriented Jordan chart around zero, with the curve
horizontal, the outgoing direction to the right and the left
domain above. Shrink the entire parameter box before choosing r
so that all images used for side comparisons are in a compact
part of the chart. On this box the two images

    αE(u)+βF(v),      αF(t)

are in the closed left and right domains respectively. Subtract
and divide by α to obtain

    D(u,v,t) = E(u)−iF(v)−F(t).

D admits uniformly close nonvanishing approximations on the
whole box. Move the two images a small distance into their
respective open sides in the chart and take the same scaled
difference. Consequently any two zero-free paths in the box
with the same ordered endpoints have the same argument change
for D. Indeed each approximating map has a lift by contractibility,
and on the compact paths its quotient by D tends uniformly to 1.
The principal argument of this quotient gives the error in the
changes. This uses separate perturbations of the two images.
[approximation_lift](../SquarePeg/AvoidingLift.lean) gives the common
lift on the union of the two paths directly from the approximation
hypothesis. The construction in the Jordan chart is on paper.

Set X=Eᵣ and P=Fᵣ′ with first times U,V. Go from (U,0,0)
to (0,V,V) as follows.

1. In v=0 pass from X to −P via the E axis down to radius r′
   and the first-hit rectangle for E−F at r′. The change is
   f′+180°−e.
2. With u=0 and t=V increase v to V. The change from −P to
   −(1+i)P is 45°, since P+iF(v) has positive dot product with
   P, including at the endpoint.

The total f′+225°−e is at least 180°. In the plane v=t the two
outer edges at radius r for E and (1+i)F have the same parameter
endpoints. Unless their corner is zero they give a change strictly
between −180° and 180°, a contradiction. Hence

    X=(1+i)P,    βX=P,    X/2=αP ∈ Γ.

The last inclusion follows because the two images with opposite
closed sides coincide at (U,V,V). It does not say X/2 is a
first hit. This configuration alone is insufficient for a square.
For example the triangles with diagonals (0,X) and (0,P) have
right vertices P and X/2 respectively and share just one acute
endpoint.

## 4. First hits measured backwards

Starting from X and P, run the two arms **backwards in their
outward parameters**. At small distance R let u_R and t_R be
their respective first times in this traversal. Define

    a(R) = arg((X−E(u_R))/X),     b(R) = arg((P−F(t_R))/P).

Both arguments are principal and strictly between −90° and 90°.
Every earlier point has strictly smaller norm about zero than
the original first hit. This also controls the arguments along
the full earlier segments, even if the backward first-hit times
jump with R.

Keep v=V. Compare (U,V,t_R) to (u_R,V,V). Here

    D = (P−F(t)) − (X−E(u)).

On the two outer edges of the backward first-hit rectangle this
again has change strictly between −180° and 180° unless the
corner vanishes. For the same endpoints use this zero-free detour.

| Parameter movement | Argument change |
|---|---:|
| t from t_R to 0, D=P−F(t) | −b(R) |
| v from V to 0, D=X−iF(v) | 45° |
| In v=0 from X to −P as in §3 | f′+180°−e |
| v from 0 to V with u=0 and t=V | 45° |
| u from 0 to u_R, D=E(u)−X | a(R) |

The second line uses the positive half-plane about X since
|P|<|X|. The first and last lines use the strict half-planes
just proved. The total is at least 225°+a(R)−b(R), by §2.
Thus b(R)>45°+a(R) if the corner is nonzero. At a zero corner
the two displacements agree and X=(1+i)P, so b(R)−a(R) is
45° modulo 360°, hence exactly 45°. In both cases

    b(R) ≥ 45°+a(R).

## 5. The sign of the exchange

Use the other difference

    J(u,t) = βE(u)−F(t).

The first point stays in the closed right domain and the second
is on Γ. Push the first slightly into the open right domain
in the chart. This gives a nonvanishing map on the full rectangle.
For the pushed difference the change along

    (U,0) → (0,0) → (0,V)

tends to **−180°**. The unperturbed path passes through zero,
so this sign requires proof.

The ordered pair goes from near (P,0) to near (0,P). In chart
coordinates let the first path instead go from P to 0 on the lower
semicircle of diameter [0,P], and the second from 0 to P on the
upper semicircle, with equal angular speeds. These descriptions
use the chart images of 0 and P. Take the chart rectangular with
room for both semicircles by choosing r small. With the same
downward push on the first semicircle, straight interpolation
in the chart deforms the original pushed pair to this pushed pair
with endpoints fixed. Its first point remains strictly below,
the second on or above the line. The differences in the **physical
plane** therefore have identical changes. Now let the push go to
zero. The semicircle pair stays separated, so its change converges
to that of the unpushed pair.

To compute this last change in the physical plane repeat the path
with the two point roles exchanged. The difference on the second
half is the negative of the first, so the change doubles. Over
the full loop contract the second point radially to the chart
center of the circle while keeping the first on the circle.
There is no collision. The first point runs once clockwise about
that center, with winding −1 also in the physical plane by chart
orientation. Thus the original change is −180°.

## 6. The scale contradiction

Put S=R/√2. Compare (U,t_S) to (u_R,V) for J. Starting at
(U,t_S), retract t to zero, follow the exchange of §5, then
increase u from zero to u_R with t=V. The first and last pieces
have zero-free unpushed differences P−F(t) and β(E(u)−X).
Thus the limiting pushed change on the detour is

    −b(S) − 180° + a(R).

On the two outer edges of the backward rectangle the vectors
being compared are P−F(t) and β(X−E(u)). Each has first radius
S at its corner time. If the corner is nonzero, the unpushed
edge change is strictly between −180° and 180°. It equals the
limiting pushed change by contractibility and uniform convergence
on these edges. Hence a(R)>b(S). At a zero corner the equality
of vectors and βX=P give a(R)=b(S) directly. Combining with §4,

    b(R) ≥ 45° + b(R/√2).

This holds for every sufficiently small R at the **same** X,P.
Four iterations contradict −90°<b<90°. This proves the local
theorem, with no passage through a zero of an unperturbed lift.

## 7. Accumulating changes of label

Assume the conclusion about strict lists in §1 fails in some
neighborhood and gap range. Shrink the chart so that every chord
is in range. In particular no strict alternating triple occurs,
since if its three signs were not all equal it would already
contain an opposite-sign pair of different kinds.

Apply [§7 of the moving anchor proof](2026-12-15-c4-moving-acute-anchors.md#7-both-endpoint-directions-at-a-change-of-label).
Here u<v denote the two increasing endpoints, so G,H use the same
coefficients with γ(u),γ(v) in place of E,F. Normalize the lift
θ of G+iH in **quarter turns** so the two labels of chords with
G>0>H are 0 and 1. A label j means 4j−1<θ<4j. A position belongs
to L or R if arbitrarily near it there are whole chords of label
0 or 1 respectively. These closed sets cover the chart and
T=L∩R is nonempty. Every increasing chord between L and R in
either order has θ in [1,2]. This includes every chord incident
to a point of T. Write L°=L∖T, R°=R∖T. Each endpoint of a
strictly labelled chord is in the corresponding exclusive set.
Indeed an opposite label arbitrarily near that endpoint contradicts
the row or column bound, since the strict test persists on an
open interval of endpoints. Thus T has empty interior.

We claim that **every** chord strictly straddling a point of T
with both endpoints in L° has H≥0. With both endpoints in R°
it has G≤0. Here a gap of a label means a component interval
of its exclusive set.

Suppose u<v are in L° with a point p of T strictly between them and
H(u,v)<0, writing both arguments as endpoints here. Take a small
open neighborhood U of u inside L° retaining this inequality with
v fixed. Between U and v choose a whole gap V of label 1. To see
this, there are whole chords of label 1 arbitrarily near p. Their
endpoints are in the interior of R by openness of the strict tests
G>0>H. This interior is disjoint from T, since an interval in R
cannot contain a whole chord of label 0 by the same endpoint
comparison. The gap containing such an endpoint cannot extend
across U or v.

At a dense set of starts x in U there is a chord of label 0
ending before V, since each subinterval contains a whole labelled
chord. For these x the lift on the row lies in [−3,2], and
θ(x,v)<0 by H(x,v)<0. Throughout V it is in [1,2]. If θ(x,y)>1
for even one y in V, travel along the row from the first labelled
sample through y to v. There are three strictly separated crossings
of levels 0,1,0, giving H,G,H. This is forbidden. Thus θ=1 on
the entire rectangle U × V by continuity. In particular

    βγ(x)+αγ(y) ∈ Γ      (x in U, y in V).

Fix x in U. The image of V in this display is a simple subarc of
Γ. Taking distinct xₙ approaching x translates this entire image
into Γ by nonzero displacements β(γ(xₙ)−γ(x)) tending to zero.
Pass to a limiting unit direction. The [strip argument](2026-12-15-c4-four-roles.md#4-ruling-out-every-pinned-pair)
forces **every** oriented secant of the image to be parallel to
that direction. Either strict determinant sign would give a
translated point off the boundary on a fixed compact subarc.
Therefore γ(V) is straight. This inference uses the same sequence
for the whole open gap.

A straight gap is impossible. At its left endpoint in T rotate the
outgoing straight ray to angle 0. At any sufficiently small radius,
let f be the first outgoing hit relative to the endpoint. The axis
paths to βf and αf must first reach the smaller circle of radius
r/√2 on the closed left and right arcs respectively. The outgoing
hit on this smaller circle still has angle 0. Thus δ(r/√2) must
be at least 315° and at most 45°, a contradiction. This proves
H≥0 for L° straddles. For R° straddles interchange the labels
and replace θ by 3−θ. Now G>0 gives θ>3 in the original strip
[1,6]. The intervening opposite gap forces θ=2 there, hence
H=0 on the rectangle, with α and β exchanged. The same translation
and cap proof applies.

Choose a component interval of L° with an endpoint q in T inside
the chart. Such an interval exists since there are whole chords of
label 0 arbitrarily near a point of T. At q the two axes have
G≤0≤H. One arm is entirely in L° off q. Thus H≥0 on **all**
sufficiently small straddles, by the claim for L° and the original
comparison for the other endpoints. This contradicts the local
theorem at q, whether or not changes accumulate on the other arm.

The proof does not exclude a return across levels 0,1,0 when
only opposite pairs are forbidden. All three crossings can have
positive missing sign. Nor does a positive scale for each strict
list give one uniform scale along a sequence approaching collapse.
Finding a full diagonal match or a connected family of genuine
triples with a change of missing sign away from collapse remains open.
