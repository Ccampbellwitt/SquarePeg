# Two exterior marks on one open sheet

**Paper argument.** Use the gap from the
[support winding proof](2026-12-16-c4-support-winding.md#filling-the-pocket)
and the coordinates of the
[exterior barrier](2026-12-16-c4-exterior-barrier.md). Fix the
support Q=0, normal 1, width W, opposite gap J and sign σ.
The closed Jordan disk is in −W≤Re z≤0, the ends of J have real
part −W and its interior has strictly larger real part. Throughout J
we have −Re z≥δ>0. Write ρ for a continuous defining function positive
inside, and d(z)=dist(z,Γ). Assume square exclusion. The input is the
odd positive-ray degree of

    (ρ(B),ρ(M)),   B=P+σi(C−P),   M=C+σi(C−P)

at P=Q along J. All degrees below can be taken modulo two.
Interchanging the two tests has no effect on this parity because
both end values avoid the closed first quadrant. Use signed
distance for ρ. The odd choice is available from
[paired_contacts](../SquarePeg/PairedSweep.lean) with the
external odd winding theorem.

## 1. A proper two-dimensional map

Let D be the bounded open pocket between J and the opposite support
segment. Enlarge D to D' by replacing the segment by a simple cap
strictly in Re C<−W except at the ends, for example a semicircle.
Then D' is an open Jordan disk in the exterior of Γ. Here is
why additional contacts with the open segment are impossible.
Within the closed support strip with J removed, D together
with the open segment is both open and closed. At each point
of the open segment a sufficiently small disk avoids J, and
its inward half belongs to D by local separation. The rest
of the boundary of this union is in J. The complementary
open arc of Γ is connected, includes Q, and misses J. It lies
outside this union. Hence the closure of D' meets Γ exactly
in J. The linear bound −Re C≥δ holds on the whole closed disk.

Regard the *actual* ordered B,M as coordinates in Γ². Recover

    P=B−σi(M−B),     C=P+(M−B).

In particular B,M determine both other marks with no lift choices.
Put H={Re P≥0}. On the compact set

    X={(B,M) : P∈H, C∈closure D'}

we have

    −Re M=−Re C−Re B+Re P.

Consequently C∈closure D and for Re P>0 even the straight edge
is impossible. Also |M−B|=|C−P|≥δ. Every distance between distinct
square vertices is therefore ≥δ. At C∈J, P stays uniformly away
from Γ by square exclusion and compactness. At C off J, C is
strictly exterior. Neither B nor M can equal P or C.

There is one connected open subset Ω of the ordered-pair cylinder
of B,M on which Re P>0 and C∈D, with

    U=(P−Q)/d(C) : Ω → {Re w>0}

proper of odd degree. In particular it is onto and Ω is path
connected. This statement concerns the marked pair itself, with
no regularity of the projected curves.

Proof. First use the entire open domain O defined by Re P>0 and
C∈D'. On O the map U is proper. At a limit over a
compact set of targets, d(C)=0 would give C∈J and P=Q, forbidden. Hence d(C)>0
and Re P>0. The domain is an open surface in Γ². Its connected
components are open and relatively closed, and their restricted
maps are proper.

For any w in the open half-plane set P=Q+w d(C) and take the
two real tests as a function of C on D'. On J these are exactly
the initial tests. On the cap interior the closed first quadrant
is impossible by the depth identity, since both B,M would have
to belong to the closed Jordan disk. At the ends of J, P=Q and
the closed first quadrant would force both B,M onto the respective
supports, violating square exclusion at the anchor Q. The disk degree is odd by
boundary winding, counting intersections with the positive ray.
This argument works even for w tangent or zero, and includes any
straight-segment zeros in the interior at these latter targets.

Here is the transfer to the actual pair coordinates. Write
L(P,C)=(B,M) for the invertible real linear map above (Q=0).
In variables (P,C) use the four residuals

    (P−w d(C), ρ(B), ρ(M)).

Use the open set C∈D', P arbitrary, localized around the compact
zeros. Changing coordinates to (P−w d(C), C) is a homeomorphism.
Setting the first coordinate equal to zero in the last two tests
preserves all zeros in this homotopy, so by the product formula
the degree equals the disk degree just computed. Instead apply L
and use an annular Jordan collar of Γ in each variable B,M.
Such collars exist by Schoenflies. Let b,m denote the curve
coordinates and r,s their signed collar coordinates positive
inside. The last two tests can be linearly homotoped to r,s
without changing the zero set. In the first test retract the
collars to b,m, since the last two tests force r=s=0. These
homotopies can all be localized to a relatively compact open
neighborhood of the zero fiber in the collar product, with
closure in C∈D', Re P>0. In these coordinates take a smaller
product neighborhood over the compact fiber and apply the
product formula. On the zero section the first test equals
d(C)(U−w), removable by positive scaling. Thus the proper degree
on O is odd, using mod-two manifold degree in the collar charts.
Equivalently one may partition by clopen pieces of the fiber and
use the disk degree with the corresponding isolators throughout.

Only finitely many components of O meet one fixed fiber since
they are open and the fiber is compact. Each component degree
is constant throughout the open half-plane by properness.
Additivity therefore selects an odd component Ω as claimed.

## 2. Feedback, prescribed paths, and tangent transfer

On the *same* Ω any continuous feedback w(B,M) ranging in a compact
subset of the open half-plane is attained, i.e. U=w(B,M) somewhere.
Interpolate to a constant, using properness over the compact convex
hull and degree invariance. By approximation this works for any
continuous bounded feedback on closure Ω into H, with an answer
in closure Ω and d(C)>0, because U bounded excludes C∈J.
For example any fixed unit direction v in H and any prescribed
positive ratio |P−Q|/d(C) are possible on this sheet or its
tangent boundary. At a tangent answer P may itself be on Γ.

For a continuous path w:[a,b]→{Re w>0}, a compact connected subset
of the pullback in [a,b]×Ω meets both end fibers. Otherwise compact
quasicomponent separation splits the pullback into clopen pieces
separating the two end fibers. The piece containing the initial
fiber has constant localized degree along the interval by excision
and homotopy invariance, impossible at the empty final fiber. The
same proof works for a continuous homotopy of compact-range
feedbacks.

In particular set w_j(t)=1/j+it, −j≤t≤j. Project a spanning
continuum onto the marked pairs and take a Hausdorff convergent
subsequence in closure Ω. The limit is a continuum entirely over
Re P=0 since d(C) is bounded. Its two endpoint limits have
d(C)=0 since P is bounded, hence C∈J, and P is then uniformly
separated from Q. They give opposite signs of Im(P−Q).
Every finite t is attained with P=Q+it d(C) on this same
continuum by taking limits at that t. At t=0 this gives an
actual Q with two genuine B,M and C strictly missing in the
closed pocket. Throughout, the two genuine contacts remain
marked and separated. This transfer does not require a simple
path or a continuous selection of individual roots.

More generally a path joining two distinct directions at infinity
in H can be approximated on expanding compact intervals by paths
inside the open half-plane, and the same argument gives a single
compact connected transfer in closure Ω. The limit lies over the
given path's finite image or its prescribed limits at infinity
provided there is no other accumulation there. In particular
the approach directions of both ends can be chosen independently.

## 3. Moving the actual anchor toward the gap

There is also a transfer outside H, where loss of a mark has
an explicit angular restriction. Put x=−Re, y=σ Im, so in these
coordinates multiplication by σi acts by (x,y)↦(y,−x).
Write a,b for the y coordinates of the two opposite endpoints
of J. For this argument enlarge D using a parallelogram beyond
the opposite support, bounded by the two parallel rays

    C=(W+r,e−r),   e∈{a,b},    0≤r≤W+1,

and their far connector. Denote the enlarged open disk by E.
Section 1 still applies for this cap. Its closure meets Γ only
in J.

Move P continuously on Γ from Q along the closed complementary
arc to either chosen endpoint A, keeping P off J until the
final time. This path is not required to be monotone in height.
Write P=(p,u). Keep B,M on Γ and C in closure E. Then one
compact connected family starting at the initial missing-C
fiber meets at least one of these three sets.

* a genuine three-mark configuration with C on one of the
  open cap rays, at some time, possibly the final time.
* total collapse at the chosen endpoint A.
* a genuine terminal triple with P=A and C∈E.

Indeed the starting disk degree is odd, and throughout the
sweep C∈J forces P=C by square exclusion. At the far connector
x(M)=x(C)+x(B)−p>W is impossible. At the final time P=A may
give genuine triples with C elsewhere. In this third case
y(C)−y(A)≤0 since x(B)=W+y(C)−y(A)≤W.
The connected assertion follows by separating the starting
fiber from the union of all boundary and terminal zeros by
clopen sets if no component joins them. The starting piece
then has constant localized degree but empty terminal fiber.
All noncollapsed triples here have C strictly exterior.

At a cap exit, substitution gives the following restrictions.

    x(M)=W+e−u,      x(B)=p+e−u−r,
    y(M)=e−W+p−2r.

Therefore

    e≤u<e+p,          0<r≤p−(u−e),          y(M)<e.

In particular the moving anchor is in a prescribed 45-degree
wedge based on the Q-support line and another genuine mark
lies strictly below the corresponding endpoint. At any such
exit the side |P−C| is at least r. Neither these restrictions
nor the transfer rule out arbitrarily small side lengths near
the final endpoint. No inference of a genuine square is made.

## 4. Crossing the anchor support in every direction

A stronger open sheet uses the infinite cap, i.e. add the entire
outward strip x(C)≥W, a<y(C)<b to D (reorder a<b). Include the
open seam. Denote this open domain by T. Its only finite boundary
consists of J and the two rays x(C)=W+r, y(C)=e, r≥0,
e=a or b. On either ray d(C)=r exactly by the strip constraint
and the corresponding actual endpoint.

On actual B,M with C∈T set U=(P−Q)/d(C) as before. Take now
the open domain with Re U>−1. This still excludes coincidence,
because P=C would imply B=M=C∈Γ. On the two rays away from J
the depth identity requires x(P)≥r=d(C), impossible at
Re U>−1. A bounded U excludes limits on J as before.
There is no escape to infinity since actual B,M determine
bounded P,C. Thus U is proper into Re w>−1. The proper degree
is odd by evaluation at one target Re w>0, where the fiber and
its local neighborhoods agree with §1. Component selection
gives a single open connected sheet of odd degree onto this
larger half-plane. The same compact-range feedback and
continuation conclusions hold. In particular one can prescribe any
direction at any ratio |P−Q|/d(C)<1, or take a continuous
P=P(C) along Γ with |P(C)−Q|≤k d(C), k<1, on T. In the latter
case the feedback w=(P(C)−Q)/d(C) has closure in the closed
disk of radius k. It produces a genuine three-contact square
with only C missing. Here P need not be exterior for general feedback.

At finite targets on Re w=−1 take limits from the open side.
Finite U excludes J, so the answer either stays in T or
hits a cap ray. In that exceptional case x(P)=r,
x(B)=0 and x(M)=W. Writing u=y(P) gives
u=e+r, y(B)=u−W and y(M)=e−W. This uses only support
inequalities and allows multiple contacts on either support.
