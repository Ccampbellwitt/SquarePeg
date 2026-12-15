# C4-G · Exterior phase forces separated returns in farthest disks

This paper-level argument complements [aligned incidence](2026-12-14-c4-aligned-incidence.md).
It uses the relative phase obstruction on the **same** compact family.
It applies to an exterior missing edge only when that edge has nonzero
relative class. The last section also applies to an essential genuine
leg. Neither result asserts a square or resolves C4.

## Statement

Write Γ for a Jordan curve, Ω for its bounded complementary domain and
E = ℂ ∖ Ω for its closed exterior in the finite plane. Use a continuous
extension αₑ of the positive boundary coordinate α to E with values in
the unit circle, obtained by exterior Schoenflies radial projection.
Use turns and write e(u) = exp(2πiu).

Let K be compact metric with closed collapse set Z and continuous
V: K → Γ, Q: K → E agreeing on Z. Suppose

    F = αₑ(Q)/α(V)

has no continuous real lift zero on Z. For a nonempty compact connected
metric space T take any continuous centers c on K × T satisfying

    R(c) = max{|Y−c| : Y ∈ Γ},
    max(|V−c|, |Q−c|) < R(c).

Write D for the **open** disk of center c and radius R(c) at the
configuration in question. Then the closed set S of pairs in K × T
where V and Q are in different components of E ∩ D has a connected
compact component projecting onto all T. This does not give a section.
For one disk choice it gives at least one separated configuration.

## Exterior paths and their canonical increments

The set E is locally path connected by Schoenflies, hence components
of E ∩ D are path connected. Every loop in E ∩ D has zero degree
under αₑ. Indeed its compact image lies in a smaller concentric
disk, so a point of Ω sufficiently near a farthest boundary point
is outside that smaller disk. The loop has index zero there by
contraction inside the smaller disk. The angular map about this
interior point and αₑ have identical degree on every exterior loop,
since E retracts onto Γ and both have boundary degree one.

On the complement J of S choose any path in E ∩ D from V to Q.
The increment f of the lifted αₑ along it is independent of the path
by the loop calculation. Thus e(f)=F and f vanishes on Z × T.
Moreover J is open and f continuous there. A fixed joining path
stays strictly inside all nearby disks by compactness and continuity
of R (which is 1-Lipschitz). At its ends choose small relatively
open path-connected neighborhoods in E, contained in the nearby
disks, on each of which αₑ has a continuous argument. Join the
varied endpoints to the fixed ones there. The two extra increments
are differences of continuous arguments and tend to zero. This
also proves that S is compact. If S were empty the lift on one
slice would contradict the hypothesis.

## One component for every parameter

Suppose no component of S projects onto T. Partition S by chains
of steps shorter than 1/n in a compatible metric. These are finite
clopen partitions by compactness and refine with n. The nested
pieces through a point intersect in its component. Indeed a split
of the intersection into two separated compact sets would trap
a sufficiently late piece in two separated neighborhoods meeting
both, contradicting its chain property. Each piece contains the
component by clopenness. Thus every point lies in a clopen piece
missing a fiber, by compactness of that fiber. A finite subcover
and common refinement give a partition S₁,…,Sₖ into clopen pieces
each missing a slice K × {tⱼ}.

Choose continuous nonnegative weights ηⱼ summing to one on K × T,
equal to the corresponding unit vector near Sⱼ. For instance choose
continuous cutoffs with disjoint supports equal to one near the
respective compact pieces and add the unused weight to the first.
On J form Gⱼ = e(ηⱼ f). Extend it by F on Sⱼ and by 1 on the other
pieces. This is continuous since these same formulas already hold
on J near each piece. Each Gⱼ is 1 on Z × T and their product is F.

On the missed slice Gⱼ has a relative lift given by ηⱼ f on J
and zero near the other pieces. Relative liftability is locally
constant in T because uniformly close slice maps differ by a
quotient with a principal argument zero on Z. Connectedness gives
liftability on every slice. Adding the lifts on any one slice
contradicts the choice of F. This proves the assertion, using the
same relative-class principle as the
[connected incidence sweep](2026-12-14-c4-connected-leg-incidence-sweep.md).

## Common farthest points and uniform interior penetration

Fix a separated configuration and let L = Γ ∖ D be its farthest set.
Every component of E ∩ D meets Γ, by following a segment from an
exterior point toward V up to its first boundary hit. Two points
of Γ ∩ D are in the same such component exactly when they are in
the same arc component of Γ ∖ L. Sufficiency follows along that arc.
Otherwise choose one farthest point on each of the two open boundary
arcs between them. In E compactified by infinity, a closed Jordan
disk, the outward radial rays from these farthest points joined at
infinity form a proper crosscut. Except at the endpoints these rays
lie strictly outside the closed disk of radius R(c). Thus the
crosscut separates the two points in the compactified exterior
and misses E ∩ D, proving necessity.

In particular L contains at least two points. The Q component meets
Γ in one open arc with two distinct farthest endpoints, neither
equal to V. These **same two points** separate V from every genuine
contact connected to Q inside E ∩ D, one on each boundary route.
Any path from V to Q in D must enter Ω. If Q is strictly exterior,
its last boundary hit exists and is in that common arc. For Q
genuine the final contact is Q itself.

For every fixed positive margin ε there is a uniform ρ>0 over S
such that every compact connected set containing V and Q inside
the closed disk of radius R(c)−ε contains a point of distance at
least ρ from E. Otherwise take convergent configurations and a
Hausdorff-convergent subsequence of the compact sets in one common
large closed disk. The limit remains connected, contains the two
limiting endpoints, and lies in E inside the limiting open disk.
This contradicts separation at the limit. This includes all paths
with that margin. No uniform bound is claimed as ε decreases to zero.

## Application to a missing edge and to genuine legs

Take a square with genuine V,H,U and remaining vertex Q in cyclic
order V,H,U,Q. Thus H is opposite Q. Write s=|V−Q| and assume
Q strictly exterior away from collapse. For any compact connected
parameter set of real λ and τ ≥ 0 (λ of either sign), use

    c = V + λ(Q−V) − τ(H−V).

At positive scale the genuine points H,U give

    R(c)² ≥ s² ((1+τ)² + max(λ²,(1−λ)²)).

The **whole closed diameter disk** of VQ lies strictly inside D.
Indeed writing u=|λ−1/2| and v=√(u²+τ²), its farthest distance
from c is s(v+1/2). After division by s² the lower bound above
exceeds (v+1/2)² by 1+2τ+u−v ≥ 1+τ. At collapse c=V and the
singleton also lies strictly inside D. Compactness gives a uniform
positive margin for this parameter family. In particular the
straight edge VQ and the minor quarter-circle arc from V to Q
on the square circumcircle both qualify, since the latter lies
in the diameter disk by the inscribed angle theorem. On the same
separated configuration both penetrate Ω uniformly and their
last genuine contacts have the common farthest endpoints above.
The two last contacts are distinct, since the open paths are
disjoint. For c=V any such last
contact X has both boundary routes from V of diameter at least
R(V) ≥ √2 s, while |V−X| ≤ s and the straight-edge contact has
|V−X| < s.

For essential genuine AH use V=A, Q=H in the abstract theorem,
with c=A and the remaining genuine B giving R(A) ≥ √2 |A−H|
at positive scale. Thus both boundary routes from A to H reach
the farthest circle for some triple, and every path in the
diameter disk has the uniform interior penetration property.
No exterior missing-edge assumption is needed for this application.

If centers escape to infinity along separated witnesses, pass to
a subsequence with c/|c| tending to a unit vector n. All limiting
farthest points minimize the projection onto n on Γ, by expanding
the squared distances and dividing by 2|c|. There is a sharper alternative for λ=0 and τ tending to
infinity
along separated witnesses. Either a subsequence collapses, or one
can obtain a genuine support segment parallel to VQ in the limit.
Indeed in the absence of collapse take a limiting configuration
of positive side s. Then n points opposite H−V. Each of the two
limiting farthest points is at projected height at least s above
the line VQ toward H, by comparison with H. Pass also to a limit
X of the last contacts on the straight edges. This point lies
on VQ. It cannot equal V, since otherwise the shorter parameter
arc from V to the varying contacts shrinks in diameter by Jordan
injectivity, yet contains a farthest point. The two limiting
farthest points are distinct for the same reason, since each
boundary route between the varying farthest points contains V
or the varying contact, at positive limiting distance from the
support line. Their segment lies on the boundary of the convex
hull, without any claim that its interior lies on Γ.

The theorem for compact parameter sets gives no uniform exclusion
of collapse as τ increases. The [wedge and cusp example](2026-12-14-c4-aligned-obstructions.md)
also cautions that local obstruction to loop avoidance need not
supply the essential relative phase used here. The connected localization step is proved in
[PhaseLocalization](../SquarePeg/PhaseLocalization.lean) by binary
splitting. Exterior path increments, crosscuts and metric estimates
remain paper-level. See also the [signed strip application](2026-12-15-c4-separated-band.md).
