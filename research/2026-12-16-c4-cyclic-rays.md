# A moving interior probe on the short circumcircle arc

**Status.** Paper geometry using the [ordinary symmetric trapezoid
count](2026-12-16-c4-trapezoid.md). The [Lean calculation](../SquarePeg/CyclicRays.lean)
verifies the probe vectors, the two simultaneous radial bounds
and the physical leg comparison for the specified circular data.
Incidence, the degree transfer and crosscut arguments are on paper.
C4 and ROOT are open.

Assume the hypotheses of §1 of the chain paper. In particular Γ is positively parametrized, has bounded
component Ω, and is assumed square-free. At every fixed interior
forward gap from M to B the five-variable cut has odd mod-two
degree. We may keep the elegant selection throughout. The vertices
are in positive order Q,C,M,B on Γ. In direct similarity coordinates
based at Q, with C=1, they satisfy

    B=exp(iu),      M=1−exp(−iu),      π/3<u<π/2.

Only this symmetric path is used here. All distances below are
physical Euclidean distances.

The [triple circumcircle calculation](2026-12-14-c4-twisted-physical-degree.md)
and the drafts on [angular incidence](https://github.com/Ccampbellwitt/SquarePeg/pull/216),
[support corridors](https://github.com/Ccampbellwitt/SquarePeg/pull/217)
and [short-leg crosscuts](https://github.com/Ccampbellwitt/SquarePeg/pull/219)
motivate these tests. Here all four vertices are genuine at once,
the angular step varies, and the starting degree comes from the
ordinary trapezoid. We do not assume an essential triple continuum.

## 1. Incidence, including a moving probe

Write g for the forward gap M to B in turns. Every closed band
0<a≤g≤b<1 has compact root set for the four real shape equations,
by §1 of the chain paper. On their union let p be any continuous
function of the full configuration with values in a fixed compact
subset of Ω. Then some configuration has p on the **open minor
circumcircle arc from M to B**. Moreover if the probe depends
jointly continuously on a nonempty compact connected metric
parameter space, a compact connected family of incidences covers
that space. In particular this applies to sweeping a prescribed
compact connected subset of Ω.

Here is the degree justification. On the circumcircle the central
angular steps Q to C to M to B in the positive direction are

    β, β, γ,       β=π−u,       γ=2π−3β=3u−π,

and the final step B to Q is β. These follow from the inscribed
angle at Q and equality of the three repeated sides, or directly
from the perpendicular bisector of QC. In particular 0<γ<π/2.
The minor arc M to B has diameter |MB|, tending uniformly to zero
as g tends to either end. Parametrize this arc by angular fraction
t∈[0,1], writing its point as Z(t). On an ambient neighborhood
of any compact solution band the arc is continuous, for instance
using the same central angle γ and the actual directed chord MB.

Use the argument change ΔΓ about p along the positive curve arc
M to B. This is a continuous real function of the data, by lifting
the normalized direction along the parameter interval starting
with the initial direction divided out. If the minor arc avoids
p, define ΔZ by the same rule. Then

    I=(ΔΓ−ΔZ)/(2π)

is an integer. At sufficiently small g it is zero, since both
arcs are contained in a common small disk avoiding p. Near one it
is one, since the reverse of the small complementary curve arc
has the same change as Z and Γ winds once around p. Both assertions
are uniform for probes in a compact subset of Ω.

For precision, the ordinary shape equations have a compact connected
solution family joining the two cuts g=a,b for sufficiently small
a and 1−b. Otherwise clopen separation on the band leaves the
odd bottom cut alone, impossible by continuation of its localized
degree to the top. On such a family the integer just computed
already proves the incidence for one probe.

For connected parameter coverage use the following version, which
needs only the odd cut and clopen localization. On the compact band
of shape solutions crossed with the probe parameter space, remove
the incidence set. On the remainder I is continuous, and hence so
is the sign function taking −1 at I=0 and +1 elsewhere. Multiply
by the distance to the incidence set, extending by zero there.
This continuous scalar has strictly opposite signs at the two
cuts, and zeros exactly at incidence. It extends by Tietze to the
ambient compact band times the parameter space. If necessary
first restrict to a compact neighborhood of the selected shape
roots, away from all collision and shape boundaries. The open
gap and clopen elegance conditions allow a common such isolator.

For each parameter impose this scalar as the fifth equation.
Interpolate it linearly to g−(a+b)/2. No zero can escape at a
cut, or at the isolator boundary where the shape equations have
no selected roots. Thus the mod-two degree is odd, independently
of the parameter. By clopen component projection one connected
component covers all parameters. Indeed the index of a clopen
piece on each fiber is locally constant in the parameter by
compact isolation and ordinary small-perturbation invariance,
hence constant by connectedness. An index-detecting component
then meets every fiber as in the [degree component lemma](../SquarePeg/DegreeComponent.lean).
This argument only extends a real scalar. It needs no extension
of p to collapsed shapes or to nearby non-solutions.

## 2. Four directions and two long distances

Set φ=β/2, so π/4<φ<π/3. At incidence put

    m=|pM|,    c=|pC|,    q=|pQ|,    b=|pB|,    r=dist(p,Γ).

The four rays from p to B,Q,C,M in that order form an increasing
angular progression of step φ. Indeed on the positive circumcircle
the order from p is p,B,Q,C,M. The three intercepted arcs have
central angles β. Writing R for the circumradius, the distances
are 2R times successive sines with step φ, by the chord formula.
Consequently

    b+c=2 cos(φ) q,      q+m=2 cos(φ) c.

With k=2 cos φ>1 this gives

    q=(kb+m)/(k²−1),       c=(b+km)/(k²−1).
    min(q,c) ≥ min(b,m)/(k−1) ≥ r/(k−1) > (1+√2)r.

In particular the two long points are angularly separated by
strictly between 45 and 60 degrees. This supplies a simultaneous
test on four radial sections even if those sections have multiple
returns. A single p for which the two long directions are impossible
excludes square avoidance. The existence of a continuous choice
p=p(Q) in Ω with |p(Q)−Q|≤(1+√2)dist(p(Q),Γ) for every Q on Γ
also excludes it. This last test requires only one continuous
inward choice, with no infinitesimal regularity.

## 3. A directional support test

Let n be the unit normal from the short base MB toward QC, namely
−i(C−Q)/|C−Q|. The normal projections of Q and C beyond p
are equal. With τ the unsigned angular offset of p about the
circumcenter from the midpoint of the minor arc,

    0≤τ<π−3φ,    n·(Q−p)=n·(C−p)=R(cos τ+cos φ),
    min(m,b)=2R sin((π−3φ−τ)/2).

Their ratio is minimized at τ=0. Indeed cos τ+cos φ is positive
and equals 2 cos((τ+φ)/2) cos((τ−φ)/2). The logarithmic derivative
of the ratio in τ is

    [tan((3φ+τ)/2)−tan((φ+τ)/2)−tan((τ−φ)/2)]/2 > 0,

since τ<π−3φ<φ. Thus with κ=1+√2 and A=κ cos(π/8),

    n·(Q−p) ≥ r cos²(φ/2)/cos(3φ/2) > A r.

The last quotient is cos(φ/2)/(2 cos φ−1), increasing on this
interval (differentiate, or use x=cos(φ/2) and x/(4x²−3)).
For any continuous target p(n) in Ω some direction n therefore
satisfies

    hΓ(n) > n·p(n) + A dist(p(n),Γ),

where h denotes the support function. For any compact convex
nonempty P inside Ω the distance
to Γ need not be concave there. A choice maximizing n·p alone
up to ε is the unique maximizer of n·p−η|p|² for sufficiently small η>0.
It is continuous by compactness and uniqueness. Taking a limit
of the configurations (all targets in P and all gaps uniformly
protected) gives some direction with

    hΓ(n) > hP(n) + A dist(P,Γ).

The strict sign survives because the limiting shape is still
a genuine trapezoid in the open angular interval. The stronger
weighted maximization version applies whenever such continuous
approximate maximizers exist, for example when dist(·,Γ) is
concave on P.

## 4. A connected strip test

Take any nonempty compact connected P inside Ω and put
ρ=dist(P,Γ)>0. Work in coordinates with Γ in the rectangle
[x₋,x₊]×[0,w]. Put d=κρ. If w−ρ<d define

    α=arcsin((w−ρ)/d),       h=d cos α,
    H=d cos(max(π/8,α−π/4)).

In this range one of the following is necessary.

1. Throughout P the distance to one fixed longitudinal end
   is strictly greater than H.
2. Throughout P the distances to **both** ends are strictly
   greater than h, and w−ρ>Aρ.

In particular if P comes within h of both ends the two alternatives
are impossible. If w−ρ≤Aρ, coming within H of both ends suffices.
In alternative 1 the required bound can also be replaced by h
if h is larger.

Indeed on the connected incidence family covering P the vertical
components toward Q,C have absolute value at most w−ρ.
Both long rays have length greater than d. Therefore each has
a fixed nonzero longitudinal sign, absolute longitude greater
than h and angle with its chosen horizontal direction at most α.
If the signs differ, the two rays span a vertical direction and
at least one is within φ/2 of it. Thus w−ρ is at least
ρ cos(φ/2)/(2 cos φ−1)>Aρ. The two ends are each needed on
every fiber. If the signs agree and the rays straddle the common
horizontal direction, one has longitudinal component at least
ρ cos(φ/2)/(2 cos φ−1)>Aρ≥H. If instead both rays lie to one
side of that direction, one makes angle at most α−φ with it.
Its longitudinal component exceeds d cos(α−π/4)≥H. This proves
the assertions. These are necessary conditions under square
exclusion, with no assumption on how often the curve crosses
a horizontal or vertical line.

## 5. The endpoint problem for a shrinking target

For an elegant configuration, the index I at the physical point
Q (defined using just the two arcs avoiding Q) is zero. Indeed
the fixed-mark isotopy replaces the Γ arc M to B by the straight
side without encountering Q. The short circular segment lies
on the other side of the line MB from Q. The same holds at C.
Consequently an adaptive target in Ω satisfying

    |p−Q| < dist(Q, Γ[M,B] ∪ minor arc)

has index zero, including near the gap-one end. Such an interior
choice exists continuously on the positive-gap solutions. In a
Schoenflies disk chart move the preimage of Q radially
inward by a continuous positive amount small enough for the
displayed bound. For example bound the allowed amount from below
on each compact gap band by uniform continuity and use piecewise
linear interpolation of sufficiently small lower bounds on a
locally finite sequence of bands exhausting the open interval.
The amount can also tend to zero with |MB|. This explains why
simply sending the probe to Q faster than all the relevant
clearances destroys the jump. The compact-interior assumption
in §1 cannot be dropped by that argument.

There is nevertheless a **localized** consequence for probes tending
to Q. Fix any lower cut 0<g₀<1. On the compact elegant solution set
at that cut the distance from Q to the union of the two arcs has a
positive minimum. Thus for every continuous probe close enough to Q
at this one cut, and ranging over a compact subset of Ω above it,
the incidence conclusion, including the connected parameter version,
holds with g>g₀. The index is zero on this lower cut by elegance
and one near the upper end by compact interiority. Exactly the same
proof works with C in place of Q or with a continuous deformation
of probes keeping the lower index zero.

For instance let h be any Schoenflies parametrization of the closed
Jordan disk and use p_t(Q)=h((1−t)h⁻¹(Q)), 0<t<1. For every g₀
the four-ray obstruction is witnessed above g₀ for **all** sufficiently
small t, and for every compact interval of those t one may use
one connected family. In particular along a sequence with g₀ tending
to one and t tending to zero all four vertices are on a shrinking
parameter interval in order B,Q,C,M. The target defeats the inward
access test locally at these Q. The argument does not provide a
uniform φ margin from π/4 at this collapsing end.

## 6. A mandatory barrier and an exact physical cut

There is a stronger conclusion for **each** elegant configuration
with g near one. Fix a compact subset of Ω. Every path from Q
or C to that subset, open in Ω after leaving its initial point,
must meet the open minor arc. Indeed the index at Q and C is
zero, and it is one at every point of the compact set for g
sufficiently close to one. The path misses the positive Γ arc
M to B, including its endpoints. If it avoided the minor arc the
index could never change. The four-ray formulas therefore apply
to some point on every such path. This is a barrier inside the
actual Jordan domain even when the circular arc is not entirely
in the domain.

One can also prescribe exact distance from the chosen vertex at
the crossing. Fix g₀ and any continuous inward motion p_t(Q)
on Γ×[0,1], with p₀(Q)=Q and p_t(Q) in Ω for t>0. For every
sufficiently small s>0 there is an incidence at g>g₀ with

    |p_t(Q)−Q|=s,      s/√2 < L < s.

Here no continuity of first-hit times is assumed. Choose t₁>0
so small that the lower-cut clearance in §5 holds for 0<t≤t₁.
Take s less than the positive minimum of |p_{t₁}(Q)−Q|.
Choose 0<t₀<t₁ with |p_{t₀}(Q)−Q| uniformly below s. On this
closed t band the probes form a compact subset of Ω. Choose
the upper gap cut close enough to one for index one throughout.
Adjoin the variable t and the scalar |p_t(Q)−Q|−s to the
five-equation incidence degree. Homotope the angular separator
to the gap cut and the new scalar to t−(t₀+t₁)/2. Both have
the required strict face signs throughout, hence the product
degree is odd. This proves exact incidence. On the circle the
positive central angle from p to Q lies strictly between β and
β+γ=2π−2β≤π. Thus

    L < |p−Q| < 2R sin β = 2L cos(β/2) < √2 L.

The same product proof on a compact interval of admissible s,
using a common t band, gives connected coverage. One may instead
prescribe L=s by choosing the final probe distances greater than
√2 s and the initial ones below s. With the angular equation
still imposed, the interpolation from L−s to |p_t(Q)−Q|−s
has strict signs at both t ends by the displayed bounds.
Then continue as above. These statements hold also from C.
They do not prove that the crossing occurs at a previously
specified time t, or that the two choices of starting vertex
yield the same crossing.

## 7. Single crosscuts, separate bays and modulus

Fix a point o in Ω and take g sufficiently close to one.
Write J for the closed minor arc. Every component of J∩Ω
is an open crosscut, since the endpoints M,B lie on Γ and
the arc is simple. Call its two endpoints U,V. The short
parameter subarc of Γ between U and V together with the
closed crosscut bounds a Jordan disk. Its interior is the
component of Ω cut off from o, called the bay below. Indeed
the Jordan crosscut theorem gives the two disks, and these
short disks shrink uniformly as g tends to one. To see uniform
shrinkage, |MB| tends to zero, every endpoint lies on J,
the inverse parametrization is uniformly continuous, and the
curve itself is uniformly continuous. Each disk lies in the
convex hull of its boundary. Thus every such bay misses any
fixed compact interior set for all large enough g. No ratio
between the diameter of a bay and the length of its mouth
is asserted here.

Each of Q and C lies in the open boundary interval of at
least one such bay. For Q, start at a point of Ω so close
to Q that I=0 and join it to o in Ω. The initial point may
be chosen in a connected relative half-chart at Q missing
J, so a path to Q inside this chart misses J as well. The
rest of the path may be taken polygonal with finitely many
transverse intersections with the circle of J, by small
perturbations inside Ω. The endpoint o misses J. Since
I(o)=1, the number of crossings with J is odd. Each transverse
intersection changes I by one up to sign. This is the local
index change across a single smooth arc, since the Γ part
of the loop stays outside Ω. Thus one open crosscut is
crossed oddly. By the Jordan crosscut theorem its bay
contains the initial point, and Q lies in the open boundary
interval by the half-chart access path. The same proof
applies to C. This argument makes no finiteness assumption
on all components of J∩Ω.

The alternatives are as follows.

* One bay has both vertices on its boundary interval.
* There are two bays, one for each vertex, with disjoint
  interiors and disjoint open boundary intervals. The two
  mouths may share an endpoint.

Indeed two disjoint open crosscuts of the same disk give
nested or disjoint components on the side away from o.
This follows by mapping to the disk, where the endpoints
cannot alternate. Equivalently one crosscut lies entirely
on one side of the other. Shared endpoints allow touching
closures. If no bay serves both, nesting of the two chosen
bays is impossible. In this split case at least one mouth
has chord length at most

    2R sin(γ/4) = |MB|/(2 cos(γ/4)) < |MB|/(2 cos(π/8)),

since its central angle is at most γ/2.

Here is a uniform modulus estimate with the convention that
modulus means extremal length of curves crossing an annulus
between its circles. Let J' be one chosen mouth, d' its chord
length, O' the chord midpoint and T the corresponding vertex
Q or C. The closed mouth is in the disk of center O' and
radius d'/2 because its central angle is less than π. Every
point of the convex hull of J is at least L away from each
of Q,C. In normalized coordinates J has horizontal projection
between B and M, and lies at or above their height. For Q
the supporting inequality is

    (B−Q)·(z−B) ≥ 0,

and for C it is (M−C)·(z−M)≥0. These persist on the convex
hull. In particular |O'−T|≥L. Every path in the bay from
its portion within L/8 of T to J' traverses the annulus

    d'/2 < |z−O'| < 7L/8.

The extremal length of this path family is therefore at least

    log(7L/(4d'))/(2π) > log(7/4)/(2π).

One may take the density 1/|z−O'| in the annulus and zero
elsewhere to get the bound directly, including curves that
make many returns. The split case gives the stronger estimate
with the preceding smaller d' for at least one vertex. The
same argument works with paths all the way from T, or a
smaller vertex neighborhood.

A single common bay is not automatic from elegance and the
local arc geometry. Take one normalized trapezoid and the
midpoint T of J. Use the polygonal lower path B,Q,T,C,M and
close from M to B by going vertically upward to a horizontal
roof strictly above J, across it and down vertically. The two
open parts of J on either side of T are in the interior,
whereas T is a boundary point. Each part cuts off just one
of Q,C from a point under the roof and above J. These claims
follow from the graph of the circular arc over the horizontal
interval from B to M and strict concavity of that graph.
To see simplicity, on the left of T the line QT lies
strictly below J wherever both are defined, as seen at B’s
abscissa and at T and then by concavity.
At the former point the required inequality is 2 cos(u) times
the sagitta less than (1−2 cos u) sin u, which follows from
the sagitta formula (1−2 cos u) tan(γ/4)/2.
The right side is reflected. The configuration is elegant by lowering T to
the midpoint of QC, then lowering the roof to MB while
reparametrizing the vertical segments to shrink their
parameter spans to zero. The roof height can be taken
arbitrarily large. This is an example concerning the
crosscut inference only, with no global square exclusion.

Across scales a nested subsequence is not forced at one fixed
parameter by the above proof. There is a simple dichotomy.
Take a sequence of these bays with diameters tending to zero
and fix one distinguished vertex per bay. Pass to a subsequence
where the vertices tend to z on Γ. If infinitely many closed
bays miss z, a further subsequence has pairwise disjoint
closures by successively shrinking toward z. If infinitely
many contain z in their open boundary intervals, then a
subsequence is nested, with the next closed bay except its
Γ part on the interior side of the preceding crosscut. Indeed
a sufficiently small relative disk neighborhood about z in
the closed Jordan disk misses the earlier mouth. If z occurs
as a mouth endpoint infinitely often, neither argument
alone settles the nesting. Even an infinite nested sequence
of annuli of the stated extremal length is compatible with
a shrinking accessible boundary point. The estimate has not
produced incompatible winding.
