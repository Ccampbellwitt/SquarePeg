# A marked barrier outside a supporting line

**Lean result with an explicit winding input.** Suppose the image Γ
of an embedded circle is square-free. Use a continuous ρ with zero
set Γ and compact nonnegative region. Assume that the signed side
test on a parameter half-turn has no continuous real argument.
For signed distance positive inside this last hypothesis comes
from the [paper winding theorem](2026-12-16-c4-support-winding.md).
We do not require any transversality of the contacts.

The [support sweep](../SquarePeg/SupportContacts.lean) gives Q on
a supporting line and a closed arc J of the opposite support gap.
Normalize Q=0, with Γ in the strip −W≤Re z≤0, and write C(s) for
the mark on J, 0≤s≤1. The end marks have real part −W. On the
whole interval −Re C≥δ₀>0 by the
[strict projection lemma](../SquarePeg/SupportDepth.lean).
For one fixed sign σ use the prospective square

    B=P+σi(C−P),       M=C+σi(C−P).

Use F(P,s)=(ρ(B),ρ(M)) for σ=+1. For σ=−1 reverse the two
coordinates so that F(0,s) is precisely the ordered test that
changed lift. The [change of frame](../SquarePeg/ExteriorGap.lean)
retains the same interval and endpoint convention.

## A single compact connected set

There is a compact connected set K of **marked pairs (P,s)**
with Re P≥0 and F(P,s)=0. The three vertices C,B,M are genuine
throughout K. For a constant δ>0,

    |P−C|≥δ,      ρ(P)≤−δ,      Re P≤W−δ.

K includes both a positive and a negative purely imaginary P.
Moreover its projection meets every continuous path in Re z≥0
from Q to Re z≥W. In particular it meets every path to infinity
in that half-plane. For a path escaping with bounded real part,
truncate beyond a disk containing the compact projection, then
extend outside that disk within the half-plane to reach Re z≥W.
There is no assertion of a section over the path space or of
path connectedness of K.

This is [Defining.exterior_barrier](../SquarePeg/ExteriorBarrier.lean).
The sign bound uses ρ itself. For signed distance it bounds the
actual distance from P to Γ. The triple has one cyclic order on
K by injectivity, distinctness and connectedness. Which cyclic
order occurs is not specified.

## Boundary checks

Put d(z)=−Re z and p=Re P. The identity M=C+B−P gives

    d(M)=d(C)+d(B)+p.

If both tests are nonnegative, both points are in the closed strip.
At an end of J this is impossible for p>0. For P=Q it forces
both tested points to be on their respective supports. Neither
test can then be strictly positive, and two zeros are impossible
by square exclusion. For P=Q every mark has nonzero F since
C≠Q. For |P| large both tests cannot be nonnegative because
|M−C|=|P−C| while C and the nonnegative region stay bounded.
These are the [three boundary exclusions](../SquarePeg/ExteriorBounds.lean).
They allow zeros at an end of J with p=0 and P≠Q.

At a zero, |C−P|≥δ₀, both C and M are genuine, and
p≤W−δ₀. If ρ(P) were positive, P would be strictly between
the supports, whereas ρ(P)=0 would give a square. Compactness
of the chosen family makes the negative bound uniform.

## From winding to a spanning set

The [fan](../SquarePeg/ExteriorFan.lean) of paths is

    P(t,r)=2Rr(1−u²+iu),       u=2t−1,       0≤r,t≤1.

At r=1 the norm is at least R. At positive r it points strictly
outward for 0<t<1. Set G(t,r,s)=F(P(t,r),s). At r=0 the signed
path has a nonzero lift change across s, measured at both ends
against the positive real cut. The other three edges of the
(r,s) square miss this closed ray at every interior t.

The [cube theorem](../SquarePeg/GridPassage.lean) gives one
preconnected set of zeros from t=0 to t=1. Here is its argument.

1. First work on a closed interval of interior angles. If no zero
   component met both end faces, separate the two faces in the
   compact zero locus by a clopen set. Extend its sign to a
   continuous real function h on the cube. It is nonzero at
   all zeros, negative at initial zeros and positive at final
   ones. See [GridSeparation](../SquarePeg/GridSeparation.lean).
2. Attach to each oriented grid edge the principal increment of
   the argument of G. The [local calculation](../SquarePeg/GridAngle.lean)
   gives zero circulation on a sufficiently small face away from
   the zeros. Near a zero the sign of h is constant, and the
   three excluded edges and the base edge are absent. The
   [compactness step](../SquarePeg/GridLocal.lean) chooses a
   common mesh for both alternatives.
3. The three face circulations are the discrete curl. Its
   divergence vanishes by cancellation of mixed differences.
   Multiply each circulation by the indicator of h<0 at its
   base vertex. When a face can contribute, adjacent base
   vertices have the same indicator. Thus the weighted
   divergence still vanishes. Summing over the grid gives
   equality of the full initial flux and zero final flux,
   since the four side fluxes vanish. This is the algebra of
   [GridFlux](../SquarePeg/GridFlux.lean) and its application
   in [GridCube](../SquarePeg/GridCube.lean).
4. On the initial face all interior edges cancel. On a fine
   grid the remaining four edge sums telescope using the
   chosen continuous arguments. Three use the same cut and
   the base edge has the given lift. The surviving difference
   is nonzero, contradicting the flux equality. See
   [GridEdges](../SquarePeg/GridEdges.lean).
5. If the full end faces could be separated in the zero set,
   compactness would separate some two strictly interior
   slices sufficiently close to the ends. This proves the
   tangent conclusion without strengthening the endpoint
   exclusions. Take the closure of the spanning set and map
   it to (P,s), as in [ExteriorZeros](../SquarePeg/ExteriorZeros.lean).

Finally, if a path avoided this projection, consider the bearing
of P minus the path point. Lift its variation from the principal
argument in the closed right half-plane. The terminal values
are in the left half-plane, as are the values along both tangent
members. Relative to a single left branch, the starting corrections
on the two tangents differ by a turn. They therefore still differ
at the far end, contradicting constancy on K. This
[half-plane crossing](../SquarePeg/HalfPlaneCrossing.lean)
requires only preconnectedness of the marked family.

## A stronger restriction on the second acute vertex

**Paper argument.** With the odd winding input and signed distance,
one can use the [restricted odd count](2026-12-16-c4-support-winding.md#one-acute-mark-outside-the-gap)
to obtain a barrier for which C is on the closed gap and B is
off it. Choose the sign with odd *restricted* count. It need
not be the sign with odd unrestricted count. The next proof uses
marked degree to keep this distinction.

Put H={P | Re P≥0}. On the marked zero set in H×J, B cannot equal either
end of J, including in tangent limits. Indeed d(M)≥δ₀+d(B).
Thus the off-J restriction is clopen. To compute its degree
on a starting path, one can adjoin the actual B parameter
and use the deformation

    B=P+σi(C−P),        M=P+k(C+B−2P),        k≥1,

with M also actual. At P=Q the k>1 face counts the
positive-vertical ray with that B restriction, since the
mod-two crossing degree of Γ along the open radial ray from
the predicted M to infinity is its inside indicator. At
k=1 the desired square equations result. For k≥1

    d(M)=k(d(C)+d(B))+(2k−1)p,

ruling out all B endpoints, and ruling out the endpoints of
J for C except possibly at p=0 and k=1. On the chosen path
p=0 occurs only at P=Q, where square exclusion applies.
The radial cutoff is uniformly bounded because |C−P|≥δ₀
and |C+B−2P|=√2|C−P| on the first equation. The equations
have no contact at the far end for this same reason.
For the product calculation at P=Q use the incident-pair
degree with B marked as in the restricted count above. The radial degree
of M is locally constant at these pairs because the predicted
corner avoids Γ. Isolate the two inside/outside classes and
perturb the first complex equation slightly to regular roots
in the two curve parameters. On each isolator the degree of
the last two tests in the M parameter and k persists. This
gives the claimed product by excision without transversality
of the actual curve. The boundary formula now gives odd degree
on k=1 in the four variables of path time and the parameters
of C,B,M. Use that marked degree on a fixed straight path from Q
to a sufficiently distant interior point of the half-plane.
For any other path with the same ends and strictly positive
real part after Q, linear interpolation keeps the exclusions.
The contribution of every clopen subset of the compact marked
zero set is therefore independent of the path.

If every component missed some such path in projection, each
would have a clopen neighborhood missing that path by compact
quasicomponent separation. Disjointize a finite subcover. Each
piece has degree zero by using its own missed path, contradicting
the odd total. Thus one component meets all these paths. Approximate
closed-half-plane paths by strictly outward paths after Q and
use compactness. Tangent paths continued far outside the marked
set give the two limiting hits. At a tangent limit C may be an endpoint of that
arc, while B still stays off the whole closed arc.

The support depth identity gives necessary conditions at
a tangent limit with C on the opposite support. Then B
lies on the support through Q, and M lies on the opposite
support. The two supporting lines contain the pairs P,B and C,M
respectively, with |P−B|=|C−M|=W. Thus the support face
containing C,M has length at least W. On the line through
Q the point P itself need not belong to the support face,
so a corresponding length bound is not automatic there.
