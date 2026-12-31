# Actual arc-product coverage with two adjacent exterior pockets

**Exact geometric set countermodel, not an odd retained root class or
square-free Jordan example.** The affine image requirement of
[fixed-narrow-vertex-support](fixed-narrow-vertex-support.md) is
genuinely stronger than the convex relaxation. But even that
SET requirement is compatible with disjoint adjacent maximal
support-free cells. In the right-angle completion case the example
also provides actual inside-prediction triangles at every hull
support, without specifying their winding labels, order, or degree.

## 1. Exact initial Jordan curve and polar homeomorphism

Work in the complex plane. Let theta0=pi/12, P=exp(i*theta0),
R=exp(-i*theta0), S=0.99 on the positive real axis. Let H be the
convex hull of S and the unit-circle MAJOR arc from P to R in
the positive (counterclockwise) direction. Since
cos(theta0)<0.99<1, its hull boundary is that major arc plus
the two flat faces P--S and S--R. In particular H contains the
closed disk of radius cos(theta0)>0.95 and lies in the unit
closed disk.

Set r_min=0.4. Make a detour arc A from P to S by proceeding
radially to r_min*exp(i*theta0), along the short circle of
radius r_min down to r_min*exp(i*theta0/2), then straight to
S. Its reflection in the real axis is the detour from S to R,
called B (with opposite orientation to the reflected A).
The two detours are disjoint except at S: their open arcs lie
strictly in opposite half-planes. Each is simple: the final
straight connector lies at angles between 0 and theta0/2
and its radius increases strictly from r_min to 0.99, since
the initial radial derivative has positive dot product
r_min*(0.99*cos(theta0/2)-r_min)>0. The earlier radial part
has angle theta0 and intervening circle part radius r_min,
so there are no extra intersections.

These two detours and the outer major arc form a Jordan curve.
They have precisely the desired two adjacent maximal
support-free cells A,B, sharing S: all open detour points lie
in int(H), while the major arc, P,R,S are supports. The two
exterior pockets bounded by their detour and hull face are
disjoint. Each pocket lies in the corresponding angular sector
with |arg(z)|<=theta0 (that sector is convex and contains the
detour and hull face). The detours each contain a radial
segment for all radii r_min<=r<=0.95, at the angles theta0
and -theta0 respectively.

We now apply a common polar homeomorphism of the plane
supported at radii <0.95, which preserves this exact support
set, hull, distinct pockets, and their common parameter S.
It maps r*exp(i*theta) to r*exp(i*h_r(theta)). For any
continuous real phase functions phi_A(r),phi_B(r) with
    0 < phi_A(r)-phi_B(r) < 2*pi,
choose h_r to be the increasing piecewise-linear real lift
that sends -theta0 to phi_B, theta0 to phi_A, and
2*pi-theta0 to 2*pi+phi_B, interpolating on the two
intervals and extending periodically by h_r(theta+2*pi)=
h_r(theta)+2*pi. Each h_r is an orientation-preserving
circle homeomorphism; the continuous dependence and fixed
radius give a plane homeomorphism with continuous inverse
(the origin poses no problem as radius is unchanged).
Prescribe phi_A=theta0, phi_B=-theta0 (up to a common
integer full turn) at r>=0.95, and if desired near the
origin. The image of the radial pieces contains the exact
polar paths
    U(r)=r*exp(i*phi_A(r)),
    R_1(r)=r*exp(i*phi_B(r)),
for r_min<=r<=0.95. Other arc pieces do not need to be
explicitly parameterized: the plane homeomorphism guarantees
their disjointness and exact cell attachment.

## 2. Right-angle actual arc product covers H

Use coefficients alpha=(1+i)/2, beta=(1-i)/2 and
F(U,R_1)=alpha U+beta R_1, the true right-angle completion.
We prescribe the phases on two disjoint radial intervals;
continuous interpolation of their lifts on the intervening
intervals preserves the strict phase-separation inequality.

**A fixed inner patch.** On [0.65,0.72], prescribe
    phi_A(r)=0,
    phi_B(r)=-pi/2+(r-r_*),     r_*=0.68.
At r_A=r_B=r_*, F=0 since beta*(-i)=-alpha. The two real
derivative columns of F with respect to the independent
radii are alpha and -alpha*(1+i*r_*), linearly independent.
The inverse function theorem at this interior pair gives
a disk |z|<=2*delta in the actual arc-product image for
some fixed delta>0, which may be chosen <0.1. This patch
will remain unchanged during the next construction, so delta
does not depend on its small parameter.

**A near-circle patch.** Put r0=0.9 and choose epsilon>0
small, eventually <0.01. On [r0-epsilon,r0+epsilon] prescribe
phi_A increasing linearly through a 4*pi angular interval
starting at theta0, with phi_B=phi_A-2*theta0. The two
independent angle parameters range over intervals of
length 4*pi. In each, the actual polar path is within epsilon
of the ideal radius-r0 full circle at the same angle.
Each interval has room for a representative of any ideal
circle point strictly inside, with angular margin.

On this product the ideal map is
    F_0(t,s)=alpha*r0*exp(i*t)+beta*r0*exp(i*s).
The two summands have common length r0/sqrt(2), and its
image is the full disk of radius sqrt(2)*r0>1. Every target
with delta<=|z|<=1 has a nondegenerate ideal preimage with
both angle representatives interior: two equal-length
vectors summing to a target strictly between zero and twice
that length make neither a zero nor pi angle with one another,
so their angular derivative columns are linearly independent.

Here is a uniform exact coverage argument, not a numerical
density assertion. For each target z in this compact annulus
choose such an ideal preimage and a small open isolating
parameter disk with compact closure in the product's
interior. The ideal map has nonzero Brouwer degree at z on
this disk (local inverse function theorem). The boundary
image stays a positive distance from z, and the same degree
persists for an open neighborhood of z. Choose finitely many
of these neighborhoods covering the compact target annulus.
The actual map differs uniformly from F_0 by at most
(|alpha|+|beta|)*epsilon=sqrt(2)*epsilon. Choose epsilon
smaller than the minimum positive boundary-clearance margin
of these finitely many disks. Then all their degrees persist
under the straight-line homotopy from F_0 to the actual map,
and every target of the annulus is in the ACTUAL arc-product
image. The parameter domains here are the angular intervals,
independent of epsilon by the monotone linear radial sweep.

Together with the fixed inner patch this proves the entire
unit closed disk lies in
    F(closure(A_image) x closure(B_image)).
In particular the complete closed Jordan domain and its
convex hull H are covered as sets by the actual arc product,
with two disjoint adjacent exterior pockets. This is not
a claim about a globally connected chosen set of actual
triangles with V on the curve.

## 3. Actual inside-prediction feasibility on every hull support

We can also require that the polar homeomorphism be the
identity on all radii [0.77,0.85]. This is compatible with
the fixed inner patch below that interval and the near-circle
patch above it, by continuous phase interpolation preserving
0<phi_A-phi_B<2*pi. The initial detours' two pockets are in
the angular wedge |arg|<=theta0. Thus every point in the
left half-plane with radius in [0.77,0.85] is strictly
inside the Jordan domain, with uniform positive clearance
on compact subbands. The polar map fixes that band, so these
points retain their inside status and local clearance after
the deformation.

For any support V of H, cos(theta0)<=|V|<=1. At an ideal
near-circle preimage, the other square corner is
    Q_0=beta U_0+alpha R_0.
Writing the equal-length vectors A_0=alpha U_0, B_0=beta R_0,
we have V=A_0+B_0, Q_0=i(B_0-A_0). The two possible
nondegenerate solutions give the two opposite choices
    Q_0 = +/- sqrt(2*r0^2-|V|^2) * V/|V|.
Their radii lie between sqrt(0.62)>0.787 and
sqrt(1.62-cos(theta0)^2)<0.83. Choose the sign with
Re(Q_0)<=0. Each such ideal point is uniformly inside the
actual Jordan domain, in the fixed radial band away from
both pockets and hull boundary.

Apply the same local ideal-preimage degree argument as in
Section 2, now choosing the preimage with that sign and a
small enough isolating neighborhood that its predicted
Q remains close to Q_0. Compactness of the support set
gives finitely many neighborhoods covering it. Choose
epsilon smaller still so all their degree and inside-Q
clearances persist. The affine prediction map varies by
at most sqrt(2)*epsilon for fixed angle parameters, and
is continuous in those parameters. Thus for EVERY hull
support there are actual true marks U,R_1 on the two
different detour cells with V as right-angle completion
and Q strictly inside the Jordan domain. These triangles
are nondegenerate, since the ideal preimages are transverse
and have separated true marks, with clearance preserved
locally. The finite-cover choice ensures such roots on the
compact support set. This is stronger than convex-only
joint support feasibility but still not the fixed retained
odd class or its degree: the root choices can have
different true order, observer windings, and original
weights. Nor is inside-Q feasibility established for all
non-support V on the two detour cells.

## 4. Acute completion variant for the SET condition

The same construction covers the SET requirement with
alpha=1-eta*i, beta=eta*i, eta=+/-1 (or swapped), whose
absolute values are sqrt(2),1. Use the same initial detours
with r_min=0.4. In the main patches choose two separate
radial centers 0.8/sqrt(2) for the alpha arc and 0.8 for the
beta arc. Sweep each appropriate phase through 4*pi over
its own small radial interval, holding the other phase a
fixed small separation at that radius. The ideal transformed
circles now have common radius 0.8 and hence image disk of
radius 1.6, with exactly the same nondegenerate local-degree
coverage on a compact target annulus.

For the inner patch choose radii r_A*=0.45 and
r_B*=sqrt(2)*0.45, disjoint from the main radial intervals.
Near r_A* keep phi_A constant zero. Near r_B* choose the
phase phi_B with
    beta*r_B*exp(i*phi_B(r_B*))=-alpha*r_A*
and derivative nonzero. The companion phase at each radius
can be chosen with strict separation 0<phi_A-phi_B<2*pi,
and the continuous lifts interpolated on the disjoint radial
intervals. At the two chosen radii the derivative columns
are alpha and a nonzero real multiple of
alpha*(1+i*r_B*phi_B'), so linearly independent, giving a
fixed disk near zero. The main compact-annulus argument then
covers all H as before. We do not claim the additional
inside-Q feasibility of Section 3 for this acute variant.

## 5. Scope

The actual arc-product image constraint and, in the right-angle
case, actual inside prediction at all hull support cuts cannot
alone forbid two adjacent exterior pockets. The missing
restrictions are the identical globally retained indexed
root family, its actual true winding labels and cyclic order,
odd fixed-parameter degrees, and positive-size continuation
over the whole punctured parameter circle including V in the
detour interiors. The examples prove no such weighted family
exists or fails to exist. They assert no global square exclusion
and do not solve the unrestricted conjecture.

Independent Erdos paper construction. Exact continuous
homeomorphism and compact degree proof, no numerical coverage
test or convex relaxation.
