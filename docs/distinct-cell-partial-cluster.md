# Exact local partial-cluster countermodels for the missing aspect quadrant

**Geometric and localized-degree countermodels only.** These
constructions test the possible t->1, kappa->0 degeneration in the
primed chart of [connected-shape-crossings](connected-shape-crossings.md).
They assert neither a globally odd selected support row nor square
exclusion for the constructed Jordan curves. The full selected
degree could cancel other local roots.

Use the primed notation without primes in this note:
    Y=P, D=M-P,
    X=P+t(1+i*kappa)D, Z=P+t(1-i*kappa)D,
with actual positive cyclic order X,Y,Z,M. The original true vector
is n=(m,0,-m), and the actual two subtriangle winding labels
of Y,M,X and Y,Z,M are
    a=m, b=-m, p=r=0, alpha=-m, beta=m,
for one fixed nonzero integer m. Thus X,Z,M are protected,
Y is the narrow fixed exposed support. These are exactly the
primed labels of the old no-wide marker-only branch with old a=-m.

## 1. Distinct maximal support-free cells, with common support limit

Let H be the convex quadrilateral with vertices
    P=(0,0), L=(1/4,-2/5), p0=(1,0), U=(1/4,2/5)
in positive order. P is uniquely exposed by the minimum
x-coordinate. The three hull angles at P,L,U are strictly
greater than pi/2 (adjacent ray dot products at P and L
are respectively 1/16-4/25<0 and -3/16+4/25<0).
Only p0 has angle less than pi/2. The two right-hand hull
faces from p0 have equations y= +/- (8/15)(1-x).
This choice excludes an irrelevant sharp-corner obstruction
at the externally visited support.

For r=r_n=10^(-n), n>=1, set exactly
    M_n=(1-r,-r/10),
    t_n=1-r/10, kappa_n=r/5,
    X_n=t_n(1+i*kappa_n)M_n,
    Z_n=t_n(1-i*kappa_n)M_n.
Complex multiplication is in the usual oriented plane.
Then X_n is in the upper half-plane, Z_n and M_n in
the lower:
    Im X_n = t_n*r*(1/10-r/5)>0,
    Im Z_n = -t_n*r*(3/10-r/5)<0.
Their two real coordinates are t_n*(1-r +/- r^2/50).
For 0<r<=1/10 both lie in [1-1.1*r,1-r), so are
strictly less than Re M_n=1-r. Successive scale
clusters are strictly ordered in x, since
1-1.1*r/10>1-r. The side |X_n-P| tends to one
and the acute pair distance tends to zero:
t_n->1, kappa_n->0, X_n,Z_n,M_n->p0.

Construct the initial Jordan curve by the support edge
P--L, the x-monotone lower polygonal chain
    L,Z_1,M_1,Z_2,M_2,...,p0,
the reverse of the x-monotone upper chain
    U,X_1,X_2,...,p0,
and the support edge U--P. The two chain interiors lie
in the opposite strict open half-planes, converge to
p0, and are simple by strict x monotonicity. All chain
points except hull endpoints lie strictly inside H
(as verified also by the disk bounds below).
Thus the curve is Jordan with exactly two adjacent
maximal support-free cells J_lower=(L,p0) and
J_upper=(p0,U), and all remaining support points
on P--L or U--P. These cells have common closure
point p0, while P is outside both closures.

In the disk at M_n take inner radius r/4 and outer
radius 3*r/10. Both X_n,Z_n are strictly inside the
inner disk because
    |X_n-M_n|=|Z_n-M_n|
      =|M_n|*r*sqrt((1/10)^2+(t_n/5)^2)
      <0.224*r<r/4.
The outer disk is strictly inside H: the distance
from M_n to the nearer right-hand hull face is
    ((8/15)-1/10)*r / sqrt(1+(8/15)^2) >0.38*r.
Its x-coordinate is well to the right of 1/4.
The disks are pairwise disjoint:
center distances for j>n exceed 0.9*r_n,
whereas sum of the two radii is <=0.33*r_n.
They accumulate only at p0.

One may, before any twisting, insert a short horizontal
straight segment through EACH X_n,Z_n,M_n in its
respective chain, by replacing the immediately
adjacent short path pieces in a sufficiently small
disk around that vertex. Choose the modifications
disjoint, in their strict y half-planes, with
strict x order, inside the associated inner disk.
This preserves all incidence and ordering assertions.
It is used for the localized transverse degree below.

In each outer disk perform an integer radial twist of
m turns between inner and outer radii, identity on
the inner disk (integer full turn) and outside the
outer disk. Explicitly in coordinates z about M_n
use z -> exp(2*pi*i*m*f(|z|))*z where f=1 on
radii <=r/4, f=0 for radii >=3r/10, linear between.
The piecewise simultaneous twists define a plane
homeomorphism: the disks are disjoint and shrink
to p0, so the maps and inverses are continuous
also there. Equivalently the finite products and
their inverses converge uniformly. The new Jordan
curve has the same H and exact support contact set,
since all twists are supported strictly inside H.
All true marks and optional small straight segments
are fixed, with their strict cyclic orders.

## 2. Exact winding labels on the entire sequence

Before twisting all relevant original true windings
and alpha,beta vanish. The arc P-to-Z_n lies in
y<=0, observer X_n in y>0, and the straight closure
also stays below the axis. Moreover all its points
have x<=Re Z_n<Re M_n by x monotonicity, so its
loop winding beta about M_n is zero. The arc X_n-to-P
and its straight closure lie in y>=0, with observer
Z_n and M_n below the axis, so n_Z and alpha vanish.
The opposite loop winding at Y=P and both split
Y windings p,r vanish by the strict support half-plane.

For the twist in disk n the leg arc P-to-Z_n has
its initial endpoint outside the outer disk and its
terminal endpoint inside the inner disk. Its lifted
polar angle increment about M_n gains 2*pi*m:
the rotation change is the difference of the radial
twist function at the two endpoints. This does not
require assuming just one intermediate crossing of
the annulus. Its original/final difference winding
is supported outside the inner disk, whose points
are fixed by the full integer twist. Thus that
difference has the same index at every observer in
the inner disk, in particular X_n and M_n. The
opposite leg X_n-to-P gains -2*pi*m by the same
argument with reversed entry/exit endpoints.

All other disks miss these observers, and arcs
changed in them have unchanged difference winding
about those observers (isotope within each disk,
fixing the loop endpoints and observer). For the
countably many twists this remains exact by uniform
convergence: for a fixed n the actual closed loop
is compact and avoids its observer, so winding
stabilizes for the finite approximants. We always
use the SAME straight original/final closing chord;
it need not be the twist image of that chord.

Consequently after twisting
    n_X=m, n_Y=0, n_Z=-m,
    alpha=-m, beta=m, p=r=0.
The genuine subtriangle identities a+p+alpha=0,
b+r+beta=0 give a=m,b=-m as asserted. All labels
are fixed through the sequence. Nonzero labels
give protected X_n,M_n,Z_n; X_n is in J_upper
and M_n,Z_n in J_lower, exactly the distinct
adjacent-cell case with shared support p0.
The narrow Y=P remains uniquely exposed and
remote, outside both closure cells. In addition
the affine parallelogram prediction W_n=2t_n M_n
lies strictly outside H since its x-coordinate
is >1. Thus its prediction windings are all zero
and its sign exterior, if one records those on
these moving-shape configurations.

This realizes the precise partial cluster allowed
by the missing quadrant t>.5,kappa<1. It is not
a rhombus there, and no square-exclusion claim
is made for the whole constructed curve.

## 3. Actual local odd scalar degree at each cluster configuration

Use the optional short horizontal segments through
X_n,Z_n,M_n above. They were fixed by every twist.
At the fixed exposed support Y=P and fixed kappa_n,
vary the M parameter on its segment by
M=M_n+(u,0); vary t. Near the specified root the
two scalar boundary tests for X,Z are, up to
nonzero sign factors, their predicted y-coordinates
minus the corresponding fixed horizontal-segment
heights. Their derivative rows in (u,t) at the
exact root are
    ( t_n*kappa_n, Im M_n+kappa_n*Re M_n),
    (-t_n*kappa_n, Im M_n-kappa_n*Re M_n).
The determinant equals 2*t_n*kappa_n*Im M_n,
which is nonzero. Hence for each n this is an
isolated local scalar root of mod-two degree ONE,
with the same genuine winding labels. By compact
local true-parameter elimination it is also the
actual local fixed-support shape-row degree.
No claim is made about the sum over every
selected root of that full row. In particular
one cannot discard the partial cluster by a
pointwise argument that each individual local
degree must be even.

## 4. Nearer negative-ray mark does not fix this local cluster

Under the half-turn relabeling, the old negative
ray behind the wide old Y becomes the positive
ray beyond the primed M_n relative to P:
    Q=(1+mu)*M_n, mu>0.
The two complete ray fibers on P-to-Z_n and
X_n-to-P have signed winding masses of magnitude
|m| because beta=m,alpha=-m and the straight
leg-closure chords miss this ray. Their actual
boundary hits are distinct (arcs disjoint away
from P, which is not a ray hit).

For m odd the product fiber parity is odd.
Splitting by strict radial order and projecting
the farther fiber as in connected-shape-crossings
gives an odd sum of nearer-type fiber degrees
at each base. Along a subsequence one can choose
the same near type with odd fiber parity, and
actual near roots with the farther-fiber parity
bit equal to one. This is a pointwise compact
fiber assertion, not a transported globally
odd shape class.

Every such beyond-M ray hit in H satisfies
mu<=r/(1-r) from its x-coordinate <=1.
Thus both nearer and farther ray hits tend to
p0 in this example, while the True Y=P remains
remote. The nearer is protected as a strict
convex combination of M_n (protected) and the
farther mark. All these protected cells are
the same two adjacent cells already present.
This shows even the actual nearer-marker
incidence, its protection, fixed type and
nonzero projected fiber parity can coexist
locally with the partial three-mark cluster.
It does NOT show the near bit extends through
the original deformation, or that the newly
selected joint degree survives these local roots.

## 5. A same-cell continuous version

A simpler fixed-curve version takes hull triangle
P=(0,0), L=(3,-3), U=(3,3), and lower/upper
detours through Z0=(1/2,-1/4), M=(1,0),
X0=(1/2,1/4) in positive order
P,L,Z0,M,X0,U. All three latter points
are strictly inside H; the sole maximal detour
cell (L,U) contains them, with closure away P.
Twist once by m full integer turns in the
annulus centered M with inner radius .2,
outer .4, contained strictly in H (distance
from M to lines y=+/-x is 1/sqrt(2)).
The local marked points for every small eps>0
are X=(1-eps,eps/2),Z=(1-eps,-eps/2)
on the fixed inner straight pieces, hence
t=1-eps,kappa=eps/[2(1-eps)]. The winding
calculation is identical: leg loops zero
before twist, gain m on the entering and
-m on the exiting arc, n=(m,0,-m) and
alpha=-m,beta=m,p=r=0. All wide marks
and the beyond-M hits of the two leg arcs
lie in the same fixed cell. The latter hits
are even independent of eps (the varying
inner pieces lie x<=1), so one may retain
a fixed nearer marker while the three
original marks collapse at protected
interior M and Y remains remote.

This continuous local family need not have
nonzero local row degree; the distinct-cell
construction in Section 3 gives that stronger
localized charge explicitly. Neither model
asserts a selected full global odd continuation.

## 6. Scope

The actual connected L-shaped crossing and
proper projected near fiber arguments are
valid under their original hypotheses.
What fails is excluding the fourth-quadrant
partial cluster using only the fixed genuine
labels, support protection, maximal-cell
incidence, and each local shape index or
near-marker position. A GLOBAL degree
cancellation or new geometric constraint
is needed, not pointwise degeneration
impossibility.

Independent Erdos exact construction and
adversarial audit. No unrestricted square
proof or globally square-free example.
