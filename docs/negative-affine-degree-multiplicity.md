# Arbitrary negative affine prediction multiplicity inside a Jordan disk

**Exact local geometric countermodel to a generic multiplicity
bound, not a selected fixed-V crossing.** The signed-area defect
inequality of the affine degree-loop argument is valid. This
example shows why a lower bound w_G>=-1 does not follow merely
from adjacent disjoint pocket arcs, the simplicity of a parameter
loop, and G of that loop lying strictly inside the Jordan domain.

## 1. Two actual adjacent support-free arcs

Use the hull and initial two detours of
[actual-arc-product-coverage](actual-arc-product-coverage.md):
theta0=pi/12, P=exp(i*theta0), R=exp(-i*theta0),
S=0.99, the outer unit-circle major arc from P to R,
and the two disjoint detours P-to-S, S-to-R containing
radial pieces at theta0,-theta0. Now choose inner
radius r_min=0.03 rather than 0.4. The same connector
simplicity proof applies since r_min<0.99*cos(theta0/2).
The original pockets lie in the angular wedge
|arg(z)|<=theta0. Their hull contains the disk of
radius cos(theta0)>0.95.

Use the same common radius-preserving angular
homeomorphism: h_r increasing piecewise linear on
the circle lift, sending theta0,-theta0 to prescribed
phi_U(r),phi_R(r) of strict separation between zero
and 2*pi. Choose the map to be the identity at all
r>=0.27 (and away from the small modified band), by
continuous lift interpolation. The two pocket
attachments, disjointness, and support cells are
unchanged. The Jordan domain outside the wedge is
fixed at all radii >=0.27 where it is inside the hull.

Set theta_R=-theta0 and consider the actual second
arc's radial segment
    R(r)=r*exp(i*theta_R), 0.5<=r<=0.7.
On a small radial band [0.1-epsilon,0.1+epsilon],
0<epsilon<0.01, prescribe phi_U to start at
theta_R+pi/2 and sweep linearly through -2*pi*m
for any chosen positive integer m. Set
phi_R=phi_U-2*theta0 on this band, and interpolate
to identity on the other radial intervals, using
real phase lifts (integer turns at the ends cause
no difficulty). The resulting actual first-arc
segment is
    U(s)=s*exp(i*phi_U(s)), 0.1-epsilon<=s<=0.1+epsilon.
This is a simple spiral since its radius increases
strictly. Both whole detour arcs remain simple and
disjoint since a common plane homeomorphism was
used.

## 2. A simple parameter rectangle with G winding -m

Use the right-angle coefficients
    alpha=(1+i)/2, beta=(1-i)/2,
    F=alpha*U+beta*R, G=beta*U+alpha*R.
Take the oriented boundary of the actual parameter
rectangle of the two radial intervals, traversing
the U-increasing side at R=0.5*exp(i*theta_R) first.
This rectangle corresponds to a simple closed
parameter loop (radial parameters are monotone
along each chosen actual arc segment).

Every G image point of this rectangle, in particular
of the loop, is strictly inside the actual Jordan
domain. Indeed its sector angle is within
arcsin(0.11/0.5)<13 degrees of theta_R+45 degrees
=30 degrees, so it is strictly outside the initial
pocket wedge |arg|<=15 degrees. Its radius lies
between (0.5-0.11)/sqrt(2)>0.275 and
(0.7+0.11)/sqrt(2)<0.573. In this whole radial
band the angular homeomorphism is identity,
the hull contains the disk of radius 0.95,
and the original domain contains all such
outside-wedge points. The inclusion is strict
with positive clearance on the compact rectangle.

Consider z0=alpha*0.5*exp(i*theta_R), an interior point.
For computing winding take the ideal comparison loop
with the same phases but U radius identically 0.1.
Its first G edge is a circle of radius 0.1/sqrt(2)
centered at z0, traversed -m times. The opposite
edge is the reverse circle centered at
alpha*0.7*exp(i*theta_R), a distance
0.2/sqrt(2)>0.1/sqrt(2) from z0, so its winding
about z0 is zero. The two connecting segments
are the same with reversed orientations because
the start and end U phases differ by -2*pi*m.
Their direction avoids z0: at the common start
phase theta_R+pi/2, beta*U points exactly along
alpha*exp(i*theta_R), making the connector run
outward along that ray relative to z0. Thus the
ideal comparison loop misses z0 and has total
winding -m.

The actual loop differs uniformly by at most
|beta|*epsilon from this ideal loop with its
corresponding angle parameterization. Choose
epsilon sufficiently small relative to the
positive clearance of z0 from the ideal loop
(in fact the radius and shift margins above
are uniform in m). The straight homotopy misses
z0, so the actual G loop has winding -m about
z0, indeed throughout a small open neighborhood
of z0. The exact inverse/polygonal perturbation
used for the original area inequality can also
approximate these loops without changing this
interior winding or their inside clearance.

Thus arbitrarily large negative multiplicity is
compatible with actual disjoint adjacent pockets,
a simple parameter loop, and an entirely inside
G image. There is no generic bound w_G>=-1
from these properties alone. This does NOT make
the F image one traversal of Gamma, nor give
the original globally odd retained fixed-V
crossing; those stronger hypotheses are not
tested by this example.

## 3. Finite area inequality audit and a partial endpoint observation

The unitary signed-area relation and finite
defect inequality in the affine degree-loop
note use only finite polygonal approximants,
and the proof is sound. The area-zero conclusion
under square exclusion follows from translation
continuity of indicator functions in L^1; a
positive-measure compact curve would contain a
nondegenerate axis-aligned square by sufficiently
small common translations.

There is one partial endpoint regularity fact
for a genuine exterior pocket, even for
nonrectifiable arcs. Let p be a support-cell
endpoint with hull face segment [p,a]. There
exist arbitrarily small genuine arc points
x_n->p for which the signed winding-area integral
of the subarc p-to-x_n closed by its straight
chord has magnitude O(r_n^2), with r_n->0
a diameter bound. To see this choose q_n on
the open hull face tending to p and any arc
point y_n tending to p. The segment q_n-to-y_n
starts inside the pocket (locally only the hull
face is boundary there), and its first pocket
exit is some x_n on the actual arc: the open
segment lies in int H, so cannot exit on the
hull face. This entire straight crosscut is
small, hence x_n->p; inverse continuity makes
the arc p-to-x_n small also. The loop consisting
of that arc, this interior crosscut, and
q_n-to-p along the hull face is a simple Jordan
loop of small diameter. Its signed winding-area
integral has magnitude bounded by the enclosing
small disk's area. Replacing its two straight
closing pieces by the single chord changes the
winding only by the oriented small triangle,
giving the same O(r_n^2) bound even without
rectifiability.

This is a sequence of GOOD arc endpoints, not
a uniform bound on winding mass for every
endpoint. The connected fixed-V crossings may
not choose these good endpoints on BOTH wide
arcs simultaneously. Hitting them in one
parameter projection does not control the
other parameter or its winding-area primitive.
It is therefore not a justification of the
missing limiting-area or multiplicity step.

Independent Erdos paper countermodel/audit.
No globally square-free example or unrestricted
proof claimed.
