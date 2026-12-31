# Same-side refined I/E bands in a one-access-direction Jordan germ

**Exact paper counterexample to local common-foot/equal-side arguments.**
This extends Euclid's oscillating escaping-companion germ
([paper construction](escaping-bridge-germ.md)).
It is a fixed Jordan curve with genuine refined interior and exterior
configurations at equal positive physical sides, in connected
similarity bands at arbitrarily small scales. It is NOT claimed square-free
and does not construct an original connected cap continuation between
different scales. It rules out only conclusions drawn from these local
data alone.

## 1. Polar germ and two isolated patches per plateau

Let P=0, r_n=4^{-n}, e_n=2^{-n-5}, n>=1. Define a continuous angle
theta(r) on 0<r<=1: theta=e_n on each plateau [.9r_n,1.1r_n],
theta(.5r_n)=2*pi-2e_n, interpolate linearly on the remaining
gaps between successive plateaus, and set theta=e_1 above the
outermost plateau. Put

    delta(r)=min(theta(r),2*pi-theta(r),1)/10.

Use lower and upper polar arms r exp(i theta(r)) and
r exp(i(theta(r)+delta(r))). Traverse the upper outward,
then the major unit-circle arc positively to the lower endpoint
(through direction 0), then the lower inward. Arm injectivity,
0<theta<theta+delta<2*pi, and common limit P give a positive
Jordan curve. Its exterior locally is the angular wedge
(theta,theta+delta), connected to the omitted circle arc; its closed
domain contains the positive real radius.

Set u_n=exp(i e_n), h_n=r_n sin(e_n)/1000. In plateau n use
two patch centers

    P_E=r_n u_n,       P_I=(49/50) r_n u_n.

Both have scale h=h_n. At each center P_j replace the lower arm's
inward subarc from O=P_j+4h u_n to I_0=P_j-4h u_n.
In Cartesian coordinates relative to P_j and divided by h, define

    C=(-2,-1), B=(-2,-3), A=(-3,-2), Q=(-1,-2),
    M_E=(0,-2), M_I=(-3/2,-2).

Write M for the appropriate marker. Initially the patch path is
O,C,M,B,A,I_0. All non-anchor vertices are inside the disk of
radius 4h about P_j (largest norm sqrt(13)h). They lie strictly
clockwise of the lower plateau line: det(u_n,v)=cos(e_n)y-sin(e_n)x
is negative for each listed normalized v=(x,y), since y<=-1,
|x|<=3, and e_n<=1/64. The disks lie strictly inside the plateau
by the radii of their centers and 4h<.004r_n. Their angular
deviation from e_n is at most

    arcsin(.004 sin(e_n)/.98)<e_n/10=delta

using sin x>=x-x^3/6 and sin x<=x. Hence they miss the upper
arm and have angles in (.9e_n,1.1e_n). The two disks are disjoint:
center distance .02r_n>8h. Different-scale disks are disjoint
as well, accumulating only at P. The clockwise-side patches
lie in original interior except at their anchors.

## 2. Explicit thickened paths and equal physical sides

Set eta=1/1000, t_-=1-eta, t_+=1+eta.
For each normalized V in {C,M,B,A}, write
V_-=P_j+t_-h V and V_+=P_j+t_+h V, now physical points.
Use the polygonal path

    O,C_-,C_+,M_-,M_+,B_-,B_+,A_-,A_+,I_0.

In normalized coordinates, O-to-C_- is above height -t_- except
at its endpoint. From C_- through B_+ the heights are strictly
decreasing, including the three marker segments and connectors;
in particular C heights exceed M heights, which exceed B heights.
From B_+ to I_0 first coordinates are strictly decreasing:
-2t_+,-3t_-,-3t_+,-4cos(e_n).
All earlier edges have first coordinate >=-2t_+; the only other
attainment of that value is C_+ at a different height. Thus
nonadjacent edges are disjoint. The O-to-C_- segment has first
coordinate >=-2t_-. All marked vertex norms are <=t_+ sqrt(13)<4,
and the same determinant signs remain negative. Convexity gives
the disk and side bounds along the edges. Simplicity, disjoint
isolated disks, and their convergence to P show the result after
all replacements is Jordan with original orientation: parametrize
each replacement on the original subarc's parameter interval;
continuity at the only accumulation point follows from the radial
bounds, and injectivity from disjointness and simplicity.

For every t in [t_-,t_+], the genuine marks
A(t)=P_j+t h A, B(t)=P_j+t h B, C(t)=P_j+t h C,
M(t)=P_j+t h M lie on their explicit radial segments, in order
C,M,B,A. Their similarities give

    B(t)-A(t)=t h (1,-1), C(t)-A(t)=i(B(t)-A(t)),
    Q(t)=B(t)+C(t)-A(t)=P_j+t h Q.

The side is sqrt(2)t h>0 in BOTH patches at the same n,t.
In E, M(t)=A(t)+(3/2)(Q(t)-A(t)) lies beyond Q.
In I, M(t)=A(t)+(3/4)(Q(t)-A(t)) lies strictly between A,Q.
All four genuine marks are distinct.

## 3. Horizontal clearance, prediction signs and winding labels

Fix t and write y_j=Im(P_j)-2t h. Within the patch the horizontal
line of height y_j meets the C-to-M-to-B arc only at M(t):
the C-to-M connector is at heights >=-2t_- and M-to-B connector
at heights <=-2t_+, equality only at their M endpoint.
The M segment crosses exactly once downward (including endpoint
cases using an adjacent connector). O-to-C_- is strictly above
the M height range, and pieces following B_+ have first coordinate
<=-2t_+ relative to P_j. The B segment is below the line.
Thus the ray to the right of M(t) has no other local patch hit;
in E the interval from Q(t) to M(t) has no other hit either.
In I Q(t) is strictly right of M(t).

Every point on the rightward horizontal ray from M(t) has positive
first coordinate, radius >=|P_j|-3h (since |M|t_+<3), and angle
<e_n. Indeed y_j=|P_j|sin(e_n)-2th>0 and
y_j<(|P_j|-3h)sin(e_n), since 2t>3sin(e_n).
Bound the angle by arcsin(y_j/(|P_j|-3h)).
All unchanged arm portions at these radii have angle >=e_n by
the record-low plateau construction. Outer-scale patches m<n
have angles >.9e_m>e_n; inner-scale patches have radius
<1.004r_{n+1}<|P_j|-3h. The E ray misses the inner I disk
of the same n by radial separation .02r_n>7h. The I ray misses
the outer E disk because their center heights differ by 20h,
so y_I is strictly below the bottom of the E disk.
Thus the next boundary point on either ray after M(t) is

    Z_j(t)=(sqrt(1-y_j^2), y_j)

on the major outer unit-circle arc, angle<e_1. The entire open
segment (M(t),Z_j(t)) is interior: near Z_j(t) this follows
from the positive circle orientation, then from absence of
intervening boundary intersections. In E, the downward crossing
at M(t) has signed scalar degree -1, so Jordan winding increases
from 0 to 1 there along the ray. Hence Q(t) strictly left of M
with no intervening hit is exterior. In I Q(t) belongs to
the strict interior portion.

Let n_T,q_T be the opposite-arc-with-chord windings about
true observer T and Q(t), respectively, in positive orientation.
The thickened short C(t)-to-B(t) arc closed by BC is homotopic
to the scaled triangle C(t),M(t),B(t) with endpoints fixed:
compare each connector to its ideal straight edge, pausing at
vertices for the radial stubs. Corresponding vertices lie within
2 eta sqrt(13)h of the ideal ones, so linear interpolation moves
the path by at most that bound. The ideal triangle avoids A(t)
at distance >=th. In E, Q(t) is inside it, boundary distance
>=th/sqrt(5); in I, Q(t) is strictly to the right, distance
>=th/2. These margins justify the homotopies avoiding observers,
since 2 eta sqrt(13)<t_-/sqrt(5). The ideal triangle is clockwise
in both cases. Thus n_A=0; q_A=-1 in E and 0 in I.
The thickened B-to-A arc similarly homotopes to its straight
edge avoiding C,Q, whose distances from that line are sqrt(2)th.
Hence n_C=q_C=0. The reverse chord identity sum n_T=1 and
sum q_T=wind(Gamma,Q) give exactly

    E: n=(0,1,0), q=(-1,1,0).
    I: n=(0,1,0), q=(0,1,0).

In both cases the long B(t)-to-C(t) arc closed by CB has
winding ONE about M(t). Indeed it misses M(t); at nearby
points on the ray right of M(t), the short winding is 0
(no short-arc/chord hit along the forward ray to infinity)
and the total winding is 1. Continuity gives the long winding
at M(t). The E true B-to-C turn is
2*pi-2 arctan(1/2)>3*pi/2; the I turn is
2*pi-2 arctan(2)>pi. The E companion Z_E(t) lies on the
long arc, outside the short loop, and has short winding 0.
It is a fifth genuine distinct mark beyond the wide marker,
connected to it by the strict open-interior bridge.

## 4. One accessible direction, simultaneous shrinking bands

The unchanged polar transitions still give every direction as a
limiting direction on BOTH arms at P. For any beta in (0,2*pi)
choose x<beta so close that x+min(x,2*pi-x,1)/10>beta.
Arbitrarily small transition radii have theta=x, putting their
beta-ray points in the original exterior wedge outside all disks.
They remain exterior: replacing an arc in a disk preserves
winding about points outside the disk, and the infinitely small
tail homotopes in a ball missing any fixed point distinct from P.
The positive real radius misses all disks (their angles are positive)
and remains in the closed domain. Therefore EXACTLY one nontrivial
straight radial direction from P is accessible in the closed domain.

For each n the simultaneous pair of I/E similarity families
parameterized by t in [.999,1.001] is a connected positive-size
band with equal sides. As n tends to infinity all their true
vertices and protected markers tend to the SAME P along the lower
arm, uniformly in t. Their E narrow companions Z_E(t) tend to
(1,0)!=P, and all bridges have direction +x. Full limiting-direction
coverage survives on both arms. No connection between different n
at positive size is asserted. Localized I/E residual degree,
an original two-ended cap continuation, and global square exclusion
have NOT been verified. This prevents inference of two distinct
escaping directions from actual refined labels, equal sides, common
collapse point, local connected positive-size bands, and one
escaping bridge direction alone.

Paper construction independently derived by Erdős from Euclid's escaping-companion germ. Lead checked the equal-side patch separation, thickened connector order, homotopy clearance, local label and horizontal ray arguments. No numerical or Lean verification claimed.
The unrestricted square peg conjecture remains open.
