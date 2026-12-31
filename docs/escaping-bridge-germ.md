# An oscillating Jordan germ with actual escaping ray bridges

**Paper counterexample to pointwise two-direction forcing.**
This is not claimed square-free, and the configurations below
are a sequence, not an original connected cap continuation.
Its purpose is to show that the refined E labels, full limiting
direction coverage on an arm, and actual strict interior
Y-to-Z bridges with remote Z do not alone produce two distinct
accessible radial directions.

## 1. Two polar arms and one accessible radial direction

Let $P=0$, $r_n=4^{-n}$ and $\epsilon_n=2^{-n-5}$, $n\ge1$.
Choose a continuous positive polar angle function on $(0,1]$:
it is constant $\epsilon_n$ on each plateau
$[.9r_n,1.1r_n]$, reaches $2\pi-2\epsilon_n$ at radius
$.5r_n$ between consecutive plateaus, and is linearly
interpolated in radius on the gaps. Above the outermost
plateau keep angle $\epsilon_1$. Put

$$\delta(r)=\frac1{10}\min(\theta(r),2\pi-\theta(r),1)>0.$$

The upper and lower arms are
$r e^{i(\theta(r)+\delta(r))}$ and $r e^{i\theta(r)}$.
They are injective by their radii, disjoint for positive radii,
and extend continuously to P. Traverse the upper arm outward,
then the major unit-circle arc positively from its endpoint to
the lower endpoint (through direction 0), then the lower arm
inward to P. This gives a positive Jordan curve. The exterior
near P is the narrow wedge of angles strictly between the two
arms; it connects to the omitted outer-circle arc. In particular
the entire positive real radius is in the closed Jordan domain.

Both arms have all directions as limiting directions at P:
the continuous angle oscillates between values tending to 0
and $2\pi$, and the upper angle is between $\theta$ and
$\theta+\min(\theta,2\pi-\theta)/10$.

## 2. Local polygonal replacements

Use Cartesian unit vectors $e_x,e_y$. Let
$u_n=e^{i\epsilon_n}$, $P_n=r_n u_n$ and

$$h_n=r_n\sin(\epsilon_n)/1000.$$

Replace the small lower-arm subarc, in its positive traversal
from $O_n=P_n+4h_nu_n$ to $I_n=P_n-4h_nu_n$, by the
polygonal arc

$$O_n,\ C_n,\ Y_n,\ B_n,\ A_n,\ I_n,$$

where

$$
Y_n=P_n-2h_ne_y,\qquad
A_n=Y_n-3h_ne_x,\qquad
B_n=Y_n-2h_ne_x-h_ne_y,\qquad
C_n=Y_n-2h_ne_x+h_ne_y .
$$

The whole patch lies in the closed disk of radius $4h_n$ about
$P_n$. Its radial distances belong to $[.996r_n,1.004r_n]$,
strictly inside the plateau. Those disks are pairwise disjoint,
accumulating only at P. They meet no upper arm since on
this plateau $\delta=\epsilon_n/10$ and the disk angular
deviation $\arcsin(.004\sin\epsilon_n)<\epsilon_n/10$
(using $\sin(\epsilon_n/10)> .004\sin\epsilon_n$ for
$0<\epsilon_n<.1$). Indeed the
non-anchor vertices lie strictly on the clockwise side of the
lower plateau line: the relevant determinants divided by h_n
are $-2\cos\epsilon_n$, $-2\cos\epsilon_n+3\sin\epsilon_n$,
$-3\cos\epsilon_n+2\sin\epsilon_n$ and
$-\cos\epsilon_n+2\sin\epsilon_n$, all negative. Their angles
remain positive, since every point in the patch disk has
angular deviation at most

$$\arcsin(4h_n/r_n)
=\arcsin(.004\sin\epsilon_n)<\epsilon_n/2.$$

The polygonal patch is simple. In coordinates relative to Y_n
with unit h_n, the three central points C,Y,B are (-2,1),
(0,0),(-2,-1), followed by A=(-3,0). O has first coordinate
$4\cos\epsilon_n>3$ and second coordinate
$2+4\sin\epsilon_n>2$; I has first coordinate
$-4\cos\epsilon_n<-3$ and second coordinate
$2-4\sin\epsilon_n>1$. The segment O-to-C lies above height
1 except at C, C-to-Y is in nonnegative heights and first
coordinate [-2,0], Y-to-B is below height 0 except at Y,
B-to-A lies with first coordinate [-3,-2] at nonpositive
height, and A-to-I lies to their left. Thus nonadjacent
segments are disjoint. The patch meets the original radial
line only at its anchors and lies on the side originally
inside the Jordan domain. Replacement in the isolated disk
cannot meet any other part of either arm.

Perform all the replacements. Since their disjoint disks
shrink to P, the result is still a Jordan curve, with the same
outer arc and orientation. For example parametrize each patch
continuously in the former subarc's parameter interval;
the only accumulation of changed intervals is at P, where both
old and new images tend uniformly to P. Injectivity follows
from the disjoint isolated disks and simple patches. The
patches carve local notches into the original interior; all
original exterior wedge points remain exterior. This can also
be seen by a local homotopy in each patch disk between the
polygonal path and its removed radial segment: winding around
any point outside the disks is unchanged. For a point distinct
from P the infinitely small tail can be homotoped entirely
in a ball missing it.

The unchanged polar transition portions still give every
limiting direction on both arms. For any direction
$\beta\in(0,2\pi)$ choose an angle x just below beta with
$x+\min(x,2\pi-x,1)/10>\beta$. Arbitrarily small transition
radii in the gaps between plateaus have $\theta=x$,
so the ray of angle beta meets the original exterior wedge
at those radii, outside all replacement disks. Those points
remain exterior. In contrast the positive real radius misses
the patch disks, whose angles are positive, and remains in
the domain. Thus precisely **one** nontrivial straight radial
direction from P is in the closed domain.

## 3. Genuine refined E configurations

For every n, the indicated points satisfy

$$
B_n-A_n=h_n(1,-1),\quad C_n-A_n=h_n(1,1)=i(B_n-A_n),\\
Q_n=A_n+(2h_n,0)=Y_n-h_ne_x .
$$

The side is $\sqrt2h_n>0$, and Y_n is the beyond-Q marker
at coefficient 3/2 on the diagonal ray from A_n. The boundary
order is reverse: C-to-Y-to-B-to-A lies on the same local
arm. Short/long arcs below refer to positive C-to-B and B-to-C
respectively. The short arc closed by BC is the clockwise
triangle C,Y,B; it contains Q strictly, excludes A, and
misses the ray beyond Y. Thus $q_A=-1,n_A=0$. The B-to-A
arc is a straight edge, so its closed path is null and
$q_C=n_C=0$.

The full ray from Y_n in direction $e_x$ meets the curve
next at the outer point

$$
Z_n=(\sqrt{1-y_n^2},y_n),\qquad
y_n=r_n\sin\epsilon_n-2h_n>0.
$$

To verify this, any such point to the right of Y_n has radius
at least $|Y_n|\ge r_n-2h_n$ and angle at most
$\arcsin(y_n/(r_n-2h_n))<\epsilon_n$;
the strict inequality follows from
$r_n\sin\epsilon_n-2h_n<(r_n-2h_n)\sin\epsilon_n$.
All unmodified outer portions of the arms at these radii
have angles at least $\epsilon_n$ by the record-low plateau
construction. Earlier outer patches have minimum angle
strictly greater than $\epsilon_{m+1}\ge\epsilon_n$ from
the deviation bound in 2. Later inner patches lie at radii
at most $1.004r_{n+1}$, so entirely to the left of Y_n.
In the n-th patch itself the only segment with first
coordinate beyond Y_n is O-to-C, strictly above height y_n.
Consequently the open horizontal segment from Y_n to Z_n
has no boundary intersection. Its outer end is on the
major unit-circle arc (angle smaller than $\epsilon_1$),
so it lies in the interior by the orientation of the outer
arc and the absence of any intervening intersection.

At Y_n the C-to-Y-to-B boundary path crosses this horizontal
line from above to below. Its local clockwise notch to the
left of Y_n is exterior, whereas the right side just shown
is interior. Q_n lies on the horizontal segment to the
left, strictly inside the notch triangle and with no further
boundary hit before Y_n. This follows from the explicit
patch coordinates; the other boundary portions are separated
from its disk. Hence Q_n is strictly exterior.

The total chord identity in reverse order gives
$\sum n_T=1$, while $\sum q_T=0$ because Q is exterior.
Together with the short and straight arc windings above,

$$n=(0,1,0),\qquad q=(-1,1,0).$$

Near Y_n on the exterior side of the ray, the short winding
is -1 and total winding zero, hence the complementary
long winding is 1; the long arc and its chord miss Y_n, so
$W_l(Y_n)=1$. The true observer residue from B to C at Y_n
is the negative acute angle $-2\arctan(1/2)$, giving true
increment $2\pi-2\arctan(1/2)>3\pi/2$. Since Z_n lies
outside the short triangle and belongs to the long arc,
$W_s(Z_n)=0$. Thus these are genuine ordered five-contact
E configurations and each open bridge $(Y_n,Z_n)$ is
strictly interior.

## 4. Limiting behavior and scope

All three true base vertices and Y_n tend to P along the
one lower arm, which retains all 360 degrees of limiting
directions. The side tends to zero. The narrow long
companions $Z_n$ tend to $(1,0)\ne P$; every bridge has
the same direction $e_x$ and leaves the unique accessible
radial direction in the limit.

This is an exact construction of a fixed Jordan curve,
not merely an abstract scalar ray-color model. Nevertheless
it is only a sequence of actual E placements. It imposes
no global square exclusion and does not produce actual
connected original degree-carrying cap excursions between
them. Those are essential potential additional hypotheses.
In particular the construction does not contradict a
future theorem deriving two different accessible directions
from the original full connected selection. It only rules
out deriving them from the pointwise refined labels,
wide-Y collapse, strict beyond-Q bridges, companion
escape, and all-direction coverage alone.

Paper construction independently audited by Erdős (patch geometry, exterior sign and refined windings, strict bridge clearance, full-direction arms and unique access). The [same-side paired germ](refined-same-side-oscillating-germ.md) strengthens this to simultaneous I/E positive bands. No new computational or Lean certificate is asserted.