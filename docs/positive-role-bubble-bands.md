# Positive-order compensated-role bands with local transverse degree

**Exact paper obstruction to local common-foot/role arguments.**
A fixed Jordan curve can have positive-order n=(0,0,0) triples
of both prediction signs in each of two distinct local-middle
roles, at the same positive physical sides, arbitrarily near one
collapse point. The displayed local roots have nonzero signed
physical-side degree, and finite packing yields such quadruples
at EVERY sufficiently small prescribed side. The curve is NOT
claimed square-free. There is no connected continuation joining
different bubbles or scales, nor a computation of a protected
full-cell signed charge. This rules out only conclusions based
on the local data alone.

## 1. Two transverse convex prototypes

Use the right-isosceles coordinates A=(0,0), B=(1,0), C=(0,1),
Q=(1,1), so C-A=i(B-A), with positive cyclic order A,B,C.
In the matched-ends notation (X,Y,Z)=(C,A,B); A is the
right-angle vertex.

For exterior E, take the convex quadrilateral given by

    y>=-2x, y>=2x-2, y<=1, x+y<=3/2.

Its positive ordered vertices are

    U1=(1/2,-1), U2=(7/6,1/3),
    U3=(1/2,1), U4=(-1/2,1).

For interior I, take the convex triangle

    y>=-x/2, y>=2x-2, y<=1+x/2,

with positive ordered vertices

    V1=(4/5,-2/5), V2=(2,2), V3=(-1,1/2).

The vertex formulas follow from intersecting adjacent supporting
lines; all nonincident inequalities hold and consecutive edges
have positive determinants. In both prototypes A,B,C are in
the strict interiors of three different faces, in that positive
order: A on U4-to-U1 or V3-to-V1, B on U1-to-U2 or V1-to-V2,
and C on U3-to-U4 or V2-to-V3. The corresponding positively
oriented face coordinates are

    E: A(a)=(a,-2a), B(b)=(1+b,2b), C(c)=(-c,1);
    I: A(a)=(a,-a/2), B(b)=(1+b,2b), C(c)=(-2c,1-c).

Write F=C-A-i(B-A) in real and imaginary rows. Direct expansion
gives

    E: F=(a+2b-c, 3a-b),  b=3a, c=7a at F=0;
    I: F=(-a/2+2b-2c, 3a/2-b-c),
       b=7a/8, c=5a/8 at F=0.

The side s=|B-A| on each exact line of roots therefore satisfies

    E: B-A=(1+2a,8a), s^2=1+4a+68a^2;
    I: B-A=(1-a/8,9a/4), s^2=1-a/4+325a^2/64.

Fix eta=1/10000 and the normalized side band
[1-eta,1+eta]. On |a|<=.002 the E squared side is strictly
increasing (derivative >=3.728), and the I one strictly
decreasing (derivative <=-.2296875). Their values at the
two endpoints bracket [(1-eta)^2,(1+eta)^2] strictly.
Consequently for every s in this band there is exactly one
a in the indicated interval for each prototype, depending
continuously on s. Their marked face coordinates stay strictly
interior: E B x in [.994,1.006], C x in [-.014,.014];
I B x in [.99825,1.00175], C x in [-.0025,.0025];
and A x in [-.002,.002] in both.

The predictions along these families are

    E: Q=B+C-A=(1-5a,1+8a);
    I: Q=B+C-A=(1-11a/8,1+13a/8).

For E, x+y=2+3a>=1.994>1.5, hence Q is strictly
outside. For I, the three inward quantities
y+x/2, y-2x+2, 1+x/2-y equal
1.5+15a/16, 1+35a/8, .5-37a/16, respectively,
and are strictly positive throughout the interval.
Thus Q is strictly inside I.

For either convex polygon, each true opposite arc closed
by its chord bounds a convex cap on the side of the chord
not containing the missing true triangle vertex (possibly
a degenerate cap). The three winding labels n are exactly
(0,0,0). For E q=(0,0,0), since Q is outside the whole
polygon. For I Q is the square corner opposite A across
chord BC and is inside the polygon, so q_A=1, q_B=q_C=0:
Q is in the cap cut off by BC and on the missing-vertex side
of each other chord. In particular the two prediction signs
are not inferred from a numerical sample.

## 2. Nonzero local physical-side degrees

In the increasing face coordinates (a,b,c), use residual
(Re F, Im F, |B-A|-s). At a=b=c=0, the E Jacobian is

    [ 1, 2,-1 ]
    [ 3,-1, 0 ]
    [-1, 1, 0 ]

with determinant -2. The I Jacobian is

    [-1/2, 2,-2]
    [ 3/2,-1,-1]
    [-1,   1, 0]

with determinant +1/2. In both cases the first two
linear rows have rank two, with kernel the displayed
line of exact roots. The derivative of the side on that
line is nonzero throughout |a|<=.002 by section 1.
Thus the full determinants stay nonzero with the
same signs by continuity. Each prescribed-side root is
isolated in a face-coordinate neighborhood, with local
signed Brouwer degree -1 (E) and +1 (I) in this common
orientation. Direct similarities and increasing boundary
reparametrizations preserve nonzero magnitude.

This is not a conclusion from the connected similarity
band alone. For example the seemingly simpler construction
with A fixed at the right-angle corner of a convex
triangle/pentagon, and B,C sliding on its two incident
faces, has local degree ZERO: with
A(a)=(0,-a) for a<0, (a,0) otherwise,
B(b)=(s+b,0), C(c)=(0,s-c),
one has Re F=-|a|, Im F=a-b-c. The local fixed-side
zero is isolated, but shifting the real target to a
positive value removes it. The transverse prototypes above
avoid this defect.

## 3. Choose the local-middle role by a narrow neck

For ANY desired middle M in {A,B,C}, choose an oriented face
of the prototype and a neck interval centered at the indicated
fraction of that face, with half-width 1/50 times face length:

| M | E face and center | I face and center |
|---|---|---|
| A | U2-to-U3, 1/4 | V1-to-V2, 3/4 |
| B | U4-to-U1, 1/4 | V3-to-V1, 1/4 |
| C | U4-to-U1, 3/4 | V3-to-V1, 3/4 |

Each neck is strictly inside the positive opposite arc missing
M, uniformly throughout the band. For M=A the E cut face is
strictly between B,C, and the I center has x=1.7 well after
B on the B face. For M=B and C the neck is before and after
A respectively: the E center x=-.25 or .25, the I center
x=-.55 or .35. The half-widths and |a|<=.002 ensure no
mark touches the removed interval. Calling its earlier and
later endpoints L,R, the remaining positive polygon arc
R-to-L meets the three true marks with M in the middle.

## 4. Embed the bubbles into one oscillating Jordan germ

Let P=0, r_n=4^{-n}, e_n=2^{-n-5}, n>=1.
On (0,1] set a continuous angle theta(r)=e_n on each
plateau [.9r_n,1.1r_n], theta(.5r_n)=2*pi-2e_n,
interpolate linearly on remaining gaps, and set theta=e_1
above the outermost plateau. Put

    delta(r)=min(theta(r),2*pi-theta(r),1)/10.

Use lower and upper polar arms r exp(i theta(r)) and
r exp(i(theta(r)+delta(r))). Traverse upper outward,
the major unit-circle arc positively through direction 0
to the lower arm, and lower inward. Distinct angular
functions and strictly increasing radii embed both arms,
meeting only at P. This is a positive Jordan curve, whose
local exterior wedge is theta<angle<theta+delta, connected
to the omitted outer circle arc. Its closed domain contains
the positive real radius.

Fix ANY two distinct roles M_1,M_2. At a chosen center
P_j=k r_n u_n on the lower plateau, u_n=exp(i e_n),
and a small physical scale h, rotate each prototype by a
direct similarity of scale h so its chosen oriented neck
face points along +u_n (outward along the plateau).
Translate the neck midpoint to P_j+4h i u_n. In local
orthonormal coordinates (u_n,i u_n), if w denotes the
normalized half-width of the neck, its endpoints are
R=(w h,4h), L=(-w h,4h). The whole convex polygon lies at
height >=4h on the left of this supporting oriented face.
Place original lower-arm anchors O=(w h,0), I_0=(-w h,0),
and replace the inward original segment O-to-I_0 by

    O -> R -> remaining convex polygon arc R-to-L CCW
      -> L -> I_0.

This path is simple: the polygon lies above its supporting
neck line, the disjoint vertical corridor sides meet it
only at the respective endpoints, and the remaining polygon
arc is embedded. As oriented cycles,

    Gamma_new - Gamma_old - polygon
       = O-to-R-to-L-to-I_0-to-O,

the positive boundary of the rectangular corridor. The
original and replacement paths coincide outside this patch.

The I polygon diameter is <3.4, the E diameter <2.3.
The E Q(a) is within distance <2.6 of any neck midpoint
(use the listed vertex bounding box and |a|<=.002).
Hence the entire polygon, corridor, marks and predictions
are in a disk of radius 8h about P_j. All true marks
miss the corridor: if on the supporting neck face, they
are strictly away from the removed interval. In I, Q is
strictly interior to the polygon and above the neck face.
For E and either A-face neck, Q lies strictly on the
polygon's side of that supporting line (y+2x=3-2a>0).
For E cut-face neck, the projection fraction of Q onto
U2-to-U3 is .625+9.75a, in [.6055,.6445], strictly away
from [.23,.27]. So Q misses the rectangle, and its
distance from the neck midpoint <2.6h puts it strictly
above the original lower plateau line. All positive-height
marks and predictions belong to the old exterior wedge
provided the disk's angular deviation is <delta.

## 5. Finite packing: every sufficiently small prescribed side

Set q=(1+eta)/(1-eta)>1, and choose an integer K>=1
with q^{-K}<=1/8 (e.g. K=ceil(log(8)/log(q))).
Let N=4(K+1) and kappa=1/(10000(N+1)).
Define H_n=kappa r_n sin(e_n).
At each plateau n use all level scales

    h_{n,l}=H_n q^{-l},       l=0,...,K.

At each level insert four separate bubbles of this SAME
scale (the two signs for EACH of M_1,M_2).
Use N distinct center factors

    k_j=.92 + .16 j/(N+1),       j=1,...,N

and assign the level/sign/role combinations bijectively.
Each center is at k_j r_n u_n. Its disk radius is at most
8H_n, and center spacing is .16r_n/(N+1)>16H_n
because 16kappa<=.0016/(N+1). Disks are therefore
pairwise disjoint within the scale. They lie well inside
the plateau by the center range [.92,1.08] and
8H_n/r_n<=8kappa<.001. Different-scale disks are disjoint
as well. Their angular deviation from e_n is at most

    arcsin(8kappa sin(e_n)/.92)<e_n/10=delta,

using sin x>=x-x^3/6 and sin x<=x. Each disk misses the
upper arm, and every polygon point of positive height is
in the original exterior wedge. Only the original straight lower plateau line can enter a disk
from that arm; its unremoved portions have height 0 and miss
the positive-height replacement except the two anchors.
All marked points and predictions therefore satisfy the
exterior/corridor separation from section 4.

The replacements at all n are simple, in isolated disjoint
disks accumulating only at P. Parametrize each path on the
removed original subarc interval; the uniform radial bounds
give continuity at P and disjointness gives injectivity.
The outer circle is unchanged, hence so is positive
orientation: this is one fixed Jordan curve.

The normalized side band [1-eta,1+eta] at level l
becomes [h_{n,l}(1-eta),h_{n,l}(1+eta)]. Consecutive
bands touch at endpoints by definition of q. Moreover

    H_{n+1}/H_n = 1/(8 cos(e_n/2)) >=1/8.

The last band's lower endpoint is <=H_n(1-eta)/8
<=H_{n+1}, and the first's upper endpoint exceeds H_n.
Thus the finitely many bands cover the entire interval
[H_{n+1},H_n]. Every sufficiently small prescribed side
s>0 occurs in one level of a plateau n, with four genuine
roots there of the SAME side s. As s tends to zero,
the plateau can be chosen with n tending to infinity.
For any one level, varying the prescribed side continuously
over its band gives the simultaneous connected quadruple
family, including the transverse local degree signs on
its interior. Touching/overlapping numerical side bands
at different levels do NOT connect their configurations.

## 6. Exact signs, winding labels, roles and limiting point

For a chosen bubble and side, the direct similarity
preserves all true-leg relations and positive order. Its
prediction has Jordan winding equal to the prototype's:
the old-domain and corridor terms in the cycle identity
of section 4 vanish, since Q is strictly outside both.
Other bubbles contribute zero winding about this Q, as
their disks miss it. An infinitely small tail of replacements
can be homotoped inside a ball about P missing any fixed
positive-scale Q. Thus the exact prediction signs are
preserved.

For each opposite-arc-with-return-chord loop, if its arc
does not contain the neck interval, the loop is unchanged
from the prototype. If it does contain the neck, the
difference from the prototype loop is the original full
Jordan cycle plus the corridor cycle and the other bubble
replacement differences. Every one has zero winding about
the relevant true observer and prediction: they are
strictly outside the old domain/corridor and all other
disks. The compared loops miss those observers. Thus
the full-curve labels are exactly positive order,
n=(0,0,0), with q=(0,0,0) in E and q_A=1,q_B=q_C=0
in I. The local degree calculation is unchanged since
the local face neighborhoods at the marks miss the neck
and all other patches.

At every sufficiently large n all true parameters of
each bubble belong to one short cyclic interval near P
(by inverse continuity of the final Jordan embedding).
Along it the marked order has the chosen M in the
middle, by section 3. The complementary gap is unique
largest; the adaptive local-middle role is exactly M.
The four sign/role placements near P at equal side have
their true marks in four disjoint disks, hence share no
genuine mark, in particular no ordered base. All their
vertices tend to P as n grows, uniformly over their
bands.

For completeness, both arms retain all 360 degrees of
limiting directions at P on the unchanged transition
portions. For beta in (0,2*pi), choose x<beta sufficiently
close that x+min(x,2*pi-x,1)/10>beta. Infinitely small
transition radii have theta=x; the beta-ray points there
lie in the old exterior wedge outside all disks and remain
exterior by winding homotopies missing them. The positive
real radial segment misses all disks (their angles are
positive) and remains in the closed domain. Thus P has
exactly one nontrivial accessible straight radial direction
in its closed domain.

## 7. Explicit opposite-degree partner roots and local folds

The displayed transverse roots also have an explicit cancellation
mechanism, so they should not be treated as isolated active seed
groups. At each band side, the second root of the same quadratic
side equation on the same line F=0 has parameter

    E: a'=-1/17-a,          I: a'=16/325-a.

Thus the partner ranges are contained respectively in
[-.060824,-.056823] and [.04723,.051231]. All their A,B,C
coordinates remain in the strict interiors of their original
faces, outside every chosen neck. In E the partner B has x
between .817 and .830, C has x between .397 and .426,
and A has x near -.059. In I the partner B has x near 1.043,
C has x near -.062, and A has x near .049. These are all
well separated from the polygon vertices and the neck intervals.

The E partner prediction satisfies x+y>1.817>1.5, still
strictly outside the convex polygon; for the cut-face neck
its projection fraction .625+9.75a' is in (.031,.072),
outside [.23,.27]. For either A-face neck it is above
the neck line as before. The I partner prediction still
satisfies the three strict interior inequalities (in
particular 1+x/2-y>.38). Predictions and marks all stay
inside the original isolation disk (E Q coordinates in the enlarged
range x∈[.99,1.305], y∈[.513,1.016], hence within distance 3
of any neck midpoint; I Q remains inside its polygon) and away from the old
domain and corridor where required. Hence these partner
roots have the SAME refined labels, prediction signs and
local-middle roles as the displayed roots. Reflection
about the vertex of the respective side quadratic reverses
its derivative, so their local signed physical-side degrees
are exactly opposite. The two designated contributions
in each bubble therefore cancel algebraically; no assertion
is made about other roots of that bubble or whole cell.

The two face-coordinate roots are joined along the linear
F=0 family in their respective face interiors. Its minimum
side occurs at a=-1/34 in E and a=8/325 in I, with
s^2=16/17 and 324/325 respectively, both positive.
For I and for E with an A-face neck the labels and signs
persist along this whole folded family. This connects two
opposite initial-side charges by a local positive-size
excursion, NOT a protected active component leading to
a remote small-size end.

There is an additional explicit failure of square exclusion
for the E cut-face neck used when M=A. Along the connecting
line its Q projection fraction .625+9.75a passes through
both .27 and .23. At either equality (a between -.041
and -.036) the true marks remain strict face-interior,
and Q is on the corresponding vertical corridor side:
its height below the neck line is (x+y-1.5)/sqrt(2)>0
and <4 in normalized units, and its tangential coordinate
is exactly that side's. Hence these intermediate placements
are actual positive-size inscribed squares. The prediction
goes from exterior to corridor interior and then exterior
again. The two endpoint charges still cancel in the same
exterior sign, but a sign-preserving connection through
the whole face line is NOT asserted in this cut-neck case.

This cancellation example locates an additional constraint
of an actual nonzero signed active seed group: an individual
transverse root with nonzero index is insufficient if its
component connects to a compensating charge on the initial
face (or, as here in one neck choice, crosses square contact).

## 8. Scope

The compensated all-gap alternative's local geometry,
even combined with nonzero isolated signed physical-side
degrees at every sufficiently small side, simultaneous
connected local bands, a common collapse point, and
different local-middle roles, does not alone force a
shared pair. This curve may have squares elsewhere (or
inside its bubbles); no square exclusion is claimed.
Other roots may cancel the displayed local charges; no
original marked/full-cell degree or cap selection has
been computed. In particular the fixed-seed connected
continuation through a positive-size excursion remains
a genuinely stronger hypothesis. No connection between
different bubbles or scales is claimed.

Paper construction and local-degree checks by the research
team; no numerical or Lean verification claimed.
The unrestricted square peg conjecture remains open.
