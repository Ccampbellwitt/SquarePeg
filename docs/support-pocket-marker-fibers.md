# Support-pocket cuts and complete interior marker fibers

**Conditional paper-level degree consequences under square exclusion,
with an exact Jordan countermodel to a local crossing shortcut.**
The example below asserts neither global square exclusion nor a global
odd degree. See [three-support-sectors](three-support-sectors.md) for
the actual gap-degree and compactness hypotheses.

## 1. Support-free cells and anchored-cut degree

Write H=conv(Gamma), the compact convex hull of the Jordan curve,
and K for its closed Jordan interior. Thus K is contained in H.
The set S=Gamma intersect boundary(H) is exactly the supporting
boundary marks, a closed set containing at least three distinct
points. A wide true observer and any genuine open-segment marker
from a boundary vertex to a strictly interior prediction belong to
int(H), hence are outside S.

The cyclic order of S on Gamma agrees, up to reversal, with its
order on the boundary of H. Indeed, if four distinct contacts had
incompatible orders, two disjoint compact subarcs of Gamma would
connect alternating endpoints on the boundary of the convex disk H.
This violates the planar crosscut lemma. For arcs with additional
boundary contacts, first perturb their interiors slightly inward
toward a fixed interior point, preserving endpoints and disjointness
(the two original compact arcs have positive distance), then apply
the usual crossing lemma for paths in a disk. Fix one orientation
with any three distinct contacts; the four-point test determines
every other contact's order.

A maximal open support-free parameter cell J therefore has distinct
supporting endpoints a,b, with an open hull boundary arc between
them containing no Gamma point. Every extreme point of H belongs
to Gamma: in its finite convex-combination representation, an
extreme point can only be represented by itself. Thus this open arc
has no extreme point. Every nonextreme point of the boundary of a
full-dimensional planar convex body is in the relative interior
of a supporting straight segment. The supporting edge is locally
constant on the open arc (overlapping edge interiors have the
same line); by connectedness the hull arc is the open segment (a,b).

We may use maximal support-free cells, not just three chosen cuts,
for the clopen degree partition. On a compact positive-gap row
or band the selected roots of a protected mark have positive
parameter distance from S. Only finitely many complementary cells
can meet this compact set. Additivity on a fixed row chooses an
odd cell, and its degree persists on every positive-gap band by
compact/clopen continuation. This works for several protected marks
simultaneously, refining by their fixed cell choices.

Suppose an actual selected class has odd mod-two degree for the
directed gap h from U to V, and U is confined to one fixed
support-free cell J. For ANY parameter s outside closure(J), the
anchored cut V=s also has odd degree. Here s denotes a parameter,
not a physical side. To see this choose h_s(u)=(s-u mod 1), a
continuous function on J uniformly bounded away from 0 and 1.
Its gap graph lies strictly inside a compact band [delta,1-delta].
In the ordinary joint degree with last scalar row initially
h-h0 (h0 inside the band), replace that row by h-h_s(u) via linear
interpolation. On all selected underlying residual zeros the last
row's strict end signs agree. Compact clopen isolators for the
selected residual roots on the band prevent escape across other
walls, so this is the same degree. On the final cut, coordinate
shearing changes the last row to the V-parameter row at s,
with unit absolute local factor. Ordinary residual elimination
gives the anchored degree. This also works for additional genuine
marks and scalar marker equations, with their own compact root
hypotheses. No discontinuous selection is carried through the
homotopy.

A weaker existence proof supposes V avoids s, lifts V and U to the
interval cut at s, and splits by strict lift order. Since U stays
uniformly away from its ends, one order forces h bounded away
from 1, the other away from 0. Each clopen sector misses a
positive row and has zero degree. The sheared-row proof retains
the anchored degree, not only existence.

If several protected marks have fixed cells and the class has
nonzero gap degree, the closures of ALL those cells share a
point: take actual roots on gap rows tending to zero, use
positive-size compactness and uniform parameter collapse from
three-support-sectors, and pass to a subsequence. Distinct
maximal cells can therefore only meet at a common supporting
endpoint. In the two-wide case with odd true-pair degrees
involving the remaining narrow vertex V, that vertex has nonzero
anchored degree at every parameter outside the intersection of
the two protected cell closures (use the wide mark whose cell
closure misses the parameter). Additional protected marker
marks of the same gap color extend this conclusion to their
cells when their V-pair degree is odd.

## 2. Conditional angular obstruction at a visited support

At a hull support p all vectors from p into H lie in a closed
convex tangent cone of aperture alpha<=pi, and rays into int(H)
are strict interior rays of this cone. Suppose V=p is a true
triangle mark and the other two true marks are wide. If Q is
strictly inside K, the two adjacent square vertices to V are
each in int(H): either both wide true marks, or one wide true
mark and Q. Their rays are orthogonal, so alpha>pi/2, strictly.
This holds irrespective of which square vertex V is.

For an exterior prediction we only use the two other true rays;
they make the true triangle angle at V (pi/2 or pi/4), giving
alpha strictly greater than that angle.

Consequently an odd interior two-wide actual class cannot exist
on a hull with three distinct corners of aperture <=pi/2.
Its nonwide V must visit every support outside the common
closure of the wide cells, which contains at most two supports
(if the cells differ, at most one). At least one corner is
forbidden. If the two wide cells are distinct, two forbidden
corners suffice. More generally every forbidden support must
lie in their common closure. This is conditional on hull
shape; arbitrary hulls need not have any sufficiently sharp corner.

## 3. Exterior pockets and complete marker cell constraints

The support-free arc J plus its hull segment [a,b] forms a
Jordan loop. Its bounded interior O lies in H, touches the hull
boundary only along that segment in its closure, and lies in
H minus K. Indeed Gamma minus J (excluding endpoints) avoids
the loop, is connected, and contains a third support outside
that segment, hence stays outside O. The open chord has no
Gamma contact. Points of O near the chord can reach the exterior
of H across it without crossing Gamma, so all connected O lies
in the exterior of Gamma. This is a pocket boundary, not a
convexity assertion about the original Jordan interior.

Consider a true triangle with Q strictly inside K and complete
opposite-arc marker R in (T,Q), as in [observer-markers](observer-markers.md).
For any fixed support-free cell L with T outside closure(L),
close its entire arc by its hull segment. The two observers T,Q
are outside this closed pocket loop: T is a distinct boundary
mark outside L and its endpoints, Q is in int(K).
The argument of (T-R)/(Q-R) around the complete loop has total
increment zero by their equal (zero) windings. Its hull chord
contains no open-segment marker, since Q is strictly inside H
and T in H, so (T,Q) is in int(H). Thus the full marker count on
L is zero (signed with consistent orientation, hence modulo
two). This argument is valid for arbitrary nonisolated
half-integer crossings by the lifted scalar level-degree formula.

If neither endpoint of the opposite arc belongs to closure(L),
the opposite arc either contains all of L or none. When T is
outside closure(L), the full fiber therefore has zero degree.
When T is in L, the opposite arc missing T necessarily excludes
all of L, also giving zero. In the uses below we avoid T on a
boundary cut; no endpoint convention ambiguity is needed.

**Cell-incidence consequence.** Fix inside sign and two wide
true observers T1,T2 with cells J1,J2, and narrow true vertex V.
Retain an actual globally clopen four-mark selection with a
fixed marker type T and one fixed marker cell L, retaining the
COMPLETE opposite-arc marker fiber in L. Do not retain just an
arbitrary subset of half-integer levels or a chosen point of
the fiber. Assume both wide/narrow true-pair gap degrees of
this MARKED selection are odd.

If T=T1 is wide, L must be J2, the cell of the OTHER wide
observer. Otherwise choose a parameter s outside closure(L)
union closure(J2); such an s exists, since two distinct
complement cells cannot have closures covering the circle when
the support set contains at least three points. The sheared
V=s cut retains the odd T2/V marked degree. On every actual
base triangle there both opposite-arc endpoints T2,V avoid
closure(L). T1 either lies in L, in which case the opposite arc
misses L, or is in a different support-free cell, in which case
its complete L-fiber has zero degree by the pocket calculation.
Thus the anchored marked degree is zero by the scalar fiber
product rule, a contradiction. The statement with T1,T2
exchanged follows identically.

If T=V is the narrow vertex, L must be one of J1,J2. If not,
choose s outside closure(L) union closure(J1) and use the
T1/V marked degree. Both opposite-arc endpoints T1,T2 avoid
closure(L) and T=V=s does also. Again every complete L-fiber
has degree zero, contradicting the anchored cut.

The product argument uses base compactness on a positive-gap
band from the chosen wide cell's clearance from s. Actual marker
roots on that band are compact since the opposite arc excludes
T, its other true endpoints are off TQ, and Q is off Gamma.
No marker can meet a support cut since it lies in int(H).
Fiber-local degree is thus computed with finite compact
isolators. If a cell fiber splits into several half-integer
levels, the zero result is for their SUM. Arbitrary extra
truncation by level or graph selection may destroy the zero
result and needs its own fiber proof. Other inherited weights
are allowed only if they select whole base classes and retain the
complete L-fiber. The conclusion requires the odd true-pair
degrees of the marked selection itself, not of an unrelated
unmarked base. They follow in the odd complete-marker product
setting from the break-color identity if some true-pair
marked degree is odd and both wide true marks are protected.

If both wide marker fibers have odd parity, the five-mark product
(the two open segments meet only at Q) has distinct genuine marks
and inherits the stated cell constraint with its own degree
hypotheses. Each marker occupies the OTHER wide's cell. When
the two wide cells differ and meet at a unique support parameter,
their order constraints do not force crossing. In an odd class
with these two fixed neighboring cells, the narrow V cannot
occupy a cyclic interval between protected marks lying wholly in
the union of these cell closures: then V would avoid a parameter
outside that union, contradicting the anchored-cut degree. So V
occupies the complementary cyclic interval, outside the consecutive
protected block in the two neighboring cells. The example below
has all these local incidences, with V itself an exterior support
parameter outside both cell closures.

## 4. Exact Jordan example: two odd markers in opposite pockets

Normalize the square triangle
    A=(0,0), B=(1,0), C=(0,1), Q=(1,1).
Take the positively oriented simple hexagon with successive
vertices A,P,B,S,C,R where
    P=(20,-10), S=(100,100), R=(-10,20).
Its convex hull is the quadrilateral A,P,S,R. B,C lie strictly
inside it. Its support contacts are exactly the full edges A--P
and R--A, with their endpoints, and the point S. In particular
the open arcs P--B--S and S--C--R lie in int(H), by convexity
and the strict interior position of B,C. Simplicity and positive
orientation also follow by viewing the hexagon as the union of
the triangles A,P,B; B,S,C; C,R,A; and A,B,C with pairwise
disjoint open interiors. The first cap is below the horizontal
axis, the third left of the vertical axis, the cap B,S,C lies
on the x+y>=1 side, and A,B,C is the central triangle. Q is
strictly inside B,S,C (its barycentric weights there are
99/199,1/199,99/199).

Use the orientation-preserving affine coordinates
    z=(3(x+y-1), y-x).
Then
    z(A)=(-3,0), z(B)=(0,-1), z(C)=(0,1),
    z(Q)=(3,0), z(P)=(27,-30), z(R)=(27,30),
    z(S)=(597,0).
The closed disk |z|<=2 is strictly inside the triangle A,P,R
and hence strictly inside the new convex hull: distance from
0 to each of the two lines through z(A) is 3/sqrt(2)>2, and
the third triangle line is z_x=27.

Define the exact annular twist homeomorphism in these coordinates,
using complex notation:
    H_tw(z)=exp(2*pi*i*f(|z|))*z,
    f(r)=1                  for r<=5/4,
         (2-r)/(2-5/4)      for 5/4<=r<=2,
         0                  for r>=2.
Its inverse uses -f and preserves r. It is the identity on
the inner disk (integer full turn) and exterior of the outer
disk. Conjugate by the affine coordinate change and apply it to
the hexagon boundary. The result is Jordan, with its entire
hull unchanged and exactly the same support contacts: the map
is supported strictly inside the hull. The maximal support-free
cells J_B=(P,S) and J_C=(S,R), in positive boundary order,
contain B and C respectively and their closures meet precisely
at S. Importantly, the narrow vertex A is a support parameter
OUTSIDE both of these cell closures, not their common endpoint.
All triangle vertices and Q are fixed by the map, and Q remains
strictly inside since the bounded Jordan interior is mapped to
the bounded Jordan interior.

Compute true opposite-arc n and predicted q windings in the
positive-boundary convention of observer-markers.

* Before twisting n=(0,0,0). The opposite arcs at B,C close
  to the small caps C--R--A--C and A--P--B--A, respectively.
  Neither contains its true observer (nor Q): the first is
  in x<=0, the second in y<=0. At A, the opposite arc
  B--S--C lies strictly on one side of its support line.
  The prediction q=(1,0,0): Q is inside B--S--C--B as
  verified by the barycentric weights, and outside both
  other caps.
* The edge P--B enters the annulus once: in z-coordinates
  both coordinate magnitudes decrease monotonically to
  z(B). Its lifted rotation about the disk center gains
  +2*pi from twisting. The edge C--R exits once, with
  magnitudes increasing, and gains -2*pi. Each difference
  loop along the annulus stays outside the inner disk, so
  has the same winding about every point inside it, in
  particular the relevant other true observer. The original
  and final chord are the SAME straight chord. Thus true
  n_C gains +1 and n_B gains -1. Winding n_A stays zero
  since A is outside the twist disk.
* All q windings stay fixed: changed arc pieces are supported
  in the disk missing Q, with entry/exit endpoints unchanged
  after the full turn. Their difference loops have zero
  winding about Q. This compares original/final straight
  closing chords, not twist images of those chords.

Therefore the exact configuration on this curve has
    n=(0,-1,1), q=(1,0,0), epsilon=+1.
Its genuine interior marker counts are
    m_A=1+n_A-q_A=0,
    m_B=n_B-q_B=-1,
    m_C=n_C-q_C=+1.
Both wide complete marker fibers have odd nonzero signed mass,
and they occupy DIFFERENT pockets. A marker M_B is on the
opposite arc C--R--A, but cannot be on the hull edge R--A
because (B,Q) is strictly inside H. It therefore lies in J_C.
Likewise M_C of A--P--B lies in J_B, not on the hull edge A--P.
The half-integer count identities guarantee actual open-segment
roots even for nontransverse crossings. Here A is the narrow
support vertex of hull angle >pi/2 (the hull directions A--P and
A--R have negative dot product), as required by the cone condition. At P and R the other hull angles are
also >pi/2: the adjacent ray dot products are both -500.
The only hull corner with angle <=pi/2 is S, the common
closure of the two wide cells; every other support has aperture
>pi/2. Thus this local example does not violate the new angular
necessary condition at any externally forced support parameter.

For any such chosen markers M_B lies on the vertical open
segment BQ and M_C on the horizontal open segment CQ. Their
protected cyclic order is M_C,B,C,M_B (with shared support S
between B,C, and narrow V=A outside that protected block).
Thus the endpoints of the segments C--M_C and B--M_B
alternate on the actual Jordan curve. The segments are
nevertheless DISJOINT, since their two full rays meet only at
Q and both markers are strictly before Q. This falsifies a
local crossing-only shortcut even with an actual inside
prediction, two wide true observers, distinct support pockets
with common closure S, narrow V at an exterior support cut,
and nonzero complete marker fibers. The ordinary planar
crosscut theorem cannot apply: neither segment is proved confined
to the same Jordan disk interior nor to a common exterior pocket.

No assertion of global square exclusion or a globally odd
continued marked class is made for this example. We do not
assert a nonzero anchored triangle degree. It is a pointwise
geometric and actual marker-fiber countermodel at a support
outside the two wide cells. Global degree selection and
positive-size fourth contact remain open.

Independent Erdos paper audit; no numerical approximation is
used in this construction.
