# C4 priority audit: both essential legs and an exact countermodel to automatic contact descent

2026-12-14. No new geometric premise. C4/ROOT OPEN. Paper-level consequence of the audited essential-triple extraction; exact rational counterexample to a particular attempted implication (not to square peg, nor to the full square-free-hypothesis chain). No machine-verified theorem claimed.

## 1. Both shorter leg phases are absolutely nonliftable on one ordered continuum

Use the proper-degree boundary argument on the h-ordered open component U^+ in the ordered chord cylinder S^1 x (0,1), taking its closure in S^1 x [0,1]. This compactification separates the two diagonal sides; the same boundary-exhaustion argument proves absolute nonliftability of F_A=alpha(H)/alpha(A) on the boundary (see fixed-triple-type-ordered-collapse.md and the expanded degree audit). Extract a compact connected component K with absolute nonliftability by the clopen component lemma. The coordinate t in [0,1] is continuous on K and alpha(B)/alpha(A)=exp(2 pi i t), including both diagonal sides. Thus F_A/F_B=exp(2 pi i t), where F_B=alpha(H)/alpha(B), so the two phases have the same absolute class, and BOTH are nonliftable on this same K. No independent-family selection is involved. No fixed-type refinement is needed for this assertion. Both leg phases are also relatively nonliftable, so each has the established interior incidence property. This argument concerns the ordered degree-derived family, not automatically an arbitrary minimum of relative essentiality in the physical triple space.

## 2. Exact polygon family invalidating automatic contact descent from local triple data

The following rational example was found by finite linear segment enumeration and then checked exactly. The positively oriented polygon has vertices
    P0=(2,4), P1=(5,7), P2=(2,5), P3=(0,4), P4=(-4,-4)
in that cyclic order. It is simple: for -4<x<5 the lower boundary is l(x)=4(x+1)/3 for x<=2 and l(x)=x+2 for x>=2; the upper boundary is u(x)=2x+4 for x<=0, u(x)=x/2+4 for 0<=x<=2, u(x)=(2x+11)/3 for 2<=x<=5. Each upper piece is strictly above the lower on the open horizontal span.

In the following table interpolate linearly between consecutive rows, with columns A,B,H:

    A                   B                   H
    (5,7)               (5,7)               (5,7)
    (3,5)               (2,4)               (2,5)
    (16/7,30/7)         (2/7,12/7)          (0,4)
    (2,4)               (2/13,20/13)        (-2/13,48/13)
    (-4,-4)             (-4,-4)             (-4,-4)

For each adjacent row pair, each of A,B,H runs along one actual polygon edge. The linear identity H=(A+B+i(A-B))/2 holds at all rows (identify points with complex numbers), hence along each segment. All triples other than the two extreme rows are noncollapsed: A_x>B_x for each intermediate row and thus throughout each open interpolated segment. The family is an embedded compact arc since A_x strictly decreases. The missing vertex Q=A+B-H runs piecewise linearly through
    (5,7), (3,4), (18/7,2), (30/13,24/13), (-4,-4).
Every Q except the two collapsed endpoints is strictly below l(x). For the first three segments x>=2 this follows from the strict linear inequality y<x+2 at each noncollapsed endpoint. For the last segment its slope is 38/41, smaller than both lower-boundary slopes, and it starts at (-4,-4) when read in the increasing-x direction. Thus Q is strictly exterior for every noncollapsed triple in the entire connected family. The cyclic type and the two integer winding vectors are fixed by local constancy on the connected noncollapsed arc.

The forward parameter angle from A to H approaches 0 at P1 and 1 at P4: near P1, A approaches P1 on the preceding edge and H on the following edge; near P4, H approaches on the preceding edge and A on the following edge. On the open arc the forward angle is continuous and in (0,1). A real lift differs from it by a constant integer, and hence cannot vanish at both collapsed endpoints. Attach the entire collapsed diagonal (or just its connected t=1 copy in the ordered compactification). This gives absolute nonliftability because any lift is integer-valued and therefore constant on that connected collapsed set. The ordered coordinate t extends continuously, with t=1 at both ends since A follows B locally; in the interior the two endpoints remain distinct. Both leg phases are then absolutely nonliftable by section 1.

At the third row the shorter square completions are exactly
    O=(A+B)/2=(9/7,3),
    T_A=A+H-O=(1,37/7),
    T_B=B+H-O=(-1,19/7).
All three are strictly exterior: O is below l(9/7)=64/21, T_A is above u(1)=9/2, and T_B is above u(-1)=2. In particular even the union E of the two shorter-leg contact loci (including collapse) misses this interior point of the configuration arc. E has a relative lift of F_A: on the part of the arc before the third row take the canonical forward angle, on the part after it take that angle minus 1, and on the collapsed diagonal set the lift to zero. The missing third row separates the two closed portions of E along the arc, and the lifts match zero at the respective collapsed ends. Therefore E cannot carry the essential relative phase. The same holds for F_B, using the continuous real difference t-1, which vanishes on the attached diagonal. This counterexample uses an entire essential connected family and constant winding labels, not merely one isolated triple with missing contacts.

The polygon itself is NOT square-free. For an explicit square (in fact on a shorter leg of the same family, as section 4 explains) take opposite vertices A=(32/85,356/85), B=(56/85,188/85) with other vertices H=(-8/17,52/17), Q=(128/85,284/85). The four coordinates are distinct, lie on the displayed lower/upper boundary functions and satisfy the square completion formula. Hence this example does not refute any inference using the full global square-free hypothesis (including the global completion-phase lift). It rules out deriving essential shorter contact merely from the existence of an absolute essential connected triple family with constant winding labels and no fourth contact anywhere on THAT family. In particular, repeating the local contact-extraction argument without using the global constraint cannot close C4.

## 3. Keep the priority fixed

We must exploit the global square-free hypothesis on the entire ordered chord cylinder, in particular the global antisymmetric completion-phase lift, in the attempted transfer from the two essential legs to the shorter exact triple contact locus. The rational countermodel shows why excluding the fourth contact only in the original family is insufficient. There is no new conjectural corridor/geometry premise. No proof of the missing global transfer or closure of C4/ROOT is asserted.


## 4. Shared-center audit: exact graph countermodel with both shorter candidates square-free along the family

First clarify section 2: the explicit polygon square listed there is not merely elsewhere on the polygon. It is the smaller square with diagonal AH at interpolation parameter 7/85 on the final row segment. On that entire segment O lies on the lower straight edge; while T_A has positive x its vertical difference from the upper graph is (7-85t)/13, and it crosses at t=7/85. Thus that polygon cannot refute an inference using absence of squares on BOTH smaller leg families.

Here is a stronger exact example, preserving absence of squares on all three candidate families. Set e=1/10, b(x)=e*x*(x-1) for x in [0,1], d=s(1-s)/2 for 0<=s<=1, A=(s+d,b(s+d)), B=(s-d,b(s-d)). Put w=b'(s)d=e(2s-1)d. The perpendicular completions and shared midpoint are
    H=(s-w,b(s)+e*d^2+d),
    Q=(s+w,b(s)+e*d^2-d),
    O=(s,b(s)+e*d^2).
Use b as the lower graph and the H trajectory as the upper graph U. Both s+-d and s+-w are strictly increasing from 0 to 1: |d'|<=1/2, d<=1/8, |w'|<=e(2d+|d'|)<=3/40. Hence all indicated abscissae remain in [0,1]. The exact quadratic identity gives
    H_y-b(H_x)=d+e*d^2+b'(s)w-e*w^2 >= d > 0,
    Q_y-b(Q_x)=-d+e*d^2-b'(s)w-e*w^2 < 0
for 0<s<1, since |w|<=e*d, b'(s)w>=0 and e*d<1. Thus the two graphs form a Jordan curve, H is genuine and Q is strictly exterior. O is strictly above b(s). For v such that H_x(v)=s, |s-v|<=e*d(v), so d(s)<=(1+e/2)d(v). The upper gap U(s)-b(s)>=d(v), while e*d(s)^2<d(v) by d(s)<=1/8. Hence O is strictly below U(s). In particular O is strictly interior at every noncollapsed triple. Both shorter diagonal residual pairs share this strictly positive signed distance (as one coordinate, with the ordering chosen appropriately); neither pair vanishes.

The triple arc has essential relative phase alpha(H)/alpha(A): lower boundary is traversed from 0 to 1, upper from 1 to 0, and the noncollapsed forward offset approaches 1 at s=0 and 0 at s=1. The canonical forward offset is continuous on the open arc, and no integer shift vanishes at both ends. Attaching the collapsed diagonal yields an absolute obstruction. Both shorter legs have absolute obstruction by the same continuous ordered t relation (the original diagonal A,B follows the reverse local order on the lower graph). The noncollapsed three candidate diagonal arcs (AB, AH, HB) and their swaps are pairwise disjoint in the ordered chord cylinder: A,B are on the lower open graph with A_x>B_x; H is on the upper open graph with strictly increasing abscissa; equality between AH and BH (or their swaps) would require the same s and A=B. Each arc is relatively closed, since its only possible omitted limits are on the diagonal. The actual normalized signed residual on each arc has a continuous real lift because it is parametrized by an open interval and never vanishes. Choose the normalized h lift on three representative arcs and assign the negative lift on their swaps. This gives a continuous antisymmetric h on the union. Tietze extension on the open ordered cylinder followed by antisymmetrization extends it as a continuous real antisymmetric function, but this extension is NOT required to exponentiate to the actual normalized completion residual away from these arcs. That missing global identity is indispensable.

The example is not square-free. Both graphs are symmetric about x=1/2, because d(1-s)=d(s) and w(1-s)=-w(s), and b is symmetric. The continuous gap G(u)=U(1/2+u)-b(1/2+u) for 0<=u<=1/2 has G(0)>0 and G(1/2)=0. IVT gives 0<u<1/2 with G(u)=2u, so the four graph points at x=1/2+-u form an exact axis-aligned square. Thus no contradiction to the conjecture. This refutes the shortcut based solely on essential triple incidence, actual shared-center residuals on the three candidate families, and an antisymmetric extension of their phase, even though the original local example had a shorter square. It does not refute an inference using the identity of the global phase with the actual nonzero residuals everywhere on the chord cylinder. C4 remains open; no Lean verification.
