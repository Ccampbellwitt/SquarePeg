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

The polygon itself is NOT square-free. For an explicit square elsewhere take opposite vertices A=(32/85,356/85), B=(56/85,188/85) with other vertices H=(-8/17,52/17), Q=(128/85,284/85). The four coordinates are distinct, lie on the displayed lower/upper boundary functions and satisfy the square completion formula. Hence this example does not refute any inference using the full global square-free hypothesis (including the global completion-phase lift). It rules out deriving essential shorter contact merely from the existence of an absolute essential connected triple family with constant winding labels and no fourth contact anywhere on THAT family. In particular, repeating the local contact-extraction argument without using the global constraint cannot close C4.

## 3. Keep the priority fixed

We must exploit the global square-free hypothesis on the entire ordered chord cylinder, in particular the global antisymmetric completion-phase lift, in the attempted transfer from the two essential legs to the shorter exact triple contact locus. The rational countermodel shows why excluding the fourth contact only in the original family is insufficient. There is no new conjectural corridor/geometry premise. No proof of the missing global transfer or closure of C4/ROOT is asserted.
