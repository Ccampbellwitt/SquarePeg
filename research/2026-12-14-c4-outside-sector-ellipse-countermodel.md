# C4-G: Explicit square-free excursion with all three additional returns

2026-12-14. LOCAL COUNTERMODEL, not a counterexample to the square peg conjecture. Continues two-cut-collapse-excursion.md and middle-sector-forced-genuine-winding.md. This rules out a tempting local closure of the outside-sector branch even after imposing the original zero winding indices and actual contacts on BOTH missing edges and the missing diagonal. The global essential phase premise and a globally square-free Jordan curve are not realized by this example.

## 1. Exact geometric model

Let the full ellipse be
    E: x² - xy/2 + y² - x - y/2 = 0.
The quadratic part is positive definite (matrix [[1,-1/4],[-1/4,1]]). Completing the square gives
    (x-3/5)² -(x-3/5)(y-2/5)/2 +(y-2/5)² = 2/5.
Retain only the compact arc J=E intersect {x>=0}. The omitted open ellipse arc lies in x<0, with endpoints V=(0,0) and X=(0,1/2). The retained arc is a single embedded compact arc, oriented positively from V to X through the following points, all exactly on E:
    V=(0,0), H=(1,0), B=(1,1), Z=(1/2,1), Y=(1/5,4/5), X=(0,1/2).
The cyclic order follows directly from their polar angles about the ellipse center (3/5,2/5), or strict convexity. The missing fourth square vertex is Q=(0,1), strictly exterior to the full ellipse since the defining polynomial has value 1/2 at Q and is negative at the center.

The three original genuine vertices V,H,B form an exact unit square triple. There is an actual strict contact X on VQ, Z on BQ, and Y on the perpendicular square diagonal HQ. All are on the retained excursion. These satisfy the local zero-winding crossing requirements, not merely the existence of a fourth point with unspecified boundary order. The arc V->X contains BOTH H and B and has diameter at least sqrt(2), while |VX|=1/2. In particular its diameter/chord ratio is at least 2sqrt(2).

Use the full positively oriented ellipse to define the actual original three anchor winding indices and the three missing-vertex winding indices. Every opposite arc closed by its reverse chord bounds the convex cap excluding the opposite anchor, and Q is exterior to the entire convex ellipse. Therefore all six indices are zero. The additional points have geometric convex boundary order; this is the outside-sector pure excursion, not the middle-sector reversed-triangle branch.

## 2. The retained arc is square-free

Every nondegenerate square on the full ellipse can be written relative to the ellipse center as m+u,m-u,m+Ju,m-Ju, where J is a quarter-turn and u is nonzero. Let A be the positive definite quadratic matrix above. Subtracting the opposite-vertex equations yields
    m^T A u = m^T A Ju = 0.
Since u,Ju span the plane, A m=0 and m=0. Thus every inscribed square is centered at the ellipse center.

Write u=(a,b). Comparing u^T A u with (Ju)^T A(Ju) gives ab=0. The common level equation then gives a²+b²=2/5. Consequently the full ellipse has exactly one inscribed square as a set, whose four vertices are
    (3/5 ± sqrt(2/5), 2/5),
    (3/5, 2/5 ± sqrt(2/5)).
Its left vertex has strictly negative x, because 9/25<2/5. That vertex is outside J. Hence J contains no nondegenerate square anywhere, even one that does not use any of the six named points. This is a proof of square-freeness of the retained ARC, not just a finite point test. The algebraic exclusion is also submitted to Lean in ConstraintSpace.lean.

## 3. Consequences for the research route

The implication
    outside-sector order + finite overshoot + all-zero original/missing winding
    + genuine return on each missing edge and missing diagonal
    => square on that excursion
is FALSE. Scaling the same arc gives examples at arbitrarily small scales with the same normalized geometry and winding data in their respective full ellipses. That does not give an essential family on one fixed hypothetical square-free Jordan curve: the omitted arc contains the unique square vertex, and the full ellipse is not square-free.

This makes the precise missing global condition unavoidable. A proof must use the actual global essential phase on the contact relation (including its two incompatible collapse approaches, or its compact continuation across distinct arcs of the SAME curve), or demonstrate a contradiction to square-freeness that involves the omitted/complementary portion of the original boundary. No local theorem based only on these finite contact and winding constraints can suffice. In particular, do not apply a paired-cap matching lemma to the outside sector unless its stronger hypotheses have actually been established. The previous middle-sector forced genuine winding remains valid; this example does not have that reversed cyclic order.

No C4 closure, no exact smaller essential triple, and no new auxiliary extremal scale. The algebraic countermodel is exact; the global missing implication remains open.
