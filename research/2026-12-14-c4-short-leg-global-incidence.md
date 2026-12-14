# C4-G: Essential short-leg incidence and quantitative exclusion of round-domain profiles

2026-12-14. PAPER LEVEL conditional on the inherited essential fixed-type boundary-phase continuum; the circle-map transfer and metric inequalities are elementary. C4/ROOT OPEN. This targets the descent obligation without asserting that shorter chords inherit triple contacts. All earlier routes preserved.

## 1. An essential relative phase is independent of the degree-one boundary coordinate

Let C be a compact connected configuration continuum, with continuous genuine endpoint maps P,R:C→Γ, coinciding exactly on its collapse subset Z. Suppose F=α(R)/α(P), for the original positive boundary circle parameter α, has no continuous real lift vanishing on Z (using exp(i·) for lifts). If β:Γ→S¹ is any continuous degree-one circle map, β/α has degree zero, so has a continuous real argument l on Γ. Then
    β(R)/β(P) = F exp(i(l(R)−l(P))).
The additional argument vanishes on Z. A relative lift for either phase exists iff one exists for the other. In particular β(R)/β(P) is onto S¹: it equals 1 on the nonempty Z, and if it missed a circle point its argument on the complementary arc could be normalized to zero at 1, giving a forbidden relative lift. No path or continuous selection from C is required.

For every p∈Ω, β_p(Y)=(Y−p)/|Y−p| is a continuous degree-one boundary circle map, since Γ is positive. Thus for each interior p there is a configuration x∈C with β_p(R(x))/β_p(P(x))=−1. The endpoints are distinct and lie on opposite rays about p, so p belongs to the open straight segment (P(x),R(x)). The witnesses for different p need not vary continuously, and different phase factors need not realize their antipodal values at the same configuration.

## 2. Apply to ALL essential fixed-type triple branches

The previously obtained essential fixed-type triple continuum K has relative phase α(H)/α(A), where AH is a genuine LEG of the right-isosceles triangle A,B,H, AB its genuine hypotenuse, Q=A+B−H its missing completion. The preceding transfer gives
    Ω ⊂ ⋃_{x∈K noncollapsed} (A(x),H(x)).
Thus the very SAME fixed-type, fixed-real-phase, fixed-integer-label continuum has exact triple legs covering the entire bounded Jordan interior. In particular all coverage chords have length L(x)/sqrt(2), where L=|A−B|. This does not depend on which of the n,w winding branches occurs. One may use the K extracted with the six-integer label, so the incidence witnesses have those same labels and the same missing-vertex sign.

For a fixed interior p, r_p=dist(p,Γ)>0. Every covering leg has |A−H|≥2r_p, so L≥2sqrt(2)r_p. Thus the coverage over any compact subset of Ω is protected from collapse; it is stronger than a parameter-only ladder. The square clearance at scale 2r_p protects the missing vertex for each such triple. No uniform rate near Γ is implied.

## 3. Quantitative obstruction involving the inradius and eccentricity

Let R_p=max_{Y∈Γ}|Y−p|, and D=diam Γ. At a covering leg, write x=|A−p|≥r_p and y=|H−p|≥r_p; then |A−H|=x+y. The other genuine leg HB is perpendicular to AH and has length x+y. Since H−p is parallel to AH, Pythagoras gives
    |B−p|²=y²+(x+y)²≥5r_p².
Consequently
    R_p≥sqrt(5)r_p
for EVERY interior p, under the hypothetical square-free curve and inherited degree construction. Also the closed disk of radius r_p about p lies in cl Ω, and diam cl Ω=D (cl Ω⊂conv Γ; the convex hull has the same diameter). The point of that disk opposite B along the B−p ray is at distance |B−p|+r_p from B. Hence
    D ≥ R_p+r_p ≥ (1+sqrt(5)) r_p.
In the first inequality one can take a farthest Y in Γ instead of B. In particular with r_* = max_{p∈cl Ω} dist(p,Γ), the inradius of Ω,
    r_* ≤ D/(1+sqrt(5)).
The weaker bound D≥2sqrt(2)r_* follows directly from the genuine hypotenuse. The eccentricity and inradius tests are sufficient contradictions for a hypothetical square-free curve satisfying all inherited paper-level premises if violated, not unconditional new priority claims or a full proof. They exclude round enough domain profiles on this route, including all of the winding-vector alternatives. An elongated rectangle has arbitrarily small r_*/D, so this bound alone does not settle general Jordan curves. No universality of the roundness premise asserted.

A more precise fixed-continuum test is max_K L ≥ 2sqrt(2)r_* and, for each p, an actual right-isosceles triangle with the chosen fixed signs and winding labels must have the interior point on its specified leg. To prove the full conjecture via this criterion it would suffice to show that at least one p cannot be covered by that single fixed-type family (or to derive an incompatible geometry from its incidence). Neither is established for arbitrary Γ.

## 4. Uniform descent for TWO cyclic edges of the four-contact family in the all-zero branch

Retain the connected four-contact continuum from odd-crossing-nested-square-transport.md, with cyclic order A,X,B,H or its reverse (the original triple type fixes the order). The four cyclic relative phases in one consistent cyclic labeling are
    f1=α(X)/α(A), f2=α(B)/α(X),
    f3=α(H)/α(B), f4=α(A)/α(H).
Their product is 1 (the algebra also holds for the reverse cyclic orientation). The last phase is the inverse of the inherited essential α(H)/α(A), and hence has no lift vanishing at collapse. If the other three all had such lifts, their negative sum would lift f4. Therefore at least one of f1,f2,f3 is essential as well. There are at least TWO distinct side-chord families carrying the relative obstruction, one is HA and another is one of AX,XB,BH. By section 1 EACH essential side-chord family covers the entire Ω by its open straight segments.

At every noncollapsed configuration, in coordinates H=(0,a), Q=(0,−a), A=(−a,0), B=(a,0), X=(0,y) with |y|<a, the original diagonal L=2a. AH and BH have length L/sqrt(2), while AX and XB have squared lengths a²+y²<2a². Thus all four side chords contract length by the UNIFORM factor 1/sqrt(2), not merely a protected r<1. This improves the earlier factorization through XH, whose r could approach one at small scales. It still does not allow iterating: AH already is a genuine leg, but the smaller square having AH as a diagonal need not have a third contact, and AX or XB need not inherit the right-isosceles triple type.

If AX is an essential edge (or XB, symmetrically), an additional strict metric constraint follows for each p: use its AX witness, normalize a=1, put z=y/a∈(−1,1) and p=A+q(X−A), 0<q<1. Then r_p/a ≤ sqrt(1+z²) min(q,1−q). Also |B−p|²/a²=(2−q)²+q² z². For q≤1/2 the ratio |B−p|²/r_p² is at least (9+z²)/(1+z²) (use 2/q−1≥3). For q≥1/2 put k=1/(1−q)≥2; the ratio is at least [(k+1)²+(k−1)² z²]/(1+z²), also at least (9+z²)/(1+z²). Since |z|<1, the last expression exceeds 5. Thus R_p>sqrt(5)r_p and D>(1+sqrt(5))r_* if an AX or XB phase is essential (evaluate at an incenter). The strict inequality is pointwise, no universal improvement factor claimed. The other possibility, that BH rather than a crossing edge bears the second phase, remains.

## 5. Exact center-contact test for descent, and limits

If X equals the original center O (r=1/2 in X=H+r(Q−H)), then both shorter diagonal chords AH and BH really DO have a genuine third completion: O. For AH the remaining completion is A+H−O, and for BH it is B+H−O. Both have diagonal L/sqrt(2). Under square-freeness their respective fourth points are off Γ. This is a valid one-step exact triple descent at center contacts; the new signs and winding indices must be recomputed, and a relative essential phase on the center-contact subrelation has not been established. If X lies strictly between H and O then the cyclic subtriangle A,X,B is geometrically reversed, and the earlier three-arc identity applies to it, yielding total genuine-anchor winding one. However this subtriangle is not right-isosceles (except for the degenerate center case which is collinear, not a triangle). If X lies beyond O it is positively oriented, and no such nonzero sum follows. These tests use cyclic orientation normalized A,X,B,H positive; if actual labeling is reversed, exchange A,B to apply the statement. No automatic center contact: the previous convex hexagon is an explicit local model with X beyond O, n=w=0, and absent nested-square leg contacts. No guarantee that a genuine family inherits any of these additional premises.

## 6. Remaining target

Use the two globally covering short-edge families and their fixed cyclic order to force a center-contact subfamily that retains relative essentiality (allowing genuine triple descent), or an incompatible signed/winding geometry. Across ALL earlier branches we now have an exact triple-leg family covering Ω and the roundness/eccentricity exclusion; for thin domains those constraints survive. The main global implication needed to force a square on an arbitrary Jordan curve remains unproved. No repeated descent, universal inradius premise, common witness configuration for two separate coverages, or comparable shrinking scales asserted. C4/ROOT OPEN.
