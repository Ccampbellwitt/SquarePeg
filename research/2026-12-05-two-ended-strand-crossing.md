# Anchored square contacts and a two-ended strand criterion

Status: conditional paper-level geometric theorems, with supporting exact scalar Lean declarations. This work is independent of the pending PR 161 implementation. The extraction of the required graphs and connectors from an arbitrary angular excursion is NOT proved. No general Jordan-curve square theorem or novelty claim is made.

## 1. Continuous contact box

Let f and g be continuous graph functions. Let C(t)=(X(t),Y(t)) be any continuous connector, 0<=t<=1. For h>0 and real d put

 A=(X-d,Y+h), B=(X-d-h,Y+h-d), D=(X-h,Y-d).

In cyclic order C,A,B,D these are a square: the first side vector is (-d,h) and the next is (-h,-d), which are perpendicular and have equal squared norm h²+d². Define residuals

 EA=Y+h-f(X-d),
 EB=Y+h-d-f(X-d-h),
 ED=Y-d-g(X-h).

The transformed contact map H=(EA, EA-EB, ED+EA-EB) has the same zero set as the residuals. Its last two components are

 H2=d-f(X-d)+f(X-d-h),
 H3=Y-g(X-h)-f(X-d)+f(X-d-h).

On a compact product [h-,h+] x [-d0,d0] x [0,1], h->0, suppose all graph evaluations are in their domains and:

* EA is strictly negative on h=h- and strictly positive on h=h+;
* |f(X-d)-f(X-d-h)|<d0 on the d faces;
* H3 is strictly positive at t=0 and strictly negative at t=1.

Poincare–Miranda (negate the last component) gives a simultaneous zero. This is an exact nondegenerate square on the three prescribed arcs. No straight connector or differentiability is needed. All signs are strict and persist under sufficiently small uniform perturbations on a common domain.

If C(0)=(0,g(0)), the last-face inequality there follows from

 g(0)-g(-h)> f(-d)-f(-d-h).

Writing W=f-g, it is sufficient that W(-h)-W(0)>2 omega_f(d0), with omega_f the modulus of continuity on the relevant compact domain. This follows by adding and subtracting f(0), f(-h). The two finite-difference conditions are sufficient, not automatic for an arbitrary narrowing pair.

## 2. Eliminate two contact equations by contraction

Suppose f is L-Lipschitz, 0<=L<1/3, and extend it to the real line with the same Lipschitz constant (e.g. by clamping to a closed interval). For any fixed anchor (X,Y), solve

 h=f(X-d)-Y,
 d=f(X-d)-f(X-d-h).

The right-hand mapping on R² is a contraction in the maximum norm with constant 3L: its first component has difference <=L|Delta d|, the second <=2L|Delta d|+L|Delta h|. Banach gives a unique fixed point, continuous in X,Y (by subtracting the two fixed-point equations and absorbing the contraction factor). If G=f(X)-Y>0, then |d|<=L|h| and |h-G|<=L²|h|. The latter implies h>0 since L²<1, and

 G/(1+L²)<=h<=G/(1-L²).

Thus a fixed positive anchor gap prevents collapse. The remaining contact is R_left=Y-d-g(X-h). With W=f-g, exact subtraction gives

 R_left=W(X-h)-G+E,
 E=f(X)-f(X-d)+f(X-d-h)-f(X-h),
 |E|<=2L|d|<=2L²h.

At an anchor (0,g(0)), a sufficient positive residual condition is W(-h)-W(0)>2L²h. At an anchor (X,g(X)-Delta), Delta>0, if g is M-Lipschitz then

 R_left<=-Delta+(L+M)h<=-Delta+(L+M)(W(X)+Delta)/(1-L²).

So a sufficient negative sign is Delta>(L+M)(W(X)+Delta)/(1-L²). Equivalently, when L+M<1-L², Delta>(L+M)W(X)/(1-L²-L-M). A connector along which G>0, the graph coordinates remain valid, and these opposite endpoint signs hold yields a square by the ordinary intermediate value theorem. The rightward construction is obtained by reflecting the x coordinate; all bounds hold unchanged.

## 3. Exact reversibility and vertical stability

The rightward square anchored at (X,Y) has vertices

 A_r=(X+d,Y+h), B_r=(X+d+h,Y+h-d), D_r=(X+h,Y-d),

with fixed-point equations h=f(X+d)-Y and d=f(X+d)-f(X+d+h). If the leftward square anchored at C has bottom partner D=(X-h,Y-d), reverse from D using h'=h, d'=-d. Then A_r=B, B_r=A, D_r=C. By fixed-point uniqueness this is the actual rightward solution. Reversibility holds without a smooth graph.

For a fixed horizontal anchor coordinate, raise its height by eta>0. Set u=|h_new-h_old|, v=|d_new-d_old|. The equations give

 u<=eta+L v, v<=2L v+L u.

Hence v<=L eta/(1-2L-L²), u<=(1-2L) eta/(1-2L-L²). For L<=1/10 use the uniform bounds v<=10 eta/79 and u<=80 eta/79. In addition, the SIGNED height change satisfies

 h_new-h_old <= -eta+L v <= -(78/79)eta<0.

This last estimate is important: the raised anchor has strictly smaller square height. The remaining contact (either orientation), evaluated against an M-Lipschitz inner graph, increases by at least eta-v-M u >= (61/79) eta if L,M<=1/10. The comparison applies also to anchors not on g. In this argument one may temporarily use Lipschitz extensions to define contacts, but a final zero must be in the actual graph domains.

For rightward anchors (x,g(x)) and (y,g(y)), the two fixed-point maps differ by at most (1/5)|x-y| at a common parameter when L,M<=1/10: the first difference is bounded by (L+M)|x-y|, the second by 2L|x-y|. Contraction factor at most 3/10 gives |h(x)-h(y)|<= (2/7)|x-y| (and the same bound for |d(x)-d(y)|). Consequently the rightward partner abscissa x+h(x) is strictly increasing.

## 4. Two-ended theorem with explicit domains

Let H>0, b>2H. Let f be 1/10-Lipschitz on [-2H,b+2H] and g be 1/10-Lipschitz on [0,b], with W=f-g>0 there. Suppose the curve contains both graphs and continuous connectors C_L, C_R beginning at (0,g(0)), (b,g(b)), respectively. The left connector has 0<=X<=H and the right connector has b-H<=X<=b. Along the connectors and the inner graph require

 0<f(X)-Y<=(99/100)H.

At each connector's final point require Delta=g(X)-Y>=W(X)>0. These assumptions mean the connectors extend downward sufficiently while remaining in a controlled neighborhood; neither connector need be straight or monotone. These are explicit sufficient hypotheses; they are stronger than just having a narrowing pair.

Claim: their union contains a nondegenerate square.

Proof. Extend f and g by clamping to their domains if necessary. Every permitted anchor has 0<h<=H and |d|<=h/10. Both outer vertices have abscissae in [-2H,b+2H]. On the left connector the rightward partner has abscissa X+h in (0,2H] subset (0,b), and on the right connector the leftward partner X-h is in [b-2H,b) subset (0,b). Thus contact zeros on these paths are actual graph contacts. At the final point of each connector the corresponding residual is strictly negative: indeed it is <=-Delta+h/5 <= -Delta+ (2Delta)/(5*(99/100))<0, by the depth hypothesis and height estimate.

Assume there is no square. The residual on each connector cannot vanish, so it is negative throughout. At the right endpoint C=(b,g(b)), the leftward partner D=(x,g(x)-eta) is therefore strictly below g, with x=b-h in (0,b), eta>0. Exact reversal at D gives a rightward partner precisely C, so the rightward contact there is zero (D need not be on the curve). Raise D vertically to D'=(x,g(x)). The new rightward residual is >=61 eta/79>0, by vertical stability. Crucially the new height h' is strictly smaller than the old h, by the signed height estimate in Section 3. Also h'>0 since the new anchor gap W(x)>0. Hence x+h' is strictly between 0 and b: the positive contact is on the actual g domain, not just its extension.

The rightward residual along (s,g(s)), 0<=s<=x, is continuous. The partner abscissa s+h(s) is strictly increasing, so it remains in (0,b) on this entire path. Its initial residual at s=0 is negative by the left connector. Its final residual at s=x is positive by the reversed construction. The intermediate value theorem now gives an exact zero on the actual graph; h>0 guarantees distinct square vertices. Contradiction. This proves the claim.

The strict decrease of height when raising the anchor supplies a necessary domain check that was not explicitly justified in the preceding discussion. Narrowing alone does not imply this theorem: e.g. two nonparallel, nonperpendicular straight lines cannot contain a square (at most two vertices on each; any pair of disjoint square edges or diagonals lies on parallel or perpendicular lines). The two-ended connectors are essential hypotheses of the criterion as stated.

## 5. Remaining gap and verification scope

The general isolated angular concentration need not have Lipschitz graph strands in Cartesian coordinates, and it is not known that it supplies two connectors on the inward side of one strand with the required depth and horizontal domain bounds. A radial graph with continuous angular coordinate need not be a graph over the local tangential coordinate. Repeated angular reversal alone does not justify these hypotheses. Future work should seek a robust crosscut/contact-degree analogue, or signed-area cancellation under failure of the extraction. No assertion that the arbitrary radial singularity or the general Square Peg conjecture is solved.

Lean module TwoEndedStrand.lean checks the elementary square identities, contact transform and reversal, gap error algebra, rational height and stability bounds (including the signed height decrease), connector sign and domain estimates. The graph fixed-point existence, continuity, Miranda/IVT and full geometric theorem are paper-level, not formally verified by these scalar lemmas.
