# Square Peg research — Rounds 313–316

## Claim scope
This work derives **sufficient geometric conditions** for an inscribed square from the existing odd-wrapping theorem in Cole Hugelmeyer's *Inscribed Squares and Relation Avoiding Paths* (2023, arXiv:2301.01340). It is **not** a proof of the unrestricted square peg conjecture, nor a claim of an original theorem in the published literature. The unconditional new work here is an exact algebraic example in which neither completed corner stays inside individually, yet their joint penetration is constrained; plus an explicit radial C^0-robustness bound.

## 1. Complementary-corner theorem
Let gamma:S^1->R^2 be a positively oriented Jordan parametrization bounding D. For a fixed delta in (0,1), set a(t)=gamma(t), b(t)=gamma(t+delta), c(t)=a(t)+J(b(t)-a(t)), d(t)=b(t)+J(b(t)-a(t)), with J rotation by +pi/2. If **for all t** at least one of c(t),d(t) belongs to closure D, then the curve inscribes a nondegenerate square.

Proof: assume square-free. Let f be a continuous negative-interior / zero-boundary / positive-exterior defining function. The closed loop G_delta(t)=(f(c(t)),f(d(t))) avoids the origin, else the chord completes an inscribed square. Under the geometric hypothesis it also avoids the open positive-positive quadrant. Such a loop has winding zero about the origin, contrary to Hugelmeyer's odd bad-wrapping theorem, which applies to every positive fixed separation delta for a square-free Jordan curve. QED.

**Balanced penetration criterion:** For any positive weights alpha,beta, the stronger test `alpha f(c(t))+beta f(d(t))<0` for all t implies the complementary-corner condition; thus it certifies an inscribed square. In particular alpha=beta=1 suffices.

## 2. Exact elongated-ellipse example
Take E=diag(7/2,1), gamma(t)=E (cos t,sin t), delta=atan2(8,15), cos delta=15/17 and sin delta=8/17. Let v=(cos t,sin t). For the quadratic defining function f_E(z)=||E^{-1}z||^2-1, the two completed corners obey E^{-1}c=T_c v and E^{-1}d=T_d v, with exact matrices

```
T_c = [[103/119,  4/119], [-7/17, -11/17]]
T_d = [[ 89/119,-52/119], [ 1/17, -13/17]]
```

The eigenvalues of `T_c^T T_c+T_d^T T_d` are exactly `20/17` and `1250/833`, so for every t:

`f_E(c(t))+f_E(d(t)) <= 1250/833-2 = -416/833 < 0.`

This is stronger than no simultaneous outside escape. Indeed neither corner individually stays inside: at v=(4/5,3/5), `f_E(c)=1616/70805>0`, while at v=(-3/5,4/5), `f_E(d)=793/14161>0`. At these same configurations the *other* completed corner is inside.

**General aspect-ratio calculation:** For E_x=diag(x,1) and this same fixed delta, the squared-norm sum matrix has eigenvalues

`lambda_1 = (8*x^2-32*x+34)/17`
`lambda_2 = (34*x^2-32*x+8)/(17*x^2)`.

Both are strictly below 2 for every `1/4<x<4`. Hence this fixed delta obeys the balanced penetration criterion on this whole one-parameter family of ellipses. This is not intended as a new existence theorem for ellipses, whose inscribed squares are already known.

## 3. Arbitrarily rough perturbations with an explicit 1% threshold
Let h:S^1->R be any continuous periodic function with |h(t)|<=1/100 and let
`gamma_h(t)=(1+h(t))*E*(cos t,sin t)`, E=diag(7/2,1). This parametrizes a Jordan curve, with radial defining function

`f_h(z) = ||E^-1 z||^2 / (1+h(arg(E^-1 z)))^2 - 1` for z!=0, and f_h(0)=-1.

Let eta=1/100. In normalized coordinates, the first two perturbed corners move by at most eta. Since `||E^-1 J E||=7/2`, the two square-completion corners move by at most `(1+2*(7/2))*eta = 8*eta = 0.08` from their baseline values. Each baseline normalized completion-corner norm is less than 21/20 (largest eigenvalue of its squared norm matrix is about 1.056). Hence

`||E^-1 c_h||^2+||E^-1 d_h||^2 <= 1250/833+2*(2*(21/20)*(2/25)+(2/25)^2) = 962844/520625`.

Dividing by the smallest possible squared radial scale `(99/100)^2` gives the exact upper bound

`f_h(c_h)+f_h(d_h) <= -307654/2721411 < -0.113`.

Thus every such rough curve satisfies the complementary-corner condition, and therefore has an inscribed square.

One can choose h to have infinite p-variation for *all* finite p >= 1: place disjoint triangular bumps on intervals `(2^{-(n+2)},2^{-(n+1)})`, n>=1, with heights `h_n=(1/200)/log(n+2)`. Then h is continuous and bounded by 1/100, but sum h_n^p diverges for every finite p; because its support intervals shrink exponentially, the same is true of the spatial Jordan parametrization.

## 4. A potentially universal geometric target (not proved)
If a square-free Jordan curve existed, Hugelmeyer's odd-wrapping result would force, at **every** positive separation delta, the loop `t -> (f(c_delta(t)),f(d_delta(t)))` to attain every target-plane direction. In particular, for every delta there must exist a chord whose *both* left-completion corners lie outside, and another chord whose *both* completion corners lie inside. To rule out a square-free Jordan curve by our complementary-corner theorem, it would suffice to establish **one** delta for which simultaneous exterior escape is impossible. This universal assertion has NOT been established; it could be stronger than the original conjecture.

Define E_gamma(delta)=max_t min{ f(c_delta(t)), f(d_delta(t)) }. A nonpositive value is a square certificate; a hypothetical square-free curve must have E_gamma(delta)>0 for every delta. Because each completed corner approaches gamma(t) uniformly as delta->0, E_gamma(delta)->0. Thus a hypothetical counterexample needs arbitrarily small but positive simultaneous escape at every separation scale. The unproved step is to turn this vanishing escape margin into a contradiction using planar Jordan geometry, not simply to observe that it tends to zero.

## Sources
- Cole Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths*, 2023: https://arxiv.org/html/2301.01340v1 ; Lemma 1 is the odd bad-wrapping number result.
- Xiangfei Li and Yichen Pan, *Rectangular Pegs on Jordan Curves of Finite p-Variation*, September 2026: https://arxiv.org/abs/2609.04918 ; unrestricted square-peg case remains open as of the cited preprint.
- Lorenzo Valerio, *A Proof of the Area Vanishing Square Peg Conjecture*, October 15, 2026: https://arxiv.org/html/2610.21076 ; resolves a related cylinder version, not the unrestricted Euclidean Jordan-curve conjecture.