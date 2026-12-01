# Moving-square signed area and localized winding budget

Status: exact finite identities plus conditional analytic reductions. The general square peg conjecture is open. See Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths*, arXiv:2301.01340v1, Definition 1, Theorem 1 and Lemma 1 (https://arxiv.org/html/2301.01340v1).

## 1. Correct scope of the square-envelope theorem

For a hypothetical square-free Jordan curve, Hugelmeyer's theorem gives continuous paths a,b on the real line in the open exterior, with c=a+J(b-a), d=b+J(b-a) in the open interior, where J is the counterclockwise quarter-turn. The side lengths tend to zero at both ends. For each fixed interior point the closed truncated exterior path (a forward, straight connector, b backward, straight connector) eventually has index one. This is pointwise eventual winding, not a uniform bound on winding multiplicity or an area-convergence statement. In particular a,b are NOT asserted to lie on the original curve or conformal approximations; the previously discussed replacement by boundary paths and exact equality with conformal-domain area is not justified by this theorem.

## 2. Finite moving-square area theorem

For points a0,a1 and side vectors w0,w1 put b_i=a_i+w_i, c_i=a_i+Jw_i, d_i=b_i+Jw_i. Let S(a0,a1,b0,b1) denote half the sum of determinants of consecutive vertices of the polygon a0,a1,b1,b0 (and closing edge). This is algebraic signed area, not unsigned union area.

Expansion gives
    S(c0,c1,d0,d1)-S(a0,a1,b0,b1)
      = (|w0|²-|w1|²)/2.
Summing over finitely many successive samples cancels the intermediate connectors and telescopes the right-hand side. Thus two truncated, polygonal outer and inner loops have signed areas differing by exactly half the difference of squared endpoint lengths. This holds regardless of self-intersection, translation or rotation. For piecewise C¹ motion the corresponding continuous formula follows from det(J w',w)=-w' dot w. For arbitrary continuous paths no convergence of polygonal areas is assumed.

For every truncation the continuous vertex paths are compact subsets of their respective open regions, so sufficiently fine polygonal approximations remain in those regions. The two connecting segments may leave those regions. For a fixed point off the traces and connectors, sufficiently fine polygonal approximations preserve its winding. Control of the integrals over the plane, uniformly as truncation grows, is a separate requirement.

## 3. Conditional area-mass obstruction

Let A be the area of the bounded interior Omega. Suppose polygonal outer and inner loops have areas A_out and A_in, with the finite endpoint error as above, and assume A_out tends to A. For the inner loop winding N, suppose a fixed measurable D subset Omega has N<=0 almost everywhere. Define M=integral_Omega (N-1)_+ and L=integral_(plane outside Omega) N_+, including the boundary. Green's theorem for polygonal loops with multiplicities gives A_in=integral N and
    A_in <= A-area(D)+M+L.
Consequently M+L >= area(D)-(A-A_in). If A_in tends to A, the liminf of M+L is at least area(D). More generally liminf A_out>=A suffices for the lower bound, since the endpoint error tends to zero.

None of the following is proved for a general square envelope: convergence or lower bound on signed exterior area, existence of a fixed omitted positive-area region, vanishing excess winding and leakage. Pointwise eventual exterior winding one on Omega does not imply integral convergence, even with bounded support, without control of negative and excess mass. Jordan boundaries can have positive planar measure, which is another reason not to discard the boundary contribution. A missed disk is an additional hypothesis, not a consequence of separation of vertex traces alone.

## 4. Localized winding on conformal approximations

Let gamma_r(t)=phi(r exp(it)), with phi a conformal map extending continuously to the closed disk, omega its modulus of continuity, d=1-r and E(s)=integral_{s<|z|<1}|phi'|². Let f be signed distance to the original Jordan curve, and G_{r,delta}(t) the pair of signed distances of square completions of gamma_r(t), gamma_r(t+delta). Signed distance is 1-Lipschitz (for points on opposite sides the connecting segment meets the boundary), and completion is linear. G_{r,delta} is absolutely continuous. The submean inequality in radius comparable to d, integrated in t with bounded overlap in angular measure O(d), gives
    integral |G'|² <= C E(1-2d)/d
for small d, with C independent of delta.

Use the radial action exceptional set B_d(c) from the preceding conformal-energy manuscript. Let F=B_d(c) union (B_d(c)-delta). Its angular measure is at most C omega(d)² d E(1-d)/c². Cauchy-Schwarz yields
    integral_F |G'| <= C omega(d) E(1-2d)/c.
Here constants may differ, and E(1-d)<=E(1-2d). If G is nonvanishing, its continuous argument lift on [0,2pi] is absolutely continuous, with |arg'|<=|G'|/|G| almost everywhere. With m=min|G|>0 the exceptional angular variation is bounded by C omega(d) E(1-2d)/(c m).

Under the square-free hypothesis and for each fixed delta_0>0 less than pi, compactness gives positive M=min|G_{1,delta}| over all t and delta in [delta_0,2pi-delta_0]. Uniform approximation preserves separation by M/2 and winding parity throughout that interval. Choose delta_k tending to zero, positive thresholds c_k (possibly tending to zero), then choose d_k sufficiently small for the bound to be <1/k uniformly on that interval. By Hugelmeyer's Lemma 1, total signed angle change is an odd multiple of 2pi, so the absolute signed angle change on the complement of F is >=2pi-1/k. This does not assert that the chosen scales are those of spectral squares, nor that the complement has zero winding. Cancellation there remains open.

## 5. Formalization scope and next target

Lean formalizes the shoelace identity, telescoping finite conservation, endpoint budget, missing-area scalar budget, exceptional squared-variation budget, division by nonzero separation and complementary charge bound. It imports the previous conformal energy module and reuses the existing quarter-turn. No measure theory, winding integrals, square-envelope existence, or infinite-limit passage is formalized by these lemmas.

The main open task is to prove a geometric bound on winding multiplicity (including signed outer-loop area) for the actual relation-avoiding envelope of Hugelmeyer, or find a different mechanism giving a contradiction. The finite identity alone supplies neither area convergence nor such a bound. No novelty or proof of Toeplitz's conjecture is claimed.
