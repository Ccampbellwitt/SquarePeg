# Conformal energy, chord-area errors and exceptional-set localization

Status: paper-level estimates and conditional reductions, with finite-scale Lean support. No general square-existence theorem is claimed. The existing ConformalSignedArea module already records the scalar Cauchy, collar and Markov factors; this round adds chord, finite-sum and endpoint localization lemmas.

## 1. Universal collar energy and radial action

Let phi be a Riemann map from the disk to the bounded interior Omega of a Jordan curve. By Caratheodory it extends continuously and injectively to the closed disk. Write omega for its uniform modulus of continuity and E(r) = integral over r < |z| < 1 of |phi'(z)|^2 dA. Change of variables gives E(0)=area(Omega)<infinity, and E(r) tends to zero.

For r>0, let L_r(t) = integral from r to 1 of |phi'(s exp(it))| ds, allowing infinity. Cauchy-Schwarz on truncated intervals followed by monotone convergence and Tonelli gives

    integral L_r(t)^2 dt <= (1-r) E(r)/r.

For p=phi(exp(it)), use alpha_p = det(z-p,dz)/2 and let B_r(t) be the supremum over r<s<1 of the absolute radial integral from r to s. The supremum can be taken over rational s, so it is measurable. Then B_r <= omega(1-r)L_r/2 and

    integral B_r^2 dt <= omega(1-r)^2 (1-r) E(r)/(4r).
    |{t : B_r(t)>=c}| <= omega(1-r)^2 (1-r) E(r)/(4r c^2), c>0.

In particular the angular measure is o(1-r) for fixed c. The estimate is about Lebesgue measure, not logarithmic capacity, and says nothing about a specific selected vertex. Almost every radial length is finite, but uniform finiteness is not proved.

## 2. Dyadic chord reduction

Set h_k=2^-k, I_k=[1-h_k,1-h_k/2], k>=1. Let A_k be the annulus of depths between h_k/4 and 2h_k (intersected with the disk), E_k its energy, and l_k(t) the image length of I_k. For points of I_k the disk of radius h_k/4 lies in A_k up to boundary. The submean inequality yields |phi'|^2 <= 16 E_k/(pi h_k^2), hence l_k^2 <= 4 E_k/pi. The annuli have uniformly bounded overlap, so the sum of E_k is finite and its tails tend to zero. All these bounds are uniform in t.

Write p_k=phi((1-h_k)exp(it)). Closing the image segment with the reverse straight chord yields a loop of length <=2l_k confined to the radius-l_k disk about p_k. Translation of the area form by p_k changes it by an exact differential, whose integral on the loop is zero. Thus the difference between segment action and chord action is bounded by l_k^2, irrespective of winding. Summing the local errors is therefore uniformly Cauchy. The remaining issue is uniform convergence of the polygonal action series

    (1/2) sum det(p_k-p,p_(k+1)-p).

The same estimates control a partial terminal interval by its l_k and omega(h_k), so dyadic convergence implies convergence at general radial endpoints.

## 3. Sufficient conditions, not universal conclusions

Directly, each centered radial segment action is at most omega(h_k) l_k/2. The square-summable modulus criterion sum omega(h_k)^2 < infinity implies uniform convergence by Cauchy-Schwarz and the summable energy bound. In particular omega(h_k)=O(k^-beta) with beta>1/2 suffices.

At beta=1/2, the stronger energy hypothesis sum E_k (log k)^(1+delta)<infinity (k>=2, delta>0) also suffices: apply Cauchy-Schwarz using sum 1/[k(log k)^(1+delta)]<infinity. This weighted condition is not a consequence of finite total energy alone.

Uniform centered radial-action Cauchy control implies the same for any fixed primitive (the difference is exact and endpoint displacement tends uniformly to zero). Green's theorem on annular sectors then gives uniform Cauchy control of the circle primitives normalized at a fixed angle, since collar area tends to zero. The application to rectangular peg existence uses the separate Liouville-regularity theorem and requires matching its precise approximation hypotheses. It is not a Lean conclusion here. Reference: Asano–Ike, Liouville regular Jordan curves, arXiv:2609.11598 (https://arxiv.org/abs/2609.11598); compare the radial-integral criterion there. No novelty claim is made.

## 4. Why squared increments alone fail

For k>=2 take p_k=k^-1/2 exp(i theta_k), theta_(k+1)-theta_k=1/log(k+1). Then p_k tends to zero. Squared increments are bounded by a constant times k^-3 + 1/[k log^2 k], a summable series, while det(p_k,p_(k+1)) is asymptotic to 1/[k log k], whose series diverges. This is an abstract sequence, not a claimed conformal radial path or a counterexample to square existence.

## 5. Conditional localization and the remaining obligation

Suppose a spectral action representative can be decomposed as four signed radial endpoint terms plus a remainder R tending to zero (including any necessary area-period normalization), and its absolute value is at least c>0. If |R|<=c/2, the triangle inequality forces at least one of the four endpoint terms to have absolute value >=c/8. When the endpoint terms are controlled by the above B_r this localizes collapse to the corresponding bad sets. The action decomposition and choice of representative must be proved for the specific square-selection construction; the scalar lemma does not supply them.

Small measure does not exclude concentration: selected points can stay at a single point, even when the bad sets shrink to that point. Capacity-zero exceptional sets similarly need a separate avoidance theorem. A possible sufficient bridge is a family of selected configurations whose vertex marginals are uniformly absolutely continuous in angular measure, with a retained action and a vanishing remainder. A union bound would then exclude the event that any of the four vertices belongs to B_r, contradicting all configurations having retained action if they all collapsed. Existence of such a family is OPEN; a single spectral selector need not satisfy it.

Lean checks only the finite-scale determinant estimate, finite sum budget, scalar Young inequality, four-term localization and singleton concentration example, reusing the existing scalar estimates. Conformal analysis, asymptotic counterexample and Liouville criterion are paper-level; capacity avoidance and general square existence are open.
