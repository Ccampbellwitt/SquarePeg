# Squared-chord imbalance and the angular scale of concentration

## 1. Scope and literature constraint

Bishop's log-singular welding theorem does not determine the geometry of a particular realization. Alex Rodriguez, *Flexible curves and Hausdorff dimension*, arXiv:2601.14125 (https://arxiv.org/abs/2601.14125), proves that a given log-singular welding admits realizations of any Hausdorff dimension in [1,2], and also a positive-area realization. The latter contains squares by the elementary positive-measure translation argument of PR76. This does NOT transfer squares to a different realization, because a homeomorphism conformal off a curve need not preserve Euclidean squares on it. Nor does Hausdorff dimension one alone imply finite p-variation or Liouville regularity. We therefore use the actual boundary values of a conformal map rather than trying to infer winding concentration from the welding homeomorphism alone.

The following paper-level analysis relies on the conformal action decomposition in PR114 and the square-existence implication of Liouville regularity in Asano–Ike, arXiv:2609.11598. It does not resolve general Square Peg.

## 2. An exact centered conjugate Poisson representation

Let F be the interior disk conformal map, continuous on the closed disk, and write f(t)=F(exp(it)), g(t)=|f(t)|². Use the Hilbert-transform convention H(cos kt)=sin kt for positive integers k. For 0<r<1 the conjugate Poisson kernel is
 Q_r(u)=2r sin(u)/(1-2r cos(u)+r²).
It is odd and positive on (0,pi). The Poisson extension K_r=P_r Hg equals the convolution of Q_r with g using angular measure du/(2pi); this follows from the Fourier sine expansion of Q_r, convergent uniformly for fixed r<1.

For each t set a=f(t) and decompose
 |f(s)|²=|f(s)-a|²+2 Re(conj(a) f(s))-|a|².
At that fixed t, the conjugate Poisson extension of the constant is zero, and the conjugate of the real part of the analytic function conj(a) F is its imaginary part minus the value at zero. Pairing positive and negative offsets in the centered squared term gives the exact identity
 K_r(t)=C_r(t)+(1/(2pi)) integral_0^pi Q_r(u) D_t(u) du,
 D_t(u)=|f(t-u)-f(t)|²-|f(t+u)-f(t)|²,
 C_r(t)=2 Im(conj(f(t)) (F(r exp(it))-F(0))).
Here C_r converges uniformly to a continuous function, since F is continuous on the closed disk. If F(0)=0, its limit is identically zero. The centering is permitted separately at each evaluation angle; no differentiation of f(t) is invoked.

For the exterior meromorphic disk chart F_o=c/z+G_0 of PR114, the same convolution identity holds with its physical boundary f. The only change is the continuous correction
 C_r(t)=2 Im(conj(f(t))(G_0(r exp(it))-G_0(0)))
          -2 Im(conj(f(t)) c r exp(-it)).
Indeed the negative Fourier mode has the opposite conjugate sign. This correction likewise has a uniform continuous limit. Thus the centered squared-chord formula is valid in both angular coordinates with the same kernel. Reversing the exterior physical orientation reverses the sign of an action increment, not its absolute magnitude.

## 3. Boundary-only sufficient criterion

For any compact angular neighborhood I, suppose
 lim_(delta downarrow 0) sup_(t in I) integral_0^delta |D_t(u)| du/u = 0.       (1)
This assumes no derivative of f and permits cancellation between the two squared chord lengths before taking absolute values. It is a sufficient condition; we do not claim strict enlargement of the previously known class without a conformal example.

For 0<u<pi, Q_r(u)<=cot(u/2)<=2/u, since its denominator equals (1-r)²+2r(1-cos u). Therefore the contribution of 0<u<delta to K_r(t)-C_r(t) is uniformly small under (1). On the remaining compact angular offsets [delta,pi], Q_r converges uniformly to cot(u/2), and D_t(u) is jointly continuous. The truncated integral thus converges uniformly in t on I to a continuous function. The uniform tail bound gives uniform convergence of the full conjugate term to a continuous function on I, by the uniform Cauchy criterion. In particular this yields a continuous representative of Hg on the interior of I, because P_r Hg converges to Hg in L². PR114 implies local action-goodness there.

If (1) holds on the whole interior or exterior circle, its canonical primitives converge uniformly, so the curve is Liouville regular (for the exterior use the approximation orientation and exterior decomposition of PR114). More generally if every physical point admits an angular neighborhood on at least one side satisfying (1), PR110's mixed-side theorem yields the same conclusion. The square theorem of Asano–Ike then applies.

The square-Dini boundary modulus criterion integral_0^delta omega_f(u)^2 du/u ->0 implies (1): both nonnegative squared chords are bounded by omega_f(u)^2, so their difference in absolute value is at most omega_f(u)^2. The present criterion is stated in terms of actual opposite squared chord imbalances and does not require a closed-disk modulus estimate or control of conformal radial length.

## 4. Necessary logarithmic-scale budget for any concentrating sequence

Suppose for one canonical level family r_n=1-h_n ->1 there are shrinking angular intervals [a_n,b_n] with both endpoints tending to t* and absolute signed-area increment >=c>0. The same statement with y dx instead of the centered area form changes the increment only by a uniformly vanishing endpoint term, so reduce c if necessary. Work with the area-form increment. By PR114 the positive area-distribution primitive converges uniformly to a continuous function and the residual error tends uniformly to zero; the analogous exterior correction is continuous. Consequently for all large n,
 |K_(r_n)(b_n)-K_(r_n)(a_n)|>=3c.
In the exterior the common physical orientation may reverse the angular interval; the absolute value is unchanged.

For each fixed 0<delta<pi, the increment of C_r plus the truncated far integral over [delta,pi] between a_n,b_n tends to zero by uniform convergence of the continuous truncated expression. By a diagonal choice take delta_n down to zero sufficiently slowly that this far-and-correction increment has magnitude at most c for large n. This is a chosen localization scale, not an assertion about every possible rate of decrease. The remaining near integrals
 L_n(t)=(1/(2pi)) integral_0^(delta_n) Q_(r_n)(u) D_t(u) du
therefore satisfy |L_n(b_n)-L_n(a_n)|>=2c. At least one of a_n,b_n, call it t_n, obeys |L_n(t_n)|>=c.

Let d_n=max{|f(t_n+u)-f(t_n)| : |u|<=delta_n}. This is positive by injectivity and tends to zero by uniform continuity. The two nonnegative squared chords lie in [0,d_n²], so |D_(t_n)(u)|<=d_n². The exact kernel integral is
 integral_0^delta Q_r(u) du =
 log((h²+2r(1-cos delta))/h²)
 <= log(1+delta²/h²),
where h=1-r and we use 2(1-cos delta)<=delta² and r<=1. Thus
 c <= (d_n²/(2pi)) log(1+delta_n²/h_n²).
Equivalently
 log(1+delta_n²/h_n²) >= 2pi*c/d_n²,
 h_n <= delta_n / sqrt(exp(2pi*c/d_n²)-1).
In particular for sufficiently large n, exp(2pi*c/d_n²)>=2, giving
 h_n/delta_n <= sqrt(2) exp(-pi*c/d_n²).

This is a quantitative angular-depth obstruction: nonvanishing signed action in a shrinking physical boundary neighborhood must draw from a logarithmic angular span at least of order 1/d_n². The estimate concerns the ratio of conformal radial depth to a chosen angular localization radius, not the Euclidean thickness of the collar. It does not contradict finite conformal energy or uniform continuity, which allow very slow boundary moduli and severe angular compression.

Apply PR111 to any prescribed pair of interior and exterior depth sequences of a hypothetical square-free curve. Along the synchronized subsequence there are such concentrating arcs in both coordinates at the same physical boundary point. The preceding construction then supplies two (possibly different) localization scales delta_n^sigma and physical chord bounds d_n^sigma, each tending to zero, satisfying the exponential depth inequality with its own fixed positive c_sigma. There is no claim that the angular scales coincide under the welding, nor that the same boundary chord realizes both suprema.

## 5. Remaining problem and verification scope

Log-singularity is not by itself a square-free criterion: a positive-area realization of any such welding contains squares, as noted above. The new calculation gives a concrete boundary-geometric analytic quantity, the weighted imbalance of opposite squared chords, and a necessary exponential depth separation for concentration. It neither excludes that separation nor proves that persistent imbalance produces a square. A future step is to exploit the fact that the two chord functions are related by a monotone welding and arise from the same simple closed embedded curve. Without additional geometric structure they may both satisfy the necessary scale bounds, so no general noncollapse theorem follows.

Lean declarations in BoundedTurning.lean verify the squared-chord bound, extraction of a large local term, and the scalar inverse-square logarithmic-span estimate. The Poisson representation, integral identities, local limits, and deduction from the earlier paper-level results remain mathematical arguments requiring independent review. The exact exponential rearrangement uses elementary real calculus, not a Lean theorem in this PR. No literature priority or complete proof of Square Peg is claimed.
