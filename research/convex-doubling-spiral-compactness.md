# Convex doubling inverse radial laws: extracting a nonexceptional tangent

## Paper theorem

Let psi:(0,s0]->R be continuous strictly decreasing, convex, positive (after restriction to a tail), and tend to +infinity as s->0. Suppose for some finite C>=1 and all sufficiently small s,
  psi(s/2)<=C psi(s).
Assume the swept area of the radial spiral sqrt(s)*exp(i psi(s)) diverges. Then the spiral contains exact nondegenerate squares at arbitrarily small positive scales.

This is a paper-level conditional theorem using the continuous tangent-profile finite-difference degree and rigidity theorem submitted in PR85. It does not assume that theorem has been Lean-certified in full. No literature priority claim is made.

## 1. Divergent area yields record scales

The inverse function s(theta)=psi^{-1}(theta) is continuous decreasing. Tonelli's theorem applied to the region under its graph gives
  integral_{psi(s0)}^infinity s(theta) dtheta
    = integral_0^s0 [psi(s)-psi(s0)] ds.
The polar swept area is half the left side, so divergence implies integral_0^s0 psi(s) ds=infinity.

Fix any q in (0,1), for example q=1/2. Then s^q psi(s) is unbounded as s->0: otherwise psi(s)<=M s^(-q) on a sufficiently small tail, an integrable majorant. Choose a sequence of compact intervals [a_n,s0] with a_n->0 for which the maximum of s^q psi(s) tends to infinity, and let eps_n be a maximizing point on each interval. By boundedness away from zero, eps_n->0, and by passing to a subsequence we may take eps_n decreasing. The record property implies
  s^q psi(s)<=eps_n^q psi(eps_n) for eps_n<=s<=s0.
Thus F_n(z)=psi(eps_n z)/psi(eps_n) satisfies F_n(1)=1 and
  F_n(z)<=z^(-q) for z>=1 in its domain.

More generally this argument needs only unboundedness of s^q psi(s) for some q>0, not area divergence itself.

## 2. Local uniform compactness

On any fixed compact [a,b] subset (0,infinity), the F_n are defined for all sufficiently large n. Choose nonnegative integers k,l with 2^(-k)<=min(a,1), 2^l>=max(b,1). By monotonicity and iterating the doubling bound at the appropriate original scales, for all sufficiently large n,
  C^(-l)<=F_n(z)<=C^k
throughout [a,b]. All those original scales are small for large n. In particular the bounds are strictly positive and finite on each compact subinterval.

The F_n are convex and decreasing. Local uniform boundedness of convex functions on slightly larger compact intervals gives a uniform Lipschitz bound on any smaller compact interval: the secant slopes within the smaller interval are bounded by the two outer secant slopes, whose denominators are bounded below by the chosen positive margins. Thus the sequence is locally equicontinuous. Arzela–Ascoli and a diagonal subsequence over compact intervals exhausting (0,infinity) give a locally uniform limit F.

The limit is continuous, convex, nonincreasing, strictly positive at every positive z, and F(1)=1. The record inequality passes to the limit so F(z)<=z^(-q) for z>=1, implying F(z)->0 as z->infinity.

## 3. Strict monotonicity and exclusion of both exceptional forms

If F(x)=F(y) for x<y, convexity gives for every z>y
  0=(F(y)-F(x))/(y-x)<=(F(z)-F(y))/(z-y).
Monotonicity forces equality and hence F(z)=F(y)>0 for all z>y, contradicting the limit at infinity. Therefore F is strictly decreasing.

The normalized difference profiles f_n=F_n-1 converge locally uniformly to f=F-1. The profile f is continuous strictly decreasing and has finite limit -1 at infinity. It is neither affine with nonzero slope nor a shifted logarithm with nonzero coefficient on all of (0,infinity), since both are unbounded at infinity (a logarithmic pole inside the domain is also excluded). A constant profile is excluded by strict monotonicity.

The derivative-free rigidity theorem of PR85 implies that on some compact interval the fixed-difference balance varies, providing a robust degree box for the leading angular map. Indeed, if no such interval existed, the local classification would glue to one affine or shifted-logarithmic form on the connected positive axis. Apply the lattice target theorem with A_n=psi(eps_n)->infinity and these difference profiles. For all sufficiently large n of the selected subsequence, the resulting exact squares lie on the original spiral and have diameters comparable to sqrt(eps_n). This proves the assertion.

## 4. Scope and dependencies

This eliminates any need to assume a nonexceptional tangent in advance for the specified convex doubling class. Convexity is used for compactness and strictness, doubling for positive finite bounds across the whole positive rescaled axis, and record growth for exclusion of the exceptional profiles. None of these assumptions has been deduced from arbitrary signed winding concentration on a Jordan curve. Divergent-area spirals can grow faster than doubling, or fail convexity, and arbitrary monotone radial laws need not be locally equicontinuous after this normalization.

The theorem is conditional on the paper-level rigidity argument of PR85, which has supporting Lean declarations but no complete formalization of mollification or degree. The new Lean additions to QuantitativeStability.lean cover only doubling iteration, the normalized record ratio, and the scalar convex plateau exclusion. The Tonelli, record-scale compactness and geometric applications remain paper-level. No general square-peg solution or novelty relative to published spiral results is claimed.

Next objective: remove convexity and/or doubling by obtaining usable rescalings on narrower squared-radius windows or using a finite-difference argument without tangent convergence. These are open steps in this research program.
