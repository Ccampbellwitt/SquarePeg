# Continuous monotone tangent profiles: finite-difference degree and rigidity

## 1. Derivative-free sufficient condition

Use the scaling hypotheses and square model of nonhomogeneous-spiral-tangent-degree.md, except that the limiting profile f need only be continuous and strictly decreasing on an open positive interval I. For t in I and w small enough put
 U(t,w)=[f(t-w)-f(t+w)]/2,
 V(t,w)=[f(t-w)+f(t+w)]/2.
For each t the map w -> U(t,w) is continuous strictly increasing and odd. On any nondegenerate compact interval J in I, choose a positive uniform bound w0 so t±w0 remain in I, and the square model t²>2*w0² is valid. By compactness min_(t in J) U(t,w0)>0. For |a| below this minimum there is a unique w=w(t,a) in (-w0,w0) with U(t,w)=a. The inverse depends continuously on (t,a): convergent sequences have convergent subsequences of w in the compact interval [-w0,w0], and uniqueness determines every subsequential limit. Define K_a(t)=V(t,w(t,a))-f(t).

Suppose for some sufficiently small a, K_a(t) is not constant on J. Pick t1<t2 with different values. In the leading angular-difference map, make the invertible linear output change to (U(t,u),U(t,v),V(t,u)-V(t,v)) as in the preceding note. Use the new continuous parameter coordinates (t,A,B) with u=w(t,A), v=w(t,B). Then the map is exactly
  (A,B,K_A(t)-K_B(t)).
At (A,B)=(a,0) the third component is K_a(t). Choose k strictly between K_a(t1) and K_a(t2). By continuity, there exists h>0 small enough that on the entire A,B rectangle [a-h,a+h] x [-h,h], the third component at t1 stays strictly on one side of k and at t2 strictly on the other, with uniform positive margin.

Thus for the box [t1,t2] x [a-h,a+h] x [-h,h], the three output coordinates minus (a,0,k) have strict opposing signs on their respective pairs of faces (reverse the third sign if necessary). Poincare–Miranda, or homotopy to a suitable affine coordinate map, yields a robust nonzero degree. The normalized exact angular-difference maps converge uniformly on this box by the assumed locally uniform convergence of the radial profile. The transformed lattices M(2pi/A_n)Z³, where M is the fixed invertible output transformation, have covering radii tending to zero. Choose targets from these lattices converging to (a,0,k). The strict face signs persist for large n; Poincare–Miranda supplies exact congruences. The square radii and diameters are as in the preceding model, bounded above and below by positive constants times sqrt(eps_n). These squares lie on the fixed original radial spiral, not its approximants.

## 2. Rigidity of failure for all sufficiently small differences

Suppose on a compact interval J with nonempty interior every K_a is constant on J for 0<a<a0, with a0 chosen as above. Write the constant H(a). Since w(t,a)->0 uniformly on J by continuity and compactness, H(a)->0. Let h=f^{-1} on f(I), a continuous strictly decreasing function. For t in J write m=f(t)+H(a). The endpoints t-w,t+w have f-values m+a,m-a. Their mean is t. Hence
 h(m-H(a))=[h(m-a)+h(m+a)]/2.
This equation holds for all m in f(J)+H(a) and all sufficiently small a. For any compact interval L contained in int(f(J)), the equation therefore holds on a neighborhood of L for every sufficiently small a, with all shifted arguments in f(I).

Mollify h in its argument on that neighborhood by a smooth nonnegative compactly supported kernel, strictly positive on the interior of its support and with integral one. For sufficiently small kernel radius the resulting smooth h_sigma satisfies the same equation on L for all sufficiently small a: integrate the equation at m minus the convolution variable. Its derivative is strictly negative there. Indeed the distributional derivative of the continuous strictly decreasing h is a negative locally finite measure with strictly positive total variation on every nonempty open subinterval; convolution with a positive kernel gives a strictly negative value. No derivative of h is assumed.

Fix one such mollification and one interior m. Taylor expansion of the symmetric average gives
 h_sigma(m-H(a))-h_sigma(m)=a² h_sigma''(m)/2+o(a²).
Since h_sigma'(m) !=0 and H(a)->0, the mean value theorem first implies H(a)=O(a²), and Taylor expansion on the left then gives
 H(a)/a² -> -h_sigma''(m)/(2h_sigma'(m)).
The limit is a constant independent of m and of the choice of mollification, because H(a) was fixed before smoothing. Calling minus twice this limit k, every sufficiently small mollification satisfies h_sigma''=k*h_sigma' throughout int(L). Consequently h_sigma is affine if k=0 and is C_sigma*exp(k*m)+D_sigma otherwise. On each compact subinterval, uniform convergence h_sigma->h determines the two coefficients from two distinct interior values, so h itself has the same form. Strict monotonicity ensures the nonconstant coefficient does not vanish. Exhaustion by compact subintervals and agreement on overlaps give this representation throughout int(f(J)).

Inverting shows that f on int(J) is either affine or A*log|t+B|+C with nonzero A and no pole in the interval. This proof uses no differentiability of f. Conversely these two local profile forms have constant K_a wherever the small differences are defined: their inverse h is affine or exponential, for which the midpoint identity holds with H(a)=0 or H(a)=-log(cosh(k*a))/k respectively. Uniqueness follows from strict monotonicity. Thus the finite-difference degeneracy is exact locally.

If no finite-difference certificate can be constructed anywhere in I, apply the preceding argument to each compact subinterval J (all sufficiently small a must give constant K_a). The local representations agree on overlaps; in inverse coordinates the constant k is unique for a nonconstant smooth function, so connectedness yields a single affine or exponential inverse on f(I). This gives the same exceptional classification on the full interval. Equivalently a continuous strictly decreasing profile that is neither affine nor shifted logarithmic admits a certificate on some compact subinterval.

## 3. Limitations

This classifies failure of the finite-difference degree method, not square-free curves. In particular it does not show that a logarithmic spiral is square-free, or that arbitrary monotone divergent-area spiral laws admit strictly decreasing nonexceptional uniform tangent profiles. Step-like limits, affine tangent limits and absence of compactness remain unresolved. The smoothing is used only on the abstract inverse profile to prove rigidity; it does not replace the original spiral or assert that squares of smoothed spirals persist.

The result is a paper proof requiring independent review. Supporting Lean declarations certify scalar sample identities, midpoint arithmetic and face sign persistence, not the mollification, degree or full geometric theorem. No literature priority or general Square Peg solution is claimed.
