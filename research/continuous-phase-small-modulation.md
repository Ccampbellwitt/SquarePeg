# Continuous phase profiles: a modulus-of-continuity degree certificate

## Paper theorem

Let s(theta)>0 be continuous on an infinite tail, tend to zero, and satisfy s(theta+2pi)<s(theta). Assume p>0 and theta*s(theta)^p-a(theta)->0, with a positive continuous 2pi-periodic phase. Put k=2p and g=log a. Write O=max g-min g and omega(delta)=sup{|g(t)-g(u)|: |t-u|<=delta} on the periodic real lift. Define
 H_g(t)=[g(t)-g(t+pi/2)+g(t+pi)-g(t+3pi/2)]/4.
Suppose some t0 has H_g(t0)!=0 and some 0<h<1/sqrt(2) satisfies
 O/2 < k*h/(1+2*h²),
 omega(h/(1-h)) + k*h²/(1-sqrt(2)*h) < |H_g(t0)|.
Then the actual nested spiral contains exact nondegenerate squares of diameter comparable to sqrt(e) for every sufficiently small e>0.

In particular for any continuous periodic shape g0 with H_g0 not identically zero, the phase a=exp(epsilon*g0) satisfies the conditions for each fixed p>0 and all sufficiently small epsilon>0. Also, for any fixed such phase a, the conditions hold for all sufficiently large p. No angular symmetry or differentiability of g is assumed.

## 1. The square box and first two harmonic signs

Use normalized square vertices W_j=q exp(i t)(i^j+w), w=x+i*y, |x|,|y|<=h. All vertices are away from zero and have bounded continuous local arguments beta_j=t+j*pi/2+arg(1+i^(-j)w). Let L_j=g(beta_j)-k log|W_j| and define harmonic coordinates
 M=(L0+L1+L2+L3)/4,
 A=(L0-L2)/2, B=(L1-L3)/2,
 H=(L0-L1+L2-L3)/4.
This is an invertible linear transform. Scale q affects only M, which is set to any desired m continuously by q=exp((M_at_q=1-m)/k).

On x=h the radial contribution to A is
 -(k/4)*log[(1+x²+y²+2x)/(1+x²+y²-2x)]
 <= -k*h/(1+2*h²).
Here log((1+d)/(1-d))>=2d for 0<=d<1 follows by integration. On x=-h the opposite bound holds. The angular contribution is a half difference of two values of g, hence at most O/2 in absolute value without any symmetry hypothesis. Thus A has strict opposing signs on x=±h. Rotating the coordinates by a quarter turn yields the corresponding signs for B on y=±h.

## 2. Quadratic radial cancellation in the alternating harmonic

At w=0 the alternating harmonic is exactly H_g(t), since the radial samples are all equal. The angular shifts are bounded by h/(1-h): each complex number 1+i^(-j)w has real part at least 1-h and imaginary part of absolute value at most h, and |atan u|<=|u|. Therefore the difference between the alternating phase sample and H_g(t) is at most omega(h/(1-h)).

For the radial part, the analytic logarithm series for |z|<1 gives
 |log(1+z)-z| <= sum_(n>=2)|z|^n/n <= |z|²/[2*(1-|z|)].
Taking real parts estimates log|1+z|. The alternating sum of the linear samples Re(i^(-j)w) is zero. The alternating radial harmonic consequently has absolute value at most
 k*|w|²/[2*(1-|w|)] <= k*h²/(1-sqrt(2)*h).
The constant radial term -k log q also cancels. Combining the two estimates proves the second hypothesis preserves the strict sign of H on the entire orientation face t=t0. Since H_g(t0+pi/2)=-H_g(t0) by 2pi-periodicity alone, the opposite orientation face has opposite strict sign.

Take t in [t0,t0+pi/2], x,y in [-h,h], and m in [m0-d,m0+d] for d>0, with q as above. The four leading log harmonics minus (m0,0,0,0) have strict opposite signs on all four corresponding face pairs. Compactness gives a positive margin. This is a robust degree box with no derivative of g used.

## 3. Exact squares via the nested-turn interpolant

By PR93 the actual membership map E_e,j=e^p*(T(e*|W_j|²,beta_j)-beta_j) converges uniformly to exp(L_j) on this fixed box. The limits are positive with positive common lower bound. Thus the harmonic transform of log E_e converges uniformly to (M,A,B,H). Round the positive vector (exp m0,...,exp m0) to a vector in (2pi e^p Z)^4 before taking its logs; the rounded vector is positive for sufficiently small e and its transformed log converges to the desired target. Strict face signs persist, so Poincare-Miranda gives E_e equal to the rounded lattice vector at some box parameter. The four physical vertices sqrt(e)*W_j are therefore on the actual original spiral. Its diameter is 2q sqrt(e), comparable to sqrt(e) because q stays bounded away from zero and infinity on the fixed box.

## 4. The small-amplitude and large-power consequences

For g=epsilon*g0 put O0=osc(g0)>0 and choose h=epsilon*O0/k. The first strict inequality follows from 2h²<1. For the second, divide by epsilon: the angular contribution becomes omega0(h/(1-h))->0 by uniform continuity, and the radial contribution becomes epsilon*O0²/[k*(1-sqrt(2)*h)]->0. The right side is |H_g0(t0)|>0, so both conditions hold for sufficiently small epsilon. For fixed g and k tending to infinity use h=O/k instead; the angular error and radial error both tend to zero while |H_g(t0)| stays positive.

For a concrete singular continuous example, let g0 on [0,pi/2] be the standard Cantor staircase rescaled to this interval, reflect it on [pi/2,pi] and extend with period pi. It is continuous, nonconstant, has derivative zero almost everywhere, and is not absolutely continuous. Its values at 0 and pi/2 are 0 and 1, so H_g0(0)=-1/2. Hence a=exp(epsilon*g0) is covered for sufficiently small positive epsilon. The exact law s(theta)=(a(theta)/theta)^(1/p) is strictly nested by periodicity and has divergent swept area for p>=1. The example illustrates why derivative-based rank selection is not necessary for every singular phase.

## 5. Scope and verification

The theorem is not universal over arbitrary continuous phase functions for fixed p. It needs a nonzero alternating component and the stated finite margin inequalities, or the small-amplitude/large-power regimes. Profiles with H_g identically zero, and those with large oscillation or insufficient angular modulus relative to p, need different arguments. The inverse-power phase asymptotic and strict nesting remain substantive assumptions. No arbitrary Jordan-curve reduction or literature priority claim is made.

Supporting Lean lemmas certify alternating shift and error identities, a sufficient numerical radial margin and orientation face perturbation signs. The logarithm series, angle estimates, uniform continuity, interpolant transfer and Poincare-Miranda proof remain paper-level and require independent review. No full formal proof or general Square Peg solution is claimed.
