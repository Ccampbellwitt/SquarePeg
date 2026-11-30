# Nonsmooth phase profiles: finite-difference face signs and C^0 stability

## Paper theorem

Let s(theta)>0 be continuous on a tail, tend to zero, and satisfy strict nesting s(theta+2pi)<s(theta). Assume p>0 and theta*s(theta)^p-a(theta)->0 for a positive continuous 2pi-periodic phase function a. Suppose g=log a is pi-periodic but not pi/2-periodic, and g is Lipschitz with constant L<2p. Then the actual spiral sqrt(s(theta))*exp(i theta) contains nondegenerate squares at every sufficiently small positive scale e, with diameter comparable to sqrt(e).

This proof requires no derivatives of the phase profile. It also supplies a robust degree certificate open under uniform perturbations of log a, including perturbations that break symmetry.

## 1. Finite-difference signs

Use normalized square vertices W_j=q exp(i t)(i^j+w), w=x+iy and q>0. Fix a small h>0 with |x|,|y|<=h and sqrt(2)h<1. All vertices are nonzero; their local arguments beta_j=t+j*pi/2+arg(1+i^(-j)w) are continuous. Let D_j=a(beta_j)/|W_j|^(2p), and L_j=log D_j. Define four harmonics M=(L0+L1+L2+L3)/4, A=(L0-L2)/2, B=(L1-L3)/2, H=(L0-L1+L2-L3)/4. These are invertible linear coordinates. The scale q affects only M, and can be chosen continuously to set M=m by q=exp((M_at_q=1-m)/(2p)).

On x=h, the radial contribution to A equals
 -(p/2)*log((1+x²+y²+2x)/(1+x²+y²-2x))
 <= -2p*h/(1+2h²).
Indeed log((1+d)/(1-d))>=2d for 0<=d<1, obtained by integrating 2/(1-d²)>=2. On x=-h the radial contribution is at least 2p*h/(1+2h²).

By central symmetry, the angular contribution to A is half the difference of g at t+arg(1+w) and t+arg(1-w). Each angular deviation has magnitude at most h/(1-h), since the real part of 1±w is at least 1-h and |atan z|<=|z|. Hence the angular contribution has magnitude at most L*h/(1-h). Exactly the same argument in the rotated coordinates i^(-1)w=y-ix gives opposite signs for B on y=±h. Choose h small enough that
 L*h/(1-h)<2p*h/(1+2h²).
This is possible because L<2p. For example (2p+2L)h<2p-L suffices when 0<h<1. Thus A and B have strict opposing signs on their respective faces for every orientation t.

At w=0 the alternating harmonic equals H0(t)=[g(t)-g(t+pi/2)]/2. Choose t1 with H0(t1)!=0 and t2=t1+pi/2. Central symmetry gives H0(t2)=-H0(t1). On the whole center box, uniform bounds for each phase and radial error relative to its centered value (at the same q) give
 |H-H0(t)| <= L*h/(1-h)+2p*(-log(1-sqrt(2)*h)).
Here the norm of each 1+i^(-j)w lies in [1-sqrt(2)h,1+sqrt(2)h], and the absolute logarithm is bounded by -log(1-sqrt(2)h). The alternating sum cancels all q contributions. Shrink h further so the right side is less than |H0(t1)|. This leaves strict opposite signs for H on the two orientation faces.

Choose a compact mean interval [m0-d,m0+d] with d>0. On the four-dimensional parameter box with variables (m,x,y,t) in this interval times [-h,h]^2 times [t1,t2], the leading log harmonics minus (m0,0,0,0) have strict opposing signs on every corresponding face pair. Signs may be reversed independently. The minimum absolute face margin is strictly positive.

## 2. Exact nested spiral membership

By the interpolation theorem of PR93, T(r,phi) is a continuous exact turn-count field for squared radius r, and membership is T(r,phi)-phi in 2pi Z. The uniform phase asymptotics imply
 E_e,j=e^p*(T(e*|W_j|²,beta_j)-beta_j) -> D_j
uniformly on the box. The D_j are positive with a uniform positive minimum, so log E_e is defined for small e and converges uniformly to log D. The target (m0,0,0,0) in harmonic log coordinates corresponds to the positive vector d*=(exp m0,...,exp m0). Round d* in the original coordinates to a vector d_e in (2pi e^p Z)^4. For small e it is positive, and its harmonic logs approach the prescribed target. Therefore the exact harmonic logs minus the rounded target preserve all strict face signs. Poincare-Miranda gives a simultaneous zero. Inverting the log and harmonic transform gives E_e=d_e exactly, so the actual four vertices sqrt(e)W_j belong to the original spiral. Since q is bounded above and below by positive constants on the compact box, the diameter is comparable to sqrt(e).

For an explicit nondifferentiable example choose g(theta)=kappa*|cos theta| with 0<kappa<2p. It is pi-periodic, not pi/2-periodic, and globally kappa-Lipschitz. Its exponential is a positive continuous phase. The exact phase-modulated spiral s(theta)=(a(theta)/theta)^(1/p) satisfies strict nesting and, for p>=1, divergent swept area.

## 3. Uniform stability and a genericity consequence

Define a robust four-coordinate certificate at a phase a to mean a continuous parameterization of nondegenerate squares on a compact box with vertices bounded away from the origin, bounded continuous vertex argument lifts, and strict opposing coordinate face signs for a fixed invertible linear transform of the four leading log phase values minus a fixed target. Such a certificate yields exact squares by the argument of Section 2, using the original-coordinate lattice and then taking its logarithm. If the certificate instead is given by an inverse-function ball of the leading positive phase map, the same uniform stability follows from the Brouwer target-plus-identity-minus-map argument used in PR96.

For any fixed such certificate, replacing log a by log a_tilde changes each leading log sample by at most ||log a_tilde-log a||_infinity. The linear transform has a finite operator norm. The strict face margin therefore survives all sufficiently small uniform perturbations, irrespective of symmetry or differentiability. In the inverse-function ball version uniform perturbation similarly preserves the map-into-ball margin. In particular the nondifferentiable example above has an entire open neighborhood of phases to which the theorem applies, including nonsymmetric and non-Lipschitz phases.

Conditional on the paper proofs of PR95 and PR96, the set of positive continuous periodic phases admitting robust four-coordinate certificates is open and dense in the uniform log topology for each fixed p>0. Indeed every positive nonconstant C² phase has a certificate by those two results: PR96 handles profiles not pi/4-periodic, and PR95 handles the remaining nonconstant quarter-periodic profiles. Smooth nonconstant periodic log phases are uniformly dense in continuous periodic logs, by periodic convolution and, if the approximation is constant, adding a small nonconstant smooth term. Openness follows from the fixed-margin argument just given. The constant profile is handled by the separate three-coordinate reference spiral transfer, not claimed to have a robust four-coordinate certificate.

Density alone is not a proof for every continuous phase. The certificate margins may approach zero under approximation. The scale at which a perturbation admits a lattice target may also approach zero; passing to a limit of phases could therefore collapse the squares. No universal arbitrary-continuous-phase theorem is asserted.

## 4. Verification and remaining scope

The Lean additions verify a sufficient algebraic inequality for strict face margins and elementary perturbation inequalities. The logarithmic and angular estimates, Poincare-Miranda construction, and genericity consequence remain paper-level; the latter depends on the paper results of PR95 and PR96. All claims need independent review. The uniform power-phase asymptotic and strict nesting are still substantive assumptions; this does not imply the Square Peg Conjecture for arbitrary Jordan curves. No priority claim is made.
