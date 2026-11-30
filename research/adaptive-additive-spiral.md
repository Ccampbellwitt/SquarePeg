# Adaptive additive radial windows and rapid-growth spirals

## Paper theorem

Let psi(s) be a continuous strictly decreasing inverse squared-radius law on (0,s0], tending to infinity as s tends to zero. The open spiral is sqrt(s) exp(i psi(s)). Suppose e_n tends to zero, lambda_n>0, lambda_n/e_n tends to zero, A_n tends to infinity, and
  [psi(e_n+lambda_n z)-psi(e_n)]/A_n -> f(z)
locally uniformly on some open interval I of real numbers. Suppose f is continuous strictly decreasing and is neither affine nor shifted logarithmic on I. Then for all sufficiently large n the spiral contains an exact square of diameter (2+o(1))*sqrt(e_n).

This extends the preceding finite-difference lattice certificate (PR85, paper-level dependency) to additive windows. If f is C^3, it suffices instead to use the nonzero rank condition of PR84: f'!=0 and f'f'''-2(f'')²!=0 at some interior point. The conclusion concerns exact squares on the fixed spiral, not limits of approximating arcs.

## 1. The physical square model

Use three bounded parameters (t,u,v) with t±u,t±v in I. Put
  m=e_n+lambda_n*t,
  q²=(m+sqrt(m²-lambda_n²*(u²+v²)))/2, q>0,
  C=(lambda_n*u/(2q),lambda_n*v/(2q)).
For parameters in a fixed compact box and n sufficiently large, the discriminant is strictly positive, q/sqrt(e_n) tends uniformly to 1, and |C|/sqrt(e_n) tends uniformly to zero. Indeed m/e_n tends uniformly to 1 and the normalized discriminant tends uniformly to 1. The four complex vertices W_j=C+q*i^j form an exact square whose squared radii are
  e_n+lambda_n*(t+u), e_n+lambda_n*(t+v),
  e_n+lambda_n*(t-u), e_n+lambda_n*(t-v).
This follows by expanding the squared norms and using |C|²+q²=m. These are all positive and in the domain of psi for large n.

The arguments beta_j of W_j can be chosen continuously near the respective quadrant directions because C/q tends uniformly to zero. In particular the three relative arguments are uniformly bounded. A common rotation of the square puts it on the original spiral exactly when, for j=1,2,3,
  psi(|W_j|²)-psi(|W_0|²)-(beta_j-beta_0) belongs to 2*pi*Z.
The rotation is fixed by the first vertex.

Divide these three differences by A_n. Their uniform limit on every chosen compact parameter box is the relative sample map of f, since the relative argument terms divided by A_n vanish. Thus the same leading finite-difference box from PR85 (or local inverse-function ball from PR84) applies without any changes to its signs or degree. The mesh of the transformed lattice tends to zero as 1/A_n. The robust box/ball argument therefore solves the exact congruences for large n. The diameter is 2q=(2+o(1))*sqrt(e_n). The affine shift in squared radii has not been approximated: it is realized by the actual square.

## 2. A general rapidly growing class

Suppose psi is positive, continuously differentiable, psi'<0, and define
  lambda(s)=-psi(s)/psi'(s).
Assume lambda(s)/s->0 and the self-neglecting scale condition
  lambda(s+lambda(s)*z)/lambda(s) ->1
locally uniformly in z on the real line. The shifted arguments are positive for sufficiently small s on each compact z interval. A sufficient condition for the latter property is that lambda be differentiable with lambda'(s)->0: the mean value theorem bounds the ratio error by |z| times the supremum of |lambda'| on the shrinking interval between s and s+lambda(s)*z.

By integrating the logarithmic derivative,
 log[psi(s+lambda(s)*z)/psi(s)]
   = -integral_0^z lambda(s)/lambda(s+lambda(s)*w) dw
   -> -z
locally uniformly. Reciprocals converge uniformly since their denominators are uniformly bounded away from zero on each compact interval. Exponentiating gives the locally uniform ratio limit exp(-z). Thus with A_n=psi(e_n) and lambda_n=lambda(e_n), f(z)=exp(-z)-1. This profile is strictly decreasing and satisfies f'f'''-2(f'')²=-exp(-2z)<0 everywhere. The additive-window theorem gives exact squares at arbitrarily small positive scales (in fact for every sufficiently small base s, by the uniform-in-s estimates or a contradiction sequence).

No convexity or upper dyadic doubling assumption was needed. The conditions are sufficient, not necessary. They should not be confused with arbitrary super-polynomial growth.

## 3. Explicit examples outside the doubling class

For psi(s)=exp(s^(-p)), p>0, lambda(s)=s^(p+1)/p, hence lambda(s)/s->0 and lambda'(s)=(p+1)s^p/p->0. The upper doubling ratio is exp((2^p-1)*s^(-p))->infinity. Its swept area diverges because integral_0^s0 psi(s) ds diverges (or s(theta)=(log theta)^(-1/p) is nonintegrable at infinity). Thus the theorem includes divergent-area inverse laws that PR86's doubling assumption excludes.

For psi(s)=exp(exp(1/s)), lambda(s)=s² exp(-1/s). Its derivative is (2s+1) exp(-1/s)->0 and lambda(s)/s->0. The same conclusion applies even to this faster growth example.

## 4. Remaining issues

Divergent swept area alone has not been shown to imply either a useful multiplicative tangent or an adaptive additive tangent. Irregular monotone inverse laws may lack the self-neglecting property and strictly monotone uniform tangent limits. General winding concentration on Jordan curves need not supply a radial graph in the first place. No general Square Peg proof or priority claim is made.

Lean additions to SignedContact.lean verify the shifted squared-radius identities, exponential rank coefficient, large-root radius bounds and reciprocal error inequality. The analytic convergence, physical square construction with a square root, and lattice-degree theorem remain paper-level; the theorem depends on earlier paper-level degree arguments, not a complete Lean proof.
