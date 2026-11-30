# Convex divergent-area spirals without a doubling hypothesis

## Conditional paper theorem

Let psi:(0,s0] -> R be continuous, strictly decreasing and convex, with psi(s)->+infinity as s->0. Suppose integral_0^s0 psi(s) ds diverges to +infinity (equivalently the swept area of the radial spiral sqrt(s) exp(i psi(s)) diverges, by the layer-cake identity in the convex doubling note). Then this fixed spiral contains exact nondegenerate squares at arbitrarily small positive scales.

This removes the upper doubling and self-neglecting scale conditions in earlier sufficient theorems. It relies on the paper-level finite-difference rigidity and lattice degree argument in PR85, not a complete Lean formalization of that dependency. No priority claim is made.

## 1. Level-width selection

Restrict to a tail with psi positive. For all sufficiently large integers n put s_n=psi^(-1)(2^n) and l_n=s_n-s_(n+1)>0. The s_n tend to zero. Since psi lies between 2^n and 2^(n+1) on [s_(n+1),s_n], the divergent integral implies sum_n 2^n*l_n=infinity. If l_n<l_(n-1)/4 eventually, the weighted terms decay by at least a factor two and the sum converges. Hence infinitely many n satisfy l_n>=l_(n-1)/4.

Along these n put e_n=s_n, lambda_n=l_(n-1), A_n=2^n. Then lambda_n>0 tends to zero, e_n>=l_n>=lambda_n/4, and
 F_n(z)=psi(e_n+lambda_n*z)/A_n
satisfies F_n(0)=1 and F_n(1)=1/2. For z>-1/4 we have e_n+lambda_n*z>s_(n+1) whenever n is selected, and so F_n(z)<=2. Each fixed compact subset of (-1/4,infinity) is eventually in the domain, since e_n and lambda_n tend to zero; on it F_n is positive, decreasing, and convex.

## 2. Compactness and the possible flat tail

The uniform bounds 0<F_n<=2 on compact subsets of (-1/4,infinity) and convexity imply local equicontinuity (bound secant slopes using slightly larger intervals). Arzela-Ascoli and diagonal extraction give locally uniform convergence to a continuous convex nonincreasing function F on (-1/4,infinity), with 0<=F<=2, F(0)=1 and F(1)=1/2. In particular F is nonconstant and has a finite limit at +infinity. Put f=F-1; the exact normalized difference profiles converge to f.

Convexity implies either F is strictly decreasing throughout this domain, or there is a finite c>0 such that F is strictly decreasing on (-1/4,c) and constant on [c,infinity). Indeed equality at two distinct arguments implies constancy to the right by the secant slope inequality and monotonicity. In the first case, f cannot be affine with nonzero slope or shifted logarithmic globally, since both are unbounded at +infinity; the derivative-free rigidity theorem yields a finite-difference certificate on a compact subinterval. Its local proof uses only a sufficiently small offset relative to the distance from the interval endpoints, so applies after translating the argument by 1/4.

In the second case we need a plateau-compatible extension of that certificate. Choose a small fixed w0>0 with [c-2w0,c+2w0] inside the domain and with w0 sufficiently small relative to c+1/4 for the square model below. For t<c sufficiently near c, U(t,w)=[f(t-w)-f(t+w)]/2 is odd and strictly increasing for |w|<=w0: on the positive half at least the left argument stays in the strictly decreasing region. It is continuous in both variables. Choose a>0 smaller than U(c,w0); then by continuity U(t,w0)>a and U(t,c-t)<a for t<c sufficiently close to c. Thus the unique solution w(t,a) lies in (c-t,w0), and depends continuously on (t,a) on small parameter neighborhoods by compactness and uniqueness. Its right endpoint is in the constant region, so the fixed-difference balance is
 K_a(t)=[f(t-w(t,a))+f(t+w(t,a))]/2-f(t)
       =a+f(c)-f(t).
This varies strictly with t. Choose two distinct t values in this neighborhood and a small compact interval J between them. The same inverse U(t,w) exists also for differences near zero and near a, continuously for t in J. Therefore the Poincare-Miranda box in PR85 applies: use coordinates (t,A,B), offsets u=w(t,A), v=w(t,B), and the leading transformed angular map (A,B,K_A(t)-K_B(t)); at (A,B)=(a,0) the last coordinate changes between the selected t endpoints. A sufficiently small A,B rectangle preserves strict opposing face signs, including a positive error margin. No inversion of f on its plateau is required.

## 3. Physical square geometry with arbitrary relative window width

We do not need lambda_n/e_n->0. We only know e_n>=lambda_n/4. On any compact t interval inside (-1/4,infinity), choose the local offsets u,v sufficiently small that |u|+|v| <= (t+1/4)/2 throughout the chosen parameter box. This is possible in the strict case because the rigidity argument gives certificates with arbitrarily small offsets somewhere if f is nonexceptional: if every compact subinterval had all sufficiently small differences constant, the local classifications would glue to one exceptional function. In the plateau case w0 was chosen small in advance.

Set m=e_n+lambda_n*t, q²=(m+sqrt(m²-lambda_n²*(u²+v²)))/2 and C=(lambda_n*u/(2q),lambda_n*v/(2q)), with q>0. Since m>=lambda_n*(t+1/4)>0 and the offsets satisfy the margin, the discriminant is positive and |C|/q<=1/2. The latter follows from 2q²>=m and lambda_n*sqrt(u²+v²)<=m/2. As in PR87 the square vertices W_j=C+q*i^j have exactly the four squared radii e_n+lambda_n*(t+u), e_n+lambda_n*(t+v), e_n+lambda_n*(t-u), e_n+lambda_n*(t-v). Because |C|/q<=1/2, their arguments have continuous uniformly bounded lifts near the four quadrant directions, regardless of whether lambda_n/e_n tends to zero.

A common rotation makes these vertices lie on the original spiral if and only if the three relative angles satisfy the congruences psi(|W_j|²)-psi(|W_0|²)-(arg W_j-arg W_0) in 2*pi*Z. After division by A_n, the exact difference maps converge uniformly on the compact parameter box to the relative samples of f. The transformed lattice has mesh tending to zero. Select a lattice point near the interior target in the robust face-sign box above (or from the strict case certificate). Uniform convergence preserves every strict face sign and Poincare-Miranda yields the exact congruences. Every square thus lies on the actual fixed spiral.

The diameter 2q is positive for each selected n. On the compact box m<=e_n+lambda_n*max(0,t_max)->0 and q²<=m, so the diameters tend to zero. They are comparable to sqrt(e_n): lambda_n<=4e_n and t is bounded away from -1/4, so m/e_n stays between positive constants. This is sufficient because the squares are already on the original arc and need not survive an approximant limit.

## 4. Scope and remaining problem

Convexity of psi was the only shape assumption used for compactness and the classification of the possible flat tail. No doubling, smoothness, regular variation, self-neglecting scale, or a priori uniform tangent limit is required. The selected level widths exist for every monotone inverse law with divergent swept area, but without convexity they do not ensure local equicontinuity. A bounded monotone sequence may converge only pointwise at continuity points, with jumps. Handling these discontinuities by a square-specific degree argument, or obtaining a different rescaling without convexity, is the next obstacle. An arbitrary winding-concentration arc on a Jordan curve still need not be an actual infinite radial spiral.

Supporting Lean additions in LocalCutoff.lean prove weighted-width geometric decay and budget, plateau balance identities, and a numerical discriminant margin. The compactness, finite-difference rigidity, plateau degree construction, and geometric theorem remain paper-level, requiring independent review. No general Square Peg proof or claim of literature novelty.
