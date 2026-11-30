# Divergent-area monotone spirals: jump-compatible degree construction

## Paper theorem (requires independent review)

Let psi:(0,s0] -> R be continuous strictly decreasing with psi(s)->+infinity as s->0, and assume integral_0^s0 psi(s) ds=+infinity. Then the fixed radial spiral sqrt(s) exp(i psi(s)) contains nondegenerate squares at arbitrarily small positive scales. Equivalently the swept polar area of the spiral diverges, by layer cake. No convexity, differentiability or doubling is assumed.

The proof uses the paper-level continuous strictly monotone tangent rigidity theorem of PR85. This is not a complete Lean proof or a claim of literature novelty. The key additional argument treats discontinuous Helly limits and continuous monotone limits with flat intervals by performing the degree construction on the actual continuous normalized profiles rather than inverting a possibly discontinuous limiting function.

## 1. Level-width compactness without convexity

Restrict to a positive tail. For all sufficiently large integers n let s_n=psi^(-1)(2^n), l_n=s_n-s_(n+1). The integral on [s_(n+1),s_n] is between 2^n*l_n and 2^(n+1)*l_n. Hence sum 2^n*l_n diverges. Infinitely many n have l_n>=l_(n-1)/4, since otherwise the weighted terms eventually decay geometrically by a factor at most 1/2.

On these indices put e_n=s_n, lambda_n=l_(n-1), A_n=2^n, and F_n(z)=psi(e_n+lambda_n*z)/A_n. Then e_n>=lambda_n/4, both scales tend to zero, F_n(0)=1, F_n(1)=1/2, and 0<F_n<=2 on every compact subset of I=(-1/4,infinity) for sufficiently large n. Each F_n is continuous strictly decreasing. Diagonal extraction on the rational points of I and monotone squeezing gives a bounded nonincreasing Helly limit F with convergence at every continuity point of F (choose any monotone version at jumps). F is not constant: a constant limit would be continuous everywhere, forcing both incompatible values at 0 and 1. If F is continuous on I, convergence is locally uniform, by using a finite partition with small increments of F and monotone squeezing. No convexity is needed.

## 2. The exact finite-n degree coordinates

For each n write U_n(t,w)=[F_n(t-w)-F_n(t+w)]/2 and K_n(t,w)=[F_n(t-w)+F_n(t+w)]/2-F_n(t). For t in a compact interval J, choose w0>0 small enough that t±w0 remain in I, and 2*w0 < (min J+1/4)/2. Suppose U_n(t,w0)>a+h for all t in J, where a>0 and h>0. For A in [a-h,a+h] and B in [-h,h], choose u=w_n(t,A), v=w_n(t,B) via the unique continuous inverse of the odd strictly increasing map w -> U_n(t,w) on [-w0,w0]. Existence, uniqueness and continuity follow from strict monotonicity, continuity and compactness. Let K_n^*(t,A)=K_n(t,w_n(t,A)). Monotonicity gives |K_n^*(t,B)|<=|B| even if there is no limiting inverse.

Set m=e_n+lambda_n*t, q²=(m+sqrt(m²-lambda_n²*(u²+v²)))/2 and C=(lambda_n*u/(2q),lambda_n*v/(2q)). The offset margin ensures m>0, discriminant positive and |C|/q<=1/2. The four vertices W_j=C+q*i^j have squared radii e_n+lambda_n*(t+u), e_n+lambda_n*(t+v), e_n+lambda_n*(t-u), e_n+lambda_n*(t-v). Their continuous arguments stay near the four quadrant directions. Let H_n be the three exact angle differences (psi(|W_j|²)-psi(|W_0|²) minus the corresponding argument difference), divided by A_n, and transformed by the fixed invertible linear map (d1,d2,d3)->(d2/2,(d3-d1)/2,(d2-d1-d3)/2). In these coordinates
 H_n=(A,B,K_n^*(t,A)-K_n^*(t,B))+O(1/A_n)
uniformly on the box. This is an exact finite-n sample identity apart from the bounded geometric argument correction; there is no convergence assumption on w_n.

Suppose the last component before correction is uniformly below k by a positive margin at one t endpoint of J and uniformly above k at the other endpoint, for all A,B in their boxes. The other two components already have opposing face signs around a and 0. Choose a target from the transformed lattice M(2*pi/A_n)Z³ tending to (a,0,k). The mesh and argument errors tend to zero, so all three opposing signs persist. Poincare–Miranda gives an exact target. A common rotation using the first vertex places all four vertices on the original spiral because their three relative angle congruences hold. The square is nondegenerate. Its diameter 2q tends to zero since m tends uniformly to zero; no limiting square on a different arc is used.

## 3. Discontinuous limit: a jump forces the two face signs

Suppose F has a jump at c in I, with left and right limits L>R and Delta=L-R>0. Choose a=Delta/4, h=Delta/32. Choose w0 sufficiently small for the margin in Section 2 on a neighborhood of c, and so that the oscillations on each shoulder (c-2w0,c) and (c,c+2w0) are each less than Delta/64. Take outer shoulder bounds c±2w0 and inner shoulder points c±w0/2 to be continuity points (one can choose w0 avoiding countably many values). Take continuity points t1 in (c-w0/4,c) and t2 in (c,c+w0/4), and J=[t1,t2].

For all t in J, t-w0<c-w0/2 and t+w0>c+w0/2. Thus by monotonicity and convergence at the fixed shoulder points, uniformly U_n(t,w0)>= [F_n(c-w0/2)-F_n(c+w0/2)]/2 > a+h for large n. The left shoulder error F_n(c-2w0)-F_n(t1) and right shoulder error F_n(t2)-F_n(c+2w0) are each <Delta/32 for sufficiently large n. For A in the specified box, u=w_n(t,A) is positive. At t1,
 K_n^*(t1,A)=F_n(t1-u)-F_n(t1)-A <= Delta/32-A.
At t2,
 K_n^*(t2,A)=F_n(t2+u)-F_n(t2)+A >= A-Delta/32.
Subtracting K_n^*(t,B), whose absolute value is <=h, leaves values <=-5Delta/32 and >=5Delta/32 respectively. (A>=7Delta/32.) Section 2 applies with k=0. This works for every discontinuous bounded monotone limit, since a monotone discontinuity has a positive jump. It never evaluates convergence at c and does not assume a continuous selection of limiting crossing points.

## 4. Continuous limit with a flat interval

If F is continuous but not strictly decreasing, it has a nontrivial maximal constant interval. Since F is nonconstant, at least one finite endpoint of some such interval lies in I and has varying values arbitrarily close on the nonconstant side. First consider the left endpoint c of a plateau, with F constant to its right on [c,c+d] for some d>0 and F(t)>F(c) for t<c in I. Choose w0<d/2 small enough for Section 2, and a in (0,U(c,w0)), where U uses F. Pick t1<t2<c sufficiently near c with F(t1)>F(t2), with U(t,w0)>a by a uniform margin on J=[t1,t2], and with U(t,c-t)<a by a uniform margin there. These conditions follow from continuity, U(c,w0)>a, and U(t,c-t)->0. The two distinct values can be chosen arbitrarily close to c by maximality and continuity of the plateau.

Local uniform convergence of F_n to F gives the same strict margins for U_n. Choose h>0 sufficiently small. For A in [a-h,a+h], the unique u=w_n(t,A) satisfies c-t<u<w0; thus t+u is on the plateau. Then K_n^*(t,A)=A+F_n(t+u)-F_n(t) differs uniformly from A+F(c)-F(t) by a quantity tending to zero. Take k=a+F(c)-(F(t1)+F(t2))/2. The difference in the two limiting midpoint values is positive. Choose h smaller than one eighth of that difference, as well as small enough for the inverse margins. Since |K_n^*(t,B)|<=h, the last coordinate retains opposite signs around k at t1,t2 for large n. Section 2 applies.

For the right endpoint c of a plateau, choose t1<t2 just to its right with distinct F-values, and offsets crossing into the left plateau by the identical inequalities U(t,w0)>a and U(t,t-c)<a. Then K_n^*(t,A) differs uniformly from -A+F(c)-F(t) by a quantity tending to zero. Use k=-a+F(c)-(F(t1)+F(t2))/2. The same face-sign argument works. This also covers profiles with many or accumulating plateaus, since just one plateau boundary with nonconstant side suffices.

## 5. Continuous strictly decreasing limit

In the remaining case, F is continuous strictly decreasing on I, bounded and nonconstant. It cannot be affine with nonzero slope or shifted logarithmic on the entire I, since either would be unbounded at +infinity. The paper-level local rigidity theorem of PR85 gives a compact interval J and an arbitrarily small fixed-difference window with varying K_a(t), since otherwise the local exceptional forms would glue to one exceptional form on I. Choose the window small enough for the physical square margin in Section 2. Local uniform convergence of F_n and strict invertibility of U(t,w) give uniform convergence of the finite-n inverse offset on a compact parameter box (a subsequence violating uniformity would have limiting parameters and a limiting offset violating uniqueness). Thus the strict face-sign margins from PR85 persist, and Section 2 again gives exact squares.

## 6. Scope

These three cases exhaust the Helly limit alternatives. If all paper-level arguments above and their PR85 dependency withstand independent mathematical review, the result covers every continuous strictly monotone radial spiral with divergent swept area. The Lean additions prove only the elementary mean-offset and jump/plateau sign inequalities, not Helly compactness, degree theory or the full theorem.

This is not a proof for arbitrary Jordan curves. The winding concentration extracted from a hypothetical square-free Jordan curve concerns smooth approximants; it does not imply the fixed original curve contains an infinite strictly radial-monotone spiral. The affine squared-radius finite-arc obstruction (PR82) remains relevant. The next task is to connect general winding geometry to this actual-arc theorem, or find a different mechanism that uses cross-scale compatibility without monotone polar coordinates. No such reduction or literature priority is claimed.
