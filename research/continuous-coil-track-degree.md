# Continuous nonlinear winding tracks: derivative-free relative degree

## Paper theorem

Let f be continuous strictly increasing on [1-eta,4], eta>0, with C=f(1). For integers N tending to infinity put tau=(f(4)-C)/(2pi N). Consider the actual finite paired tracks of PR104, with squared radii f^(-1)(C-tau alpha) on [-2pi N,0] and f^(-1)(C-pi tau-tau alpha) on [-2pi N-pi,0]. For large N these are well defined. Normalize the physical inner radius to 1, so the physical outer radius is R and one normalized unit is R/2.

If f on (1,4) is neither affine nor a shifted logarithm, then for every sufficiently large N the two tracks alone contain an exact square of physical diameter greater than R/sqrt(2). The positive relative lower bound is independent of f; the threshold N can depend on f. No differentiability, connector, convexity, or control of derivatives is required. This is a paper-level deduction from the continuous finite-difference rigidity theorem of PR85.

## 1. Exact relative membership

A normalized point z with 1<|z|²<4 lies on one of the actual finite tracks if and only if
 f(|z|²)+tau arg z in C+pi tau Z.
This does not require differentiability of f. Indeed if the integer index is even choose alpha=(C-f(|z|²))/tau, strictly between -2pi N and 0. If it is odd choose alpha=(C-pi tau-f(|z|²))/tau, strictly between -2pi N-pi and 0. In either case the lifted angle is congruent to arg z modulo 2pi, and the inverse radius is exactly the prescribed one. The converse follows by substitution. For these relative constraints a square need not have a specified orientation: a common rotation adds the same tau times the rotation angle to all four fields, so if their three differences from the first are in pi tau Z, choose a rotation of angle in [0,pi] to place the first field in C+pi tau Z. All four are then in that lattice. The finite angle bounds follow from the squared radii alone.

## 2. Three-variable degree with no differentiability

Put g=-f, a continuous strictly decreasing function on I=(1,4). Use the exact square model of PR85: for t in a compact subinterval of I and u,v sufficiently small,
 q²=(t+sqrt(t²-u²-v²))/2,
 D=(u+iv)/(2q),
 W_j=D+q*i^j, j=0,1,2,3.
The four squared radii are respectively t+u,t+v,t-u,t-v. All are in I, the discriminant is strictly positive, and the vertices admit continuous bounded local angle lifts beta_j by taking offsets sufficiently small relative to the positive mean t.

For w sufficiently small define U(t,w)=[g(t-w)-g(t+w)]/2, V(t,w)=[g(t-w)+g(t+w)]/2. The inverse w(t,A) of U in w is continuous, by strict monotonicity and compactness. Put K_A(t)=V(t,w(t,A))-g(t). The derivative-free rigidity result in PR85 states that if every such local K_A is constant in t for all sufficiently small A then g is affine or shifted logarithmic throughout I. Our hypothesis excludes both. Thus there is a compact interval J=[t1,t2] in I and a sufficiently small fixed a for which K_a(t1)!=K_a(t2), with the square model valid for the required offsets.

Take u=w(t,A), v=w(t,B). The three relative g-sample differences from the first vertex, under the invertible linear map
 M(d1,d2,d3)=(d2/2,(d3-d1)/2,(d2-d1-d3)/2),
 become exactly (A,B,K_A(t)-K_B(t)). Choose k strictly between K_a(t1),K_a(t2). On a small closed rectangle of A,B around a,0, the third coordinate retains strict opposite signs relative to k on the two t endpoint faces. The other two coordinates have strict opposing signs relative to a,0 on their corresponding faces. This gives a compact three-dimensional degree box with a strictly positive boundary face margin.

## 3. Exact relative angular lattice hit

Use the three relative exact fields
 d_j(t,A,B)=g(|W_j|²)-g(|W_0|²)-tau*(beta_j-beta_0), j=1,2,3.
These are the negatives of the three differences of the actual membership fields. Their transformed vector M(d) converges uniformly to the leading harmonic vector on the fixed box, since the angles are bounded there and tau tends to zero. The covering radius of M(pi tau Z³) tends to zero. Choose a target from this transformed lattice converging to (a,0,k), for example by rounding the inverse transformed coordinates. For large N the strict face signs persist after perturbation of the map and the target. Poincare-Miranda yields a point in the box where M(d) equals this target. Invertibility of M means the actual three differences belong to pi tau Z. The common rotation in Section 1 puts all four vertices on the actual union of tracks.

## 4. Uniform relative size

The normalized positive-root square has q²=(t+sqrt(t²-u²-v²))/2 >= t/2 > 1/2 everywhere on the box. Its normalized diameter is 2q, hence its physical diameter is R*q > R/sqrt(2). This bound uses only the annular normalization and not f. The required turn threshold depends on the finite-difference certificate margin, which may shrink to zero for profiles approaching an exceptional law.

The same argument even works on one incoming track alone: use relative lattice 2pi tau Z³ and rotate the first vertex by an angle in [0,2pi] to make its absolute field congruent to C modulo 2pi tau. The even-index finite-track membership proof applies to all vertices. Thus the paired-track and connector assumptions are unnecessary for this nonexceptional case, unlike the affine obstruction in PR82/101.

## 5. Exceptional cases and remaining hypotheses

If f on (1,4) is affine or shifted logarithmic, the PR85 finite-difference certificate degenerates. This is a classification of failure of this method, not of square-free tracks. For a globally affine law the tracks alone are indeed square-free by PR101, but the connector supplies a macroscopic square by PR102. The nonlinear connector sweep of PR105 covers both exceptional laws when f has the compatible positive derivative at the inner endpoint, in particular if f is C¹ with positive derivative on the original extended interval. A shifted logarithm on (1,4) has no pole at 1 or 4 by finite continuity there, and its right derivative at 1 is strictly positive. However, for a merely continuous increasing extension below 1, the connector's physical radial width need not have the first-order size assumed by PR105. The exceptional case with arbitrary left extension is not covered by this deduction. We do not claim every continuous law with an arbitrary connector.

The bound is relative to R and does not prevent collapse of R itself in shrinking regions of approximants. The exact single-field winding model is still restrictive; arbitrary winding regions and arbitrary Jordan curves remain unresolved. Supporting Lean additions verify the square-radius lower bound, harmonic identities and common lattice shift. The continuous rigidity, degree, and geometric membership proof remain paper-level and require independent review. No general conjecture solution, full Lean proof, or literature priority claim is made.
