# Two-sided contact transport and seam parity

## Local exact sign law

In a chart with globally e-Lipschitz graph extensions f>g at the base points, e<1, let L(a) solve L=f(a)-g(a+f(a+L)-f(a)) and K(d) solve K=f(d)-g(d+f(d)-f(d-K)). The backward operator is the forward operator for the reflected graph functions f(-x),g(-x), so both contract with constant e². Existence and uniqueness follow from the contraction principle (or the real-line fixed-point result in ContactConstruction). Positivity holds wherever f>g. Put F(a)=a+L(a), B(d)=d-K(d). At d=F(a), the defect D(a) equals the backward operator evaluated at L(a), minus L(a).

For any contraction T with constant c<1 and fixed point k, (1-c)|l-k| <= |T(l)-l| <= (1+c)|l-k| and the sign of T(l)-l equals the sign of k-l. The triangle inequality proves the bounds, and the sign follows by comparing T(l) to k. Hence sign D(a)=sign(K(F(a))-L(a))=sign(a-B(F(a))). With chart confinement, D=0 iff the forward and backward contacts determine the same square.

The existing contact parameter stability estimate yields |L(a)-L(b)| <= [2e/(1-e)]|a-b|. For e<1/3 the coefficient is strictly less than one. Thus F is strictly increasing and, using reflection, B is strictly increasing. For global Lipschitz extensions the maps are also continuous and onto R: the displacement bound gives growth to opposite infinities. They are homeomorphisms of R. These global extensions are a convenience for the local calculation, not claims about a closed curve. All applications to square configurations still require positive contact widths and chart confinement.

## Reflection transition

Reflect the horizontal axis, using f'(x)=f(-x), g'(x)=g(-x). The corresponding endpoint maps are F'(x)=-B(-x), B'(x)=-F(-x). Match the reflected cutoff to the original forward endpoint: a'=-F(a). Then
a'-B'(F'(a'))=F(B(F(a)))-F(a).
By strict monotonicity of F this has the opposite sign to a-B(F(a)), including preservation of zero. This is an exact sign transition law under horizontal reflection with matched cutoffs; it does not cover arbitrary changes of projection direction or arbitrary seams. The two cutoff configurations need not coincide when D is nonzero; the relation is between the forward-backward correspondences.

## Finite-chain parity law

For a finite chain of local scalar reductions on compact intervals with nonzero endpoints, let L_i,R_i in ZMod 2 encode signs at left and right endpoints (positive=0, negative=1). The local index is L_i+R_i by one-dimensional degree. If adjacent charts admit a matching of cuts with L_(i+1)=R_i+T_i, then
  sum_{i=0}^{n-1}(L_i+R_i)=L_0+L_n+sum_{i=0}^{n-1}T_i.
For a cyclic chain with matching initial and terminal sign bits the sum is exactly the seam reversal parity. In particular a closed chain cancels if the total transition parity is even. This is a conditional parity law, not a construction of such a chain on a Jordan curve. Additivity of the full configuration index also requires a cover/excision statement and no double-counted zeros.

Even if every finite chain has zero index, passage to accumulating chains still requires a fixed-scale tail estimate or separate localization of all accumulation zeros. The scalar example in the accumulation-index note demonstrates the need for this extra condition.

## Status and next target

The Lean additions prove the reflected contraction bound, exact sign comparison, forward strict monotonicity for e<1/3, reflection order law and parity telescoping. They do not formalize the degree theorem or the existence of global chart chains.

The next geometric challenge is to establish a matching rule across rotations and exchanges of branches and prove that actual small-square configurations near the singular locus admit a finite decomposition with even net transition parity at a uniform positive cutoff. Jordan closedness alone has not been shown to imply this; the parabolic-strip example already rules out local flatness as a sufficient hypothesis. No solution of the general conjecture is claimed.
