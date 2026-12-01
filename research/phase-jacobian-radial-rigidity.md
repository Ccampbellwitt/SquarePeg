# Smooth closed-level phase rigidity from square-contact degeneracy

## 1. Statement and scope

Let U be a connected open planar annular region and f:U->R a C³ real function with nonvanishing gradient. Assume its image I is an open interval and every fiber f^(-1)(s), s in I, is a connected compact regular closed curve contained in U. In particular the fibers are smooth embedded circles topologically. Let J be the positive quarter-turn and consider the four-contact map
 F(c,v)=(f(c+v),f(c+Jv),f(c-v),f(c-Jv))
on the open parameter domain where all four vertices belong to U. A square is nondegenerate when v!=0.

**Rigidity theorem.** Suppose for every c in U the derivative of F at (c,v) is singular for all sufficiently small nonzero v (the threshold may depend on c). Then there is a strictly increasing scalar C³ reparametrization H on I such that
 H(f(z))=A|z-z0|²+B
on U, for constants z0 in the plane, A!=0, B real. Thus the phase is circular about one fixed center, up to a scalar reparametrization. Conversely such a radial phase has singular four-contact derivative at all nondegenerate squares in its domain. In particular a nonradial phase satisfying the closed-level hypotheses has invertible four-contact derivative at some nondegenerate square, and indeed at arbitrarily small squares about some center.

The theorem concerns a smooth phase field on a region, not a Jordan boundary itself. We have NOT extracted such a smooth phase from the winding concentration of PR124–125. Its consequences for exact square existence require the separate phase-level membership hypothesis in Section 6. No general Square Peg proof or literature priority is claimed.

## 2. Small-square contact coordinates

Identify the plane with C, write z=x+i*y, and use complex differential notation f_z=(f_x-i*f_y)/2, f_zz=(f_xx-f_yy-2*i*f_xy)/4. The gradient is nonzero, so f_z!=0. For the square vertices in order 0,1,2,3 define the invertible linear output transformation
 X=(f_0-f_2)/2, Y=(f_1-f_3)/2,
 M=(f_0+f_1+f_2+f_3)/4, Z=(f_0-f_1+f_2-f_3)/4.
Put w=X-iY and g=2*f_z=f_x-i*f_y. At v=0 the differential in v of w is multiplication by g, an invertible real linear map. Indeed X=Re(g*v)+O(|v|³) and Y=Re(g*i*v)+O(|v|³) by Taylor's theorem. The real inverse function theorem applied to (c,v)->(c,w) gives a C³ local coordinate change near every (c0,0); write v=V(c,w). In particular V(c,0)=0 and D_w V(c,0) is multiplication by 1/g(c).

In the new coordinates the rank of the four-contact map is full exactly when the two-by-two derivative in c of (M,Z) with w held fixed is invertible. Taylor expansion at w=0 gives
 M(c,w)=f(c)+O(|w|²),
 Z(c,w)=Re(K(c)*w²)/4+o(|w|²),
 K(c)=(f_xx-f_yy-2*i*f_xy)/(f_x-i*f_y)²=f_zz/(f_z)².
To check the factor, the original Z has quadratic term (v^T Hess(f) v-(Jv)^T Hess(f) Jv)/4, which is Re((f_xx-f_yy-2*i*f_xy)*v²)/4. Substitution of the linear term of V gives the displayed expression.

We require differentiated versions of these expansions and do not differentiate an unspecified little-o remainder. The composed M and Z are C³ in the joint real variables (c,w). Their zeroth and first w Taylor coefficients at w=0 are M=f(c), D_w M=0, Z=0, D_w Z=0; the quadratic Taylor coefficient of Z is the displayed C¹ function of c. For each center derivative, mixed partial commutation up to order three and ordinary second-order Taylor expansion of the C² center derivative as a function of w give
 D_c M=Df(c)+O(|w|²),
 D_c Z=(1/4)*D_c Re(K(c)*w²)+o(|w|²)
at fixed c. The O and little-o are in the finite-dimensional derivative norm. These statements use exactly the assumed C³ regularity and no fourth derivative.

## 3. Degeneracy forces a normalized Hessian constant along each level

Fix c and let n=grad f/|grad f|, T=J n. At c these are an orthonormal pair. For each fixed complex number w0!=0 substitute w=s*w0 with real s down to zero. It represents nonzero radius vectors for s!=0 small by the coordinate diffeomorphism. The determinant of the two center derivative rows in the (n,T) basis is
 det D_c(M,Z)=
 (|grad f|/4)*s²*Re((D_T K)*w0²)+o(s²).
Indeed D_n M=|grad f|+O(s²), D_T M=O(s²), and both center derivatives of Z are O(s²). If every small square at this center is singular, divide the zero determinant by s² and pass to the limit. Using w0=1 and w0=1+i detects the two real components of D_T K and gives D_T K=0.

Since every regular level is connected and admits an arclength parametrization, K is constant on each level. Conversely if D_T K is nonzero at any center, choose w0 with Re((D_T K)*w0²)!=0; the leading coefficient then yields invertible derivative for all sufficiently small positive s. This is also a local nondegeneracy test without compact level assumptions.

## 4. Closed levels force the constant to be real

Write m=|grad f|>0 and n=(cos alpha,sin alpha) locally. Let Hessian components in the basis (n,T) be H_nn,H_TT,H_nT. Rotating the traceless Hessian and gradient in the complex expression for K yields
 K=(H_nn-H_TT-2*i*H_nT)/m².
For example in the basis aligned with n the gradient has components (m,0); the numerator in the original coordinate frame is multiplied by exp(-2*i*alpha) and the denominator by the same factor, proving the expression. Also D_T m=H_nT by differentiating m²=grad f dot grad f. Hence
 D_T(1/m)=-H_nT/m²=Im(K)/2.
Traverse one compact closed regular level in the direction T with unit speed. T is a continuous unit tangent field, and the traversal returns to the starting point after the positive finite arclength L of the smooth embedded level. Since K is constant on the level, integration gives
 0=(Im K)*L/2,
so Im K=0 on that level. This works for every level by hypothesis. The compactness and closedness assumptions are crucial: on open level arcs, the constant imaginary part may be nonzero.

Since K is C¹ and constant on each connected fiber, there is a real C¹ function k:I->R with K=k composed with f. The smoothness follows locally by choosing a C³ section of the submersion f through any point of the fiber via the implicit function theorem; the definitions agree on overlaps by fiber connectedness. Thus
 f_zz=k(f)*(f_z)².

## 5. Scalar reparametrization and radial classification

Fix s0 in I and define
 H'(s)=exp(-integral_(s0)^s k(t) dt),  H(s)=integral_(s0)^s H'(t) dt.
This is C³ on I, H'>0, and H''=-k*H'. Set u=H composed with f. By the chain rule u_zz=H''(f)*(f_z)²+H'(f)*f_zz=0. Because u is real, this says u_xx=u_yy and u_xy=0. Since u is C³, equality of mixed third derivatives gives
 D_y u_xx=D_x u_xy=0, D_x u_yy=D_y u_xy=0.
Using u_xx=u_yy, both derivatives of the common diagonal second derivative vanish. It is constant on connected U. Thus Hess u is a constant scalar times the identity. Subtracting its quadratic polynomial and integrating the remaining constant gradient over connected U gives
 u(x,y)=A(x²+y²)+Bx+Cy+D
for constants A,B,C,D. Its gradient is nonzero because H'>0 and grad f!=0. If A=0, u is nonconstant affine and any level curve of f lies in a straight line, impossible for a nonempty compact regular closed curve (a one-dimensional embedded submanifold without boundary of a line is locally open in that line and cannot be nonempty compact). So A!=0. Completing the square yields u=A|z-z0|²+B0, with fixed z0=(-B/(2A),-C/(2A)) and B0=D-(B²+C²)/(4A). This proves the asserted radial classification.

Conversely if f=h(|z-z0|²) on U, for a square with all vertices in U, rotate its center about z0 and its radius vector by the same sufficiently small angle. The vertices remain in U by openness, and all four contacts remain unchanged. The tangent to this parameter rotation is (J(c-z0),Jv), which is nonzero when v!=0. It lies in the kernel of the derivative of F. Thus every nondegenerate square-contact derivative is singular. No rotational invariance of the domain U as a whole is required for this infinitesimal argument.

## 6. Consequence for fine continuous phase lattices

If f is not circular under the stated smooth closed-level hypotheses, choose a nondegenerate square (c*,v*) where F has invertible derivative. Write its four contact values as s_j*. By the inverse function theorem there is a closed output cube K=product_j [s_j*-d,s_j*+d], d>0, on which a continuous local inverse P of F is defined. Shrink d so the inverse squares have disjoint compact vertex neighborhoods contained in U and side length bounded below by half the reference side.

Consider any candidate set T with continuous phase fields Psi_j defined on these four compact vertex regions. Assume |Psi_j-f|<=d/4 there and the exact implication
 Psi_j(z) in b+h*Z => z in T
on the respective regions, with a common lattice of spacing 0<h<=d/2. (Different offsets for each region also work.) Choose for each j a lattice point ell_j nearest s_j*, with error <=h/2<=d/4. The continuous transformed map on K has components Psi_j(vertex_j(P(s)))-ell_j. Each has strict negative and positive signs on its two corresponding faces by the error budget. Poincare–Miranda gives a zero. All four vertices are then in T and the square is nondegenerate, with the stipulated side bound.

In particular for a sequence of fine continuous phase lattices whose fields converge locally uniformly to a smooth nonradial f as above, with exact level membership, all sufficiently fine candidates contain a square. This generalizes PR128's noncircular quadratic example. It does not follow from mere Hausdorff density, or just high winding of a curve. The field may describe disconnected candidate tracks, in which case the exact level membership on all four regions is still essential. Circular phases can also have nonsingular contact maps after adding a pitch-dependent angular perturbation; the theorem classifies the unperturbed smooth phase, not every perturbation or every possible exact-square mechanism. Earlier radial and connector arguments remain separate.

## 7. Verification and remaining gap

The result provides an exhaustion within a specific smooth closed-level phase-field class: either the limiting phase is circular up to reparametrization, or the four-contact local inverse and lattice degree can force squares on sufficiently fine exact phase levels. It does NOT show that every arbitrary paired winding region admits such a phase field, a nondegenerate smooth limit, or exact lattice-level membership on the required vertex neighborhoods. The possibility of wildly singular or nonfoliating winding geometries is not excluded. Nor does the radial classification alone finish even the circular case without additional exact membership and connector or radial-law hypotheses. Consequently the general Square Peg Conjecture remains unresolved.

Lean additions in ArcDistortion.lean verify the scalar traceless-Hessian chain-rule cancellation, two-component detection, the closed-level scalar implication, completion of the square and strict lattice-face inequalities. The differentiated Taylor expansion, inverse function theorem, level-set integration, scalar ODE, classification and Poincare–Miranda application are paper-level and require independent review. No complete formal proof or literature-priority claim is made.
