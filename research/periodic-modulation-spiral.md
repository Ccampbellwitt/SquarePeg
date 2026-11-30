# Periodic modulation: an angular-envelope obstruction with square existence

## 1. Counterexample to the proposed envelope implication

For theta>=1 let A(theta)=3+cos(2 theta)+(1/4)sin(4 theta), and gamma(theta)=sqrt(A(theta)/theta) exp(i theta). A is positive, smooth, 2pi-periodic, and 7/4<=A<=17/4. The curve tends to zero. It is embedded: equal nonzero points require angles equal modulo 2pi and equal radii; periodicity then gives equal numerators, and positivity forces equal angular parameters. Extending by its limit zero gives an embedded compact arc (use a compactification of [1,infinity)). The polar swept area diverges since (1/2) integral_1^infinity A(theta)/theta dtheta diverges.

For each positive integer k set s_k=1/(pi*k). At theta_h=4*pi*k the squared radius is 4/(4*pi*k)=s_k. At theta=2*pi*k the squared radius is 2*s_k, whereas at theta=2*pi*k+pi/2 it is 2/(2*pi*k+pi/2)<s_k. The intermediate value theorem gives theta_l between those last two angles at squared radius exactly s_k. Thus theta_h/theta_l->2. Both visits approach the terminal point. No reference law psi(s) can satisfy theta=psi(s)+o(psi(s)) along the whole approaching arc, because at these two equal radii their angle ratio would then tend to one. In particular the sufficient hypothesis in PR90 is not forced by embeddedness, positive winding, and divergent swept area. This example is not a square-free arc, as the next section proves.

## 2. General rank criterion for periodic amplitude

For any positive C^1 2pi-periodic amplitude A, consider gamma(theta)=sqrt(A(theta)/theta) exp(i theta), theta>=1. Use normalized squared-radius coordinates t,u,v near (1,0,0):
 q²=(t+sqrt(t²-u²-v²))/2, q>0,
 C=(u/(2q),v/(2q)), W_j=C+q*i^j.
The W_j form a counterclockwise square, with squared radii s_j=t+u,t+v,t-u,t-v. Let beta_j be continuous local arguments of W_j near their respective quadrant directions. Add the independent rotation phi, so physical vertices are sqrt(e)*exp(i phi)*W_j. Set alpha_j=phi+beta_j.

For a physical vertex to belong to the spiral, the exact condition is
 A(alpha_j)/(e*s_j)-alpha_j in 2pi Z,
 with A(alpha_j)/(e*s_j)>=1.
Indeed the angle on the arc must be theta=A(alpha_j)/(e*s_j); the congruence ensures that A(theta)=A(alpha_j) and the direction matches. The lower bound holds uniformly on any fixed compact model box for sufficiently small e>0.

Define the leading four-variable map D_j(t,u,v,phi)=A(alpha_j)/s_j. The exact normalized congruence map is H_e=D-e*alpha and its target lattice is (2pi*e) Z^4. If D has an invertible derivative at any admissible parameter point, the inverse function theorem gives a local inverse on a ball around its image. There H_e composed with the inverse converges uniformly to the identity. Select a lattice point nearest the ball center; its Euclidean distance from the center is at most 2pi*e. For all sufficiently small e the continuous map y -> k_e+y-H_e(D^(-1)(y)) takes the closed ball into itself by uniform convergence and the shrinking lattice mesh. Brouwer supplies a fixed point, yielding all four exact congruences. The resulting square has diameter 2q sqrt(e), positive and comparable to sqrt(e). These are exact squares on the fixed original spiral, not limiting approximate squares.

## 3. Rank check for the explicit envelope counterexample

At (t,u,v,phi)=(1,0,0,0), q=1,C=0. The first variations of beta_j in the u,v directions are respectively (0,1/2),(-1/2,0),(0,-1/2),(1/2,0); beta_j has zero t derivative there. This follows by differentiating the argument of W_j: d arg W=Im(dW/W). Rotation adds one to each phi derivative. For the specified A, its samples at the four quadrant angles are (4,2,4,2) and its derivatives there are all 1. The derivative matrix in column order (t,u,v,phi) is therefore
 [-4,-4, 1/2,1]
 [-2,-1/2,-2,1]
 [-4,4,-1/2,1]
 [-2,1/2,2,1].
Its kernel is trivial: adding the opposite row equations gives -8t+2phi=0 and -4t+2phi=0, so t=phi=0; subtracting the opposite equations gives two independent equations for u,v (the determinant of their 2x2 block is nonzero). The general rank criterion applies. Hence the explicit embedded divergent-area spiral that defeats the common radial reference hypothesis nevertheless has exact squares at arbitrarily small positive scales.

## 4. Scope and next step

This is a paper-level proof for a specific nonmonotone radial spiral and a conditional rank criterion for periodic modulation. It does not prove rank for every positive periodic A. For constant A the leading four-dimensional rank fails because of rotational symmetry, but the earlier three-dimensional argument applies. No general theorem for all embedded winding arcs follows. Winding concentration on shrinking approximants still does not guarantee a fixed spiral or the modulation structure. The important negative conclusion is that a single relative radial-angle envelope cannot follow from the previously listed basic geometric hypotheses. A possible alternative is to model phase-dependent radial laws or use robust degree on ordered crossings with no such reference at all.

The Lean additions verify the explicit Jacobian kernel, amplitude inequalities and radial ordering arithmetic. The geometric parameterization, trigonometric derivatives, intermediate value argument, and inverse-function/Brouwer lattice construction remain paper-level and require independent review. No priority claim or general Jordan square proof is made.
