# Anisotropic winding tracks and an exact-square local degree

## 1. Statement and scope

Fix positive distinct real numbers lambda,mu and 0<q_min<q_max. For a positive integer N let tau=(q_max-q_min)/(2*pi*N). Consider the single finite embedded track
 T_N={ A(sqrt(q_max-tau*theta)*(cos theta,sin theta)): 0<=theta<=2*pi*N },
where A=diag(lambda^(-1/2),mu^(-1/2)). For every sufficiently large N, T_N contains an exact nondegenerate Euclidean square. For any fixed q_* strictly between q_min and q_max, one may find such squares whose centers converge to zero and whose side lengths converge to 2*sqrt(q_*/(lambda+mu)). The threshold depends on lambda,mu and the chosen radial interval and reference value. It is not asserted to be uniform as lambda-mu tends to zero.

This is a paper-level result for an explicit noncircular affine deformation of an affine squared-radius spiral. The track is embedded since the underlying polar radius is strictly decreasing. Unlike earlier circular affine tracks, the single anisotropic track is sufficient: no connector or second track is required. This does not assert that general high-winding arcs are approximated by elliptic tracks, or that arbitrary affine images of square-free sets contain squares. Euclidean squares are not preserved under general affine transformations.

## 2. Exact finite-track membership

Write Q(z)=lambda*z_x²+mu*z_y²=|A^(-1)z|². On any sufficiently small open neighborhood avoiding zero choose a continuous local argument phi(z)=arg(A^(-1)z). If q_min<Q(z)<q_max, then
 z belongs to T_N iff Q(z)+tau*phi(z) belongs to q_max+2*pi*tau*Z.
For the forward implication use the actual track parameter theta and phi congruent to theta modulo 2*pi. For the converse let theta=(q_max-Q(z))/tau, which lies strictly between 0 and 2*pi*N. The displayed lattice condition makes theta congruent to phi modulo 2*pi, so the finite track at theta has precisely the point z. The argument branches may be chosen independently on disjoint neighborhoods of the four prospective vertices, since adding an integer multiple of 2*pi does not change membership.

## 3. The four-dimensional quadratic contact map

Use center coordinates c=(x,y) and a radius vector v=(a,b). Set J(a,b)=(-b,a). The four cyclic square vertices are
 z_0=c+v, z_1=c+Jv, z_2=c-v, z_3=c-Jv.
When v is nonzero they form an exact square of side sqrt(2)*|v|. Let F_0(c,v)=(Q(z_0),Q(z_1),Q(z_2),Q(z_3)). Apply the invertible linear contact transform with components
 X=(F_0[0]-F_0[2])/2,
 Y=(F_0[1]-F_0[3])/2,
 M=(F_0[0]+F_0[1]+F_0[2]+F_0[3])/4,
 Z=(F_0[0]-F_0[1]+F_0[2]-F_0[3])/4.
Direct expansion gives
 X=2*(lambda*x*a+mu*y*b),
 Y=2*(-lambda*x*b+mu*y*a),
 M=Q(c)+(lambda+mu)*(a²+b²)/2,
 Z=(lambda-mu)*(a²-b²)/2.
The transform is invertible since the opposite differences together with the mean and alternating contrast determine all four entries.

Choose t=sqrt(q_*/(lambda+mu))>0 and reference parameters (x,y,a,b)=(0,0,t,t). All four quadratic values equal q_*; all vertices are nonzero and distinct. The derivative of the transformed map, with rows (X,Y,M,Z) and columns (x,y,a,b), is block diagonal there. Its center block is
 [2*lambda*t, 2*mu*t; -2*lambda*t, 2*mu*t],
with determinant 8*lambda*mu*t². Its radius-vector block is
 [(lambda+mu)*t, (lambda+mu)*t; (lambda-mu)*t, -(lambda-mu)*t],
with determinant -2*(lambda+mu)*(lambda-mu)*t². Both are nonzero. Thus F_0 has invertible derivative.

This identifies the precise circular degeneracy: when lambda=mu, Z is identically zero for every square in these coordinates. The fourth independent contact cannot be obtained by this quadratic inverse. Anisotropy supplies that missing direction, while X,Y determine the center and M controls the scale.

## 4. Exact finite-track squares

Choose small disjoint neighborhoods of the four reference vertices with Q values strictly in (q_min,q_max), and local smooth argument branches phi_j there. Restrict (c,v) to a sufficiently small neighborhood of the reference parameters so every z_j is in its designated neighborhood and v is nonzero.

Define the smooth parameter-dependent map
 F_tau(c,v)=(Q(z_j)+tau*phi_j(z_j))_(j=0)^3.
At tau=0 the derivative is the invertible derivative just computed. The inverse function theorem with parameter tau gives a continuous solution (c(tau,L),v(tau,L)) for targets L near (q_*,q_*,q_*,q_*), tau near zero, with limit the reference parameters as tau->0 and L->F_0(reference).

For each N choose a lattice value L_N in q_max+2*pi*tau*Z nearest q_*. Its distance from q_* is at most pi*tau and tends to zero. Take target (L_N,L_N,L_N,L_N). For sufficiently large N the local inverse supplies a solution with every vertex in its chosen neighborhood. Section 2 proves all four vertices belong to the actual finite single track, rather than an infinite extension or a limiting annulus. Their side length tends to sqrt(2)*|(t,t)|=2*t. This proves the theorem.

Choosing all four target coordinates equal is convenient but not necessary; any four nearby lattice values work. Although the lifted phase equations use local argument branches, the membership test is invariant under branch changes.

## 5. A robust continuous phase-field version

The same independent contact directions admit a quantitative-in-principle stability certificate that does not require differentiating the perturbed phase. Shrink the inverse neighborhood of F_0 so there is a closed output cube
 K=[q_*-d,q_*+d]^4
of some fixed d>0 in its image, with continuous inverse P on K. Choose it small enough that every square P(s) has its four vertices in the designated disjoint open neighborhoods, Q values in (q_min,q_max), and side length at least t. Compactness permits all the vertex images of K to be contained in smaller compact neighborhoods within those open neighborhoods.

Suppose a closed or nonclosed candidate set T has, on those four compact vertex regions, continuous scalar fields Psi_j with the following exact membership property: whenever Psi_j(z) belongs to a common arithmetic lattice L_0+h*Z, z belongs to T. Suppose further that
 sup |Psi_j(z)-Q(z)| <= d/4
on the respective regions, with 0<h<=d/2. Choose a lattice value ell nearest q_*, with |ell-q_*|<=h/2<=d/4. The continuous map
 s -> (Psi_j(z_j(P(s)))-ell)_(j=0)^3
on K has negative jth coordinate on the lower j-face and positive jth coordinate on the upper j-face, because Q(z_j(P(s)))=s_j exactly and the combined perturbation and lattice-target shift are at most d/2. Poincare–Miranda (or Brouwer's fixed point theorem applied to the coordinatewise clipped displacement map) gives a zero. At that zero all four exact square vertices lie in T, with side at least t.

The tolerance d depends on the noncircular quadratic form and reference geometry but not on the lattice spacing h. In particular it is not necessary that the perturbation of the phase field be o(h), as long as the field remains continuous, uniformly close to Q on the fixed regions, and its exact lattice levels belong to the candidate set. This conclusion is NOT a statement that arbitrary Hausdorff-close point sets contain squares: the continuous phase-field membership property is essential.

For example, suppose T_N is transported by a plane homeomorphism H sufficiently close to the identity in inverse position on the four compact vertex regions. The perturbed fields Psi_j(z)=Q(H^(-1)z)+tau*phi_j(H^(-1)z) are well defined there if the inverse points remain in the original local argument neighborhoods and within the strict quadratic radial range. A sufficiently small uniform inverse displacement, followed by sufficiently small tau, ensures the d/4 bound by uniform continuity and boundedness of the local phase branches on compact subneighborhoods. Then the membership implication follows from Section 2 and the transported track contains an exact square. This is a stability result for local positional perturbations that retain a continuous phase, not a uniform claim for arbitrary wild winding tracks.

## 6. What this does and does not resolve

The theorem shows that circular affine track counterexamples are not stable under a fixed noncircular linear deformation when the winding pitch tends to zero. The noncircular case has four independent quadratic contacts, rather than the circular three-dimensional degeneracy. It offers a further possible geometric certificate for PR124–125's paired-winding arcs if one could extract local continuous phase fields approximating a noncircular positive quadratic form with exact lattice-level membership.

Neither large winding numbers nor alternating contacts on four rays have been shown to supply these fields. General concentrating arcs may have highly nonelliptic radial profiles, and their phase cannot simply be declared to be the polar angle. We have not established a dichotomy that every concentrating geometry either has noncircular quadratic phase control or satisfies one of the earlier connector/contrast criteria. The general noncollapse and square-peg conjectures remain unresolved.

Supporting Lean declarations in BoundedTurning.lean verify the polynomial contact identities, the two determinant formulas, and nonvanishing of their product under the stated inequalities. The inverse function theorem application, finite-track membership, phase-field stability and Poincare–Miranda argument remain paper-level and require independent review. No literature priority or complete formal proof is claimed.
