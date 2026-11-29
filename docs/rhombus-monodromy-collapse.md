# Rhombus monodromy and collapse — research after PR 29

Status: mathematical derivations and conditional arguments, not a proof of the general Jordan-curve conjecture. Only elementary algebra in the companion Lean module is submitted for machine checking. The topology below is not formalized.

## 1. Affine stability
For J the positive quarter-turn, use G=(p2-p1-J(p1-p0), p3-p0-J(p1-p0)). For affine edge parameters its matrix A has block rows (Jv0,-(I+J)v1,v2,0) and ((J-I)v0,-Jv1,0,v3).
Writing [u,v] for determinant, eliminate the last two variables by crossing with v2,v3. The resulting B has rows ([v2,Jv0],-[v2,(I+J)v1]) and ([v3,(J-I)v0],-[v3,Jv1]); det A=-det B. For unit tangents the determinant D is
cos(theta0-theta2) cos(theta1-theta3) - (sin(theta1-theta2)+cos(theta1-theta2))(cos(theta0-theta3)-sin(theta0-theta3)).
It is analytic and not identically zero (angles 0,0,0,pi/2 give -1). Nonsingular orientations are open dense. Unit-column-scaled A has squared Frobenius norm 8; AM-GM on the largest three singular values gives sigma_min(A) >= (3/8)^(3/2) min(length_i) |D|. For interior parameter margin m, the sufficient vertex error bound is m sigma_min(A)/(2(2+sqrt(2))).
Density alone cannot beat perturbation cost. If A is singular and Ahat invertible, sigma_min(Ahat)<=||Ahat-A||_2. On a centered box of radius h choose k in ker A with ||k||_infty=h. Then Ahat^(-1)(Ahat-A)k=k, so the strict preconditioned transfer bound fails on that box.
A nonzero local Brouwer degree on a collision-free bounded domain with boundary margin eta survives perturbations of G smaller than eta, including singular clusters. This is conditional on nonzero degree.

## 2. Cyclic cancellation and symmetry limitation
Cyclic relabeling sends G=(U,V) to (-JU+V,-(I+J)U+V). The target transformation is complex-linear of complex determinant 1, hence real orientation preserving. The four-parameter cyclic permutation reverses orientation. Ordinary signed degree on an invariant truncated domain is therefore zero whenever defined.
For cyclic gaps g_i>=0 summing to 1 and starting parameter t modulo 1, let mu=t+(3g1+2g2+g3)/4. Cyclic relabeling advances mu by 1/4. The map exp(4 pi i mu) is nonvanishing and changes sign, showing that sign equivariance alone cannot force zeros.

## 3. Collision geometry
Use M=p0+p2-p1-p3, E=|p0-p2|^2-|p1-p3|^2, P=(p0-p2) dot (p1-p3). All three change sign under cyclic relabeling. At adjacent collision (0,0,a,b), |M|^2+2P=|a|^2+|b|^2. After diameter normalization this is >=1/2, sharp for a=-b of length 1/2. Alternating faces have the opposite sign of P. Triple collision (0,0,0,v) gives (-v,-|v|^2,0); cyclic shifts supply the other patterns. Two pairs (0,0,v,v) give (0,0,|v|^2), and a cyclic shift negates this.
The regions R± defined by |M|^2±2P>=1/2 are contractible; their intersection retracts onto |M|=1/sqrt(2), E=P=0. Their union retracts onto S^2: remove E and radially retract the exterior of |M|^2+2|P|<1/2. These are target-space facts, not a proof of a nontrivial domain boundary degree.
The chord direction gamma(t+h)-gamma(t), normalized, has winding ±1 for an oriented Jordan curve, by homotopy in h and Jordan isotopy (standard planar topology). A proposed suspension of chord loops in the target does not establish a bounding sphere in the domain.

## 4. Rhombus reduction and monodromy
K=(M_x,M_y,P). On distinct cyclic configurations K=0 means rhombus. In the full labeled space opposite collisions may yield degenerate rhombi; on the closed cyclic gap simplex an opposite collision implies an adjacent collision, and the adjacent identity excludes K=0 except total collapse. Normalized adjacent residual max(|M|,|P|) >= sqrt(3/2)-1.
For a genuine rhombus define Q=(a^2-b^2)/(a^2+b^2) for diagonal lengths a,b. Q changes sign under cyclic shift and vanishes exactly at squares. A connected subset containing x and its odd cyclic shift therefore contains a square. In particular a nonempty connected invariant subset suffices.
On the free cyclic quotient, Psi=exp(8 pi i mu). A loop lifting to endpoints related by sigma^k has winding 4n+k. Odd winding forces a square. If no square exists, choosing the longer diagonal gives a continuous section of the intermediate double cover, equivalently a continuous square root of Psi on the rhombus locus. Thus nonzero induced H1 with mod-2 coefficients suffices.
Ellipse example: centered perpendicular radial diagonals give Q=(A^2-B^2)/(A^2+B^2) cos(2 theta); a quarter-turn exchanges labels.

## 5. Relative Euler obstruction (conditional)
The cyclic quotient Y of S^1 times the open gap simplex retracts equivariantly onto equal gaps, hence Y has homotopy type S^1. The rank-three rhombus bundle V is three copies of the sign line lambda; absolute w3 vanishes. The full square bundle is V plus lambda, with absolute w4 zero.
For gaps >=epsilon>0, epsilon<1/4, the compact quotient Y_epsilon is a 3-ball bundle over a circle. Mod-2 Poincare-Lefschetz duality gives H^3(Y_epsilon,boundary)=Z2. If K is nonzero on the boundary, its relative Euler class e3 is defined. Odd fiber degree of normalized K on a fiber boundary S^2 implies e3 is nonzero. Cup product with w1(lambda) gives a nonzero relative degree-four class (evaluate on the fundamental class via duality). This is the relative Euler class of (K,E) with boundary homotopy (K,sE), so forces a square even for continuous sections. For transverse K, the zero locus represents PD(e3) and has an odd-winding component.
For the standard circle the unique fiber zero is equal gaps. At the reference square angular variations h_i with sum zero give dM=(h1-h3,h0-h2), dP=2(h0+h2-h1-h3); kernel zero, so fiber degree odd. Transport to an arbitrary curve requires boundary control not yet proved. A compact family of injective parametrizations has a uniform positive chord separation for parameter distance >=delta by compactness.

## 6. Collapse localization and relative paths
For eta<1/2 the four gap neighborhoods g_i>1-eta are disjoint. The quotient N of their union times S^1 has a unique representative in a chosen corner, giving canonical labeling. Every loop in N has Psi winding divisible by four. Thus H1(N;F2)->H1(Y;F2) is zero, and connectedness plus the exact sequence gives H1(Y;F2) ~= H1(Y,N;F2).
An odd loop must leave N. With eta=1/4 it reaches a configuration with all gaps <=3/4 and pairwise maximum circular separation >=1/8 (otherwise all points lie in an arc shorter than 1/4). Hence some rhombus has diameter >=m_gamma(1/8)>0. This does NOT bound the square size.
For a relative rhombus path between points in N, lift starting at the canonical labeling. If the final lift differs from canonical by sigma^k, a square is forced when (-1)^k Q_c(start) Q_c(end)<0, or either endpoint is zero. Both signs of Q_c are possible on local simple polygonal arcs (take vertices (0,-a),(b,0),(0,a),(-b,0)). Thus odd relative winding alone does not force a square. Under no-square hypothesis, endpoint signs must satisfy s(end)=(-1)^k s(start). An inconsistent signed graph of such paths would suffice; existence not proved.
If gamma_n converge uniformly to an injective gamma and nonempty compact connected cyclic-invariant rhombus families L_n have uniform parameter separation D>=delta>0, Hausdorff subsequence compactness yields a connected invariant limit with K=0 and D>=delta. Adjacent collision exclusion gives distinct vertices. Sign reversal forces a square. This is conditional; uniform noncollapse of the whole family is not established.

## 7. Open obligations
- Construct or preserve an actual nonzero relative Euler class for arbitrary Jordan curves, not merely the ambient relative homology group.
- Control zero-set cobordism near collapse; relative arcs can carry odd winding with opposite canonical endpoint signs and no sign crossing.
- Establish a surviving invariant connected rhombus family or an alternative obstruction that forces an exact noncollapsed square.
- Formalize topology and compactness arguments in Lean separately from the elementary lemmas.
- No claim of novelty relative to the literature, and no claim of a solution to the general conjecture.
