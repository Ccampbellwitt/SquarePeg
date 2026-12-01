# Connector phase-cell obstruction and a two-contact continuation certificate

## 1. Scope

This paper-level result retains an actual connecting arc in the exact phase-level construction of PR130. It complements the fixed-width radial connector certificate of PR127 and the explicit one-pitch thin-coil recovery of PR131. We do not assume a differentiable winding law, a smooth phase limit, a unique continuous branch of two-contact solutions, or a radial sweep comparable to the entire winding band's width.

The theorem gives a new conditional existence certificate and a necessary phase-cell drop if a connector construction is square-free. The required continuous phase fields and connector endpoint relations have NOT been extracted from every arbitrary paired winding region. No general Square Peg proof or literature priority is claimed.

## 2. Abstract anchored contact box

Let B=[-d,d]^2 x [0,1], d>0, with coordinates (x,y,t). Assume there is a continuous family of nondegenerate geometric squares, with cyclic vertices P(t), Q(x,y,t), O(x,y,t), S(x,y,t), where O is opposite P. The anchor P(t) is on the actual original curve throughout. The order of Q and S may be reversed if desired; the opposite vertex is unchanged.

Let Psi_Q,Psi_S,Psi_O be continuous real functions on B with the following exact implication for each corresponding vertex: if its phase belongs to Lambda=b+h Z, h>0, then the vertex belongs to the actual curve. The phases can be evaluations of continuous fields on physical neighborhoods, or continuous lifted phases of the moving vertices. Only this exact membership implication is required. No interpolation or approximation of the curve can substitute for it. Let a(t)=Psi_P(t) be any continuous real anchor phase. The anchor already belongs to the curve, so a need not itself belong to Lambda except where explicitly assumed.

Choose q_*,s_* in Lambda and define the two adjacent-contact residuals
 g1=Psi_Q-q_*,   g2=Psi_S-s_*.
Assume g1<0 on x=-d and g1>0 on x=d, and g2<0 on y=-d and g2>0 on y=d, uniformly in the other coordinates. Put
 Z={g1=g2=0} in B,  Z_t=Z intersect {time=t}.
These are compact (each slice is compact), and Z_t is nonempty for every t by the two-dimensional Poincare–Miranda theorem. Define
 C=Psi_Q+Psi_S-Psi_O,  Delta=C-a(t).
Whenever a point of Z has C in Lambda, all three nonanchor vertices are on the curve: Psi_Q=q_*, Psi_S=s_*, and Psi_O=q_*+s_*-C is in Lambda because the common lattice offset cancels correctly. Thus it supplies an exact nondegenerate square. This is the only use of the lattice arithmetic.

## 3. Endpoint-only signs suffice

A useful elementary degree lemma is the following. In the setting of Section 2, let H be any continuous real function on B with H<0 on Z_0 and H>0 on Z_1. There is a point in Z at which H=0. To see this, write G=|g1|+|g2|. There exists epsilon>0 such that H<0 on the lower time face wherever G<=epsilon and H>0 on the upper time face wherever G<=epsilon. Otherwise compactness would give a sequence on one of those closed faces with G tending to zero and the wrong weak sign of H, converging along a subsequence to a contradiction on Z_0 or Z_1.

Choose K>sup_B |H|/epsilon and put
 H_tilde=H+K*(2*t-1)*G.
On the lower time face H_tilde<0: for G<=epsilon this follows from H<0 and the nonpositive correction, and for G>epsilon it follows from the choice of K. The upper time face has the strict opposite sign. The first two residuals retain their original face signs. Apply the three-dimensional Poincare–Miranda theorem to (g1,g2,H_tilde). At its zero, G=0, so H=H_tilde=0. This proves the lemma. The theorem follows, for instance, from Brouwer's fixed point theorem by the coordinatewise clipping argument on the box. In particular no continuous selection of solutions of the first two contact equations is assumed; even disconnected zero sets cause no problem.

Apply the lemma when a(0)=b+j*h and a(1)=a(0)+h for an integer j, an upward one-cell connector sweep. For any integer k, suppose
 Delta<(k+1)*h on Z_0, and Delta>k*h on Z_1.                  (1)
These are one-sided endpoint conditions. In particular they hold if both endpoint defect sets are strictly contained in the same open cell (k*h,(k+1)*h). Set ell=a(0)+(k+1)*h in Lambda and H=C-ell. On Z_0 one has H=Delta-(k+1)*h<0, and on Z_1 H=Delta-k*h>0. The degree lemma gives C=ell on Z, hence an exact square. Nothing is required of Delta in the interior of the time interval, or on endpoint points outside the two-contact zero sets. Reversing the anchor parameter handles downward sweeps.

## 4. A forced shared-cell obstruction in the absence of a square

Suppose now that the union of the actual curve pieces in Section 2 has no square among the prescribed family. Then C never belongs to Lambda on Z. Since Z is compact and C continuous, C(Z) is bounded and stays a positive distance from Lambda. There are finitely many integers k for which the open lattice cell (b+k*h,b+(k+1)*h) meets C(Z). Its preimage in Z is a compact set: it is both relatively open and relatively closed because C(Z) misses all lattice levels. Different cell preimages are disjoint.

We claim that at least one of these cells meets both C(Z_0) and C(Z_1). If not, let A be the union of the cell preimages corresponding to cells meeting C(Z_0), and let B' be the union of the remaining cell preimages. Then A and B' are disjoint nonempty compact sets partitioning Z, with Z_0 contained in A and Z_1 contained in B'. The function H=d(.,A)-d(.,B') on the entire parameter box is continuous, strictly negative on A and strictly positive on B' (compact disjointness ensures positive distance). It satisfies the endpoint hypotheses of Section 3. That lemma forces a zero of H on Z, impossible. This proves the shared-cell claim. It does not assert that a single continuous branch of solutions traverses the box, or even that the selected two endpoint solutions lie in the same connected component.

More precisely, suppose a(0)=b+j0*h and a(1)=b+j1*h with integers j0,j1 and m=j1-j0>0. There exist endpoint solutions z0 in Z_0 and z1 in Z_1 and an integer k such that
 k-j0 < Delta(z0)/h < k-j0+1,
 k-j1 < Delta(z1)/h < k-j1+1.                                (2)
The integer part of the mesh-normalized defect therefore drops by exactly m between these selected solutions. Equivalently,
 (m-1)*h < Delta(z0)-Delta(z1) < (m+1)*h.                    (3)
Both strict inequalities follow by subtracting the two values of C in their common open cell, whose difference has absolute value less than h. If endpoint defect magnitude is bounded by M*h at every solution of the first two contacts on both end faces, (3) implies m<2M+1. Thus a connector with an upward integer mesh sweep m>=2M+1 forces an exact square. This bound uses only endpoint defect size, not a large geometric radial sweep; when M is fixed the number of required lattice cells is independent of the mesh size.

A finer condition uses the sets of defect cell indices realized on the two endpoint solution sets. If any endpoint solution has integer Delta/h, it already gives a square since a(t) is a lattice value there. Otherwise let K_i={floor(Delta(z)/h): z in Z_i} for i=0,1. In a square-free family (2) implies K_0 intersects K_1+m. Hence disjointness of these two finite index sets is a sufficient exact-square certificate. In particular for a one-cell sweep if K_0 and K_1 are both the same singleton, they cannot satisfy this intersection condition. This recovers Section 3 and allows additional endpoint patterns as well.

## 5. Establish the two-contact signs by a local inverse of quadratic radii

Here is a concrete way to supply the two-contact degree hypothesis, separate from the mesh-scale endpoint defect condition. Let the anchor P(t)=X(t) exp(i phi(t)) be continuous, with a positive radius X(t) sufficiently close to a reference R>0. Choose a continuous argument lift phi(t), possible on the parameter interval because P avoids zero. For v=u+i*w in rotated coordinates form
 Q=exp(i phi)*(X+v),  S=exp(i phi)*(X+i*v),
 O=exp(i phi)*(X+(1+i)*v).
Choose a reference v0=u0+i*w0!=0 with w0-R-u0!=0. The map
 (u,w) -> (|X+v|², |X+i*v|²)
has determinant 4*X*(w-X-u), hence at (R,u0,w0) it is invertible. The inverse function theorem with parameter X provides a continuous inverse v=V(X,q,s) on a sufficiently small fixed closed output rectangle
 [q0-d,q0+d] x [s0-d,s0+d]
for all X in a neighborhood of R, where q0=|R+v0|² and s0=|R+i*v0|². Shrink d and the X neighborhood so |V|>=|v0|/2. For the two free parameters x,y in [-d,d], take v=V(X(t),q0+x,s0+y). This constructs the family of nondegenerate squares from Section 2, with exact squared-radius outputs q0+x and s0+y. Rotations do not change those outputs. The opposite vertices and anchor need not remain on any prescribed radial graphs, but their actual phase fields and membership must be defined throughout the parameter box.

Assume continuous lifted phase evaluations Psi_Q,Psi_S,Psi_O satisfying the exact membership hypothesis of Section 2, with
 |Psi_Q-|Q|²|<=d/4,  |Psi_S-|S|²|<=d/4
throughout B. Choose h<=d/2 and q_*,s_* nearest lattice points to q0,s0, respectively; the rounding errors are <=h/2<=d/4. Then g1 differs from x by at most d/2 and g2 from y by at most d/2, yielding strict opposite face signs. The square side throughout the box is >=|v0|/2. No derivative of any phase field is needed, and the allowed adjacent-contact phase errors are independent of the lattice spacing.

For example write Psi_j=|vertex_j|²+h e_j in these rotated square coordinates, including the anchor phase a(t)=|P(t)|²+h e_P(t). The exact Euclidean identity
 |Q|²+|S|²-|O|²-|P|²=0
gives
 Delta/h=e_Q+e_S-e_O-e_P.
Consequently the separate endpoint criterion is purely a mesh-normalized four-phase contrast. In a single-cell crossing it suffices to control this contrast within the appropriate common cell at the endpoint solutions. For a multi-cell crossing it suffices that its endpoint magnitudes have a uniform bound M and the sweep obey m>=2M+1. The phase errors away from the endpoints need only satisfy the coarser adjacent-contact face estimates above. This is a continuous phase-field and degree version of the earlier explicit circular-lattice connector mechanisms, without assuming an affine angular correction or a smooth local inverse for the perturbed phase fields. The anchor phase sweep is an independent hypothesis, not a consequence of connectedness of the curve alone.

## 6. Relation to the remaining global proof gap

The exact phases constructed in PR130 are defined by ordered crosscuts in a sector; they do not automatically extend with suitable continuous lifts to a moving family of square vertices or to the original connector, and they need not be close to quadratic radii. Even if they do extend, their endpoint defects may exhibit exactly the cell drop required in (2). We have not proved that either a one-cell or a multi-cell obstruction must activate for the arbitrary winding geometry from PR124–125. Conversely the thin affine example PR131 illustrates why the connector should be retained, but it does not itself supply the needed phase control for a general Jordan curve.

The main useful advance is that one need not derive a globally smooth phase, or a single continuous choice of the first two contacts, to exploit an actual connecting arc. It is enough to arrange the first two face signs and rule out the integer-cell drop on their endpoint zero sets. This also yields a concrete necessary obstruction for a square-free anchored family: the phase-cell indices of the endpoint solution sets must overlap after translation by the anchor sweep. The remaining extraction problem is genuinely geometric and analytic; neither the bottleneck case nor all degree-degenerate continuous limits are resolved.

Lean additions in ConfigurationDefects.lean verify the squared-radius cancellation, exact lattice closure, endpoint face signs, forced cell-drop inequality and bounded-defect sweep budget. The compactness argument, corrected third residual, shared-cell proof, local inverse and Poincare–Miranda applications remain paper-level and require independent mathematical review. No full Lean proof or solution of the general Square Peg Conjecture is claimed.
