# Filtered overlap obstruction and uniform radial action control (2026-12-02)

Status: paper-level geometric and filtered-chain arguments, with supporting Lean identities and inequalities. No general Square Peg proof. All Floer applications below require an actual admissible geometric model; the abstract short exact sequence is not constructed.

## 1. Local relative displacement

Let C be a compact Jordan curve of planar measure zero. Every compact proper subarc J has arbitrarily small smooth disk neighborhoods: use a Schoenflies chart to enclose the corresponding closed proper interval by a topological disk inside an arbitrarily small open neighborhood of J, then choose a smooth Jordan disk between the compact interval and that neighborhood. This last step can also be obtained by smoothing a polygonal disk neighborhood inside the topological disk. The areas tend to zero by outer regularity. A smooth disk of area a can be sent to a round disk of equal area by a planar area-preserving diffeomorphism (area-form adjustment and extension). A compactly supported translation of the round disk displaces it at Hofer cost O(a). Hence the ordinary displacement energy of J is zero. These standard geometric ingredients are paper-level, not formalized.

In unitary coordinates m=(z+w)/sqrt(2), v=(z-w)/sqrt(2), let B be a bounded open planar midpoint region and U=B x {0<|v|<r}. Relative displacement is restricted to compactly supported Hamiltonian isotopies preserving the diagonal v=0 throughout. A displacing planar Hamiltonian H_t(m) lifts to H_t(m) chi(v), with 0<=chi<=1, chi=1 on a neighborhood of |v|<=r, and compact support. Inside U the flow is the planar flow times identity, with no larger Hofer oscillation. Conversely if a relative isotopy displaces U, its diagonal restriction must displace B: an interior point of B whose diagonal image is again in B would, by continuity and preservation of the diagonal and its complement, yield a nonzero nearby normal point still in U after the map. The restricted Hamiltonian costs no more than the ambient one. Thus e_Delta(U)=e(B), for these definitions.

Choose a finite proper-arc cover whose relative interiors cover the curve. Shrinking the disk neighborhoods gives arbitrarily small sum of relative displacement costs for the associated localized tubes. For a sufficiently small square all its parameters belong to one arc, by uniform continuity of the inverse Jordan parametrization and the Lebesgue number of the cover. To put the midpoint in its disk, use the positive distance between the scaled compact arc and the complement of the disk; the square center approaches the scaled arc as its radius tends to zero. This also works for sufficiently close uniform approximations.

Local displacement costs cannot be summed to displace the union: two proper arcs can cover a full Jordan curve with positive global displacement energy. A planar area-preserving Hamiltonian displacing the curve displaces the interior (disjoint Jordan boundaries cannot strictly nest with equal enclosed areas). The interior contains a positive-area disk. Therefore local cheap displacements alone say nothing about global boundary depth. In particular, an actual local Floer complex and its continuation bounds must still be constructed.

## 2. Filtered gluing, reverse inequality, exact defect

Over a field let 0 -> A -> D -> K -> 0 be a finite filtered short exact sequence, strict at each filtration level, with nonincreasing differentials. In the intended Mayer–Vietoris interpretation A is the overlap and D=K1 direct sum K2; this interpretation is only hypothetical. Let alpha=beta(A), beta=beta(D), gamma=beta(K), where beta denotes maximum finite bar length (zero if none). Let F_tH denote image of filtered homology in total homology. Define V_t=F_tH(D) intersect im(i_*), W_t=i_*(F_tH(A)), O_t=V_t/W_t. All use a fixed degree or the finite direct sum over degrees. Define Lambda as the maximum, over nonzero y in im(i_*), of the minimal overlap birth of a preimage of y minus the birth of y in H(D). If the image is zero, set Lambda=0. Finite filtrations ensure the minima and maximum are attained.

Upper bound: a class x in H(K_t) that dies in total homology has connecting image in the torsion part of H(A_t), which dies by t+alpha. Exactness then supplies a lift y in H(D_(t+alpha)). Its total class is in im(i_*). At t+alpha+Lambda subtract an overlap class with that total image; the difference dies within beta. Hence gamma<=alpha+Lambda+beta.

Reverse bound: for a total class y in im(i_*) born at t, choose a representative cycle z in D_t. Its projection is a boundary in K, with a filling u at filtration <=t+gamma. Strictness lifts u to D at that level. The cycle z-d(u_lift) lies in i(A), represents y, and has filtration <=t+gamma. Therefore Lambda<=gamma.

Together Lambda<=gamma<=Lambda+alpha+beta. In particular if alpha+beta tends to zero the difference gamma-Lambda tends to zero. This does not assert that either quantity tends to zero.

## 3. Full finite-barcode comparison

Let T_X(t)=ker(H(X_t)->H(X)) be the finite-bar module. Construct Phi:T_K(t)->O_(t+alpha) by letting the connecting image die, lifting the resulting class to H(D_(t+alpha)), and taking its total homology class modulo W. Two lifts differ by an overlap image, so this is well-defined and linear. Construct Psi:O_t->T_K(t+beta) by choosing a representative in H(D_t), projecting, and advancing by beta. Different choices with the same total class differ by local torsion, which dies by beta; a class from W_t projects to zero after this shift. Both maps commute with persistence. Their composites in either order are the structure maps shifted by alpha+beta: choose the original lift when constructing the composite and use naturality.

Set O'_t=O_(t+(alpha-beta)/2). Then T_K and O' are (alpha+beta)/2-interleaved. The finite persistence barcode isometry theorem yields the corresponding bottleneck bound. In fact Lambda is precisely the longest bar of O, since its structure map O_s->O_t vanishes iff V_s is contained in W_t. The rank formula is dim V_s-dim(V_s intersect W_t). For alpha=beta=0, T_K is naturally isomorphic to O, not just equal in maximal bar length.

An exact dual detector for Lambda>eps (eps>=0): there are t, y in V_t not in W_(t+eps), and a linear functional on H(D) with value 1 on y and zero on W_(t+eps). Represent it by a cocycle on D. Its restriction to A_(t+eps) is cohomologically zero since it vanishes on all cycles there; extend a primitive of that restriction linearly to D and subtract its coboundary. This yields a representative vanishing as a cochain on A_(t+eps). Conversely a cocycle of this kind detecting such an early class proves Lambda>eps. No identification with geometric Floer cocycles is made.

## 4. Positive off-diagonal action gap

Choose a filtered linear splitting D=A direct sum K, with differential (d_A,T;0,d_K). Suppose every nonzero T term drops filtration by at least E>0 (equivalently F(Tu)<=F(u)-E). A cycle z=(a,k) at t with total class in the overlap image has k=d_K u, with F(u)<=t+gamma. Subtract d_D(0,u) to obtain (a-Tu,0) at level <=t+max(0,gamma-E). Thus Lambda<=max(0,gamma-E). Combining with the upper bound, gamma<=alpha+beta+max(0,gamma-E). If alpha+beta<E then gamma<E, Lambda=0, gamma<=alpha+beta. A contradiction to the conditional four-end lower bound gamma>=E_C/2 follows when alpha+beta<min(E,E_C/2).

For a genuine basis-subcomplex cover, assign every connected component of the undirected graph of nonzero differential coefficients with drop <E to one patch containing its vertices. Such a patch exists if no component meets both exclusive regions. Choose the quotient splitting using these assigned copies. Low-drop terms then cancel from T. This is a sufficient criterion, not a property established for Floer generators. Localized strips may chain through many small steps.

## 5. Counterexamples and primitive cancellation

Example of a sharp gluing inequality: vertices x1,x2 at action 0, shared y at L, edges z1,z2 at L with dz_i=x_i+y, over F2, each patch contains x_i,y,z_i, overlap y. Local and overlap depths are zero, global depth and Lambda equal L.

A finer example defeats the strategy of bounding individual action drops. A path of 2N edges has vertices v_j of action delta*min(j,2N-j), delta=L/N, and edges of action max of their adjacent vertices plus delta. Each drop is delta or 2delta. Left and right paths overlap at v_N, local depths delta and overlap depth zero; global class v_0+v_(2N) is born at 0 and its unique filling uses all edges, of maximum action L+delta. The upper bound proves global depth exactly L+delta, and Lambda=L. Thus all coefficient drops and local depths can tend to zero while global depth stays positive. Neither example is claimed to be realized by Jordan Floer geometry.

On a connected overlap two primitives of the same boundary one-form differ by a constant. A balanced four-point sum cancels this constant exactly. If a finite collection of compact overlap components are parameter-separated, a sufficiently small configuration with all parameters in the overlap stays in one component. This rules out additive primitive transition constants as a source of such a local action mismatch. It does not identify the preferred Floer capping or prove strictness on homology.

## 6. Uniform dyadic signed-area approximation

Let f(z)=sum a_n z^n be a conformal map to a bounded Jordan domain; it extends continuously and injectively to the closed disk. The finite area is pi sum_{n>=1} n|a_n|^2. Write gamma_r(t)=f(re^{it}), B_r(t,h) for the signed area of the arc of angular length h closed by its chord, with standard oriented area form. Bisecting gives B_r(t,h)=B_r(t,h/2)+B_r(t+h/2,h/2)+T_r(t,h) where T is the oriented triangle of the three sample points (with consistent sign). |T|<=1/2 times the product of adjacent increment lengths.

The boundary increment g_h(t)=gamma_1(t+h)-gamma_1(t) has Poisson extension gamma_r(t+h)-gamma_r(t). The standard radial Poisson maximal L2 inequality and Parseval yield integral sup_r|gamma_r(t+h)-gamma_r(t)|^2 <= C sum |a_n|^2 min((nh)^2,1). Thus the integrated maximal triangle error is bounded by the same sum. Iterating subdivisions, for each fixed r the fine-arc remainder tends to zero by smoothness, giving
integral sup_r |B_r(t,h)| dt <= C sum_{k>=0} 2^k sum_n |a_n|^2 min((nh 2^-k)^2,1)
<= C h eta(h),
eta(h)=sum_n n|a_n|^2 min(nh,1) ->0 by dominated convergence.
The supremum is measurable (r continuous, restrict to rationals). Tonelli applies to the nonnegative bounds.

For h_j=2pi*2^-j and a uniform angular shift s, set T_j(s)=sum_{k=0}^{2^j-1} sup_r|T_r(s+k h_j,h_j)|. Its expectation is bounded by C/h_j sum_n |a_n|^2 min((nh_j)^2,1). Summing over j gives at most C sum_n n|a_n|^2, by splitting the geometric series at nh_j=1. Hence almost every s has summable T_j(s). For each such s,
sup_r sum_k |B_r(s+k h_j,h_j)| <= sum_{l>=j} T_l(s) ->0.
This is uniform in r and uses every dyadic level, without a subsequence.

For q_j(t) the preceding grid anchor, E_j(s,t)=sup_r|B_r(q_j(t),t-q_j(t))|. For independent uniform s,t the base point and offset are jointly uniform on circle x [0,h_j) (up to the periodic identification), so E E_j <= C h_j eta(h_j). For each 0<alpha<1 the expectation of the series sum_j h_j^-alpha E_j is finite. Thus E_j=o(h_j^alpha) for almost every (s,t); intersect countably many alpha approaching 1 for a common full measure set. For four vertices this controls the local balanced signed-area contribution, together with vanishing chord terms for bounded continuous f. It does not preserve the square relation or its filtered homology class. Moving generator parameters require uniform integrability/nonconcentration, not just fixed-parameter almost-everywhere convergence.

## 7. Pointwise radial endpoint control

For angular distance <=h, 0<h<1/2, let W=omega(4h), where omega is the uniform modulus of continuity of f on the closed disk, and V_h(t)=integral_{1-h}^1 |f'(re^{it})| dr, possibly infinite. Then
sup_{0<r<1}|B_r(t,u)| <= C W^2 + (W/2)(V_h(t)+V_h(u)).
To see this for r>=s=1-h, use Stokes on the image of the annular sector between s and r. It is contained in the disk of radius W about f(e^{it}) and injectivity bounds its area by pi W^2. Compare the two chords and radial paths using the Liouville form centered at f(e^{it}); each radial integral is at most W/2 times the path length and chord terms O(W^2). The arc at s has length O(W) by the Cauchy derivative estimate on disks of radius h/2 centered along it. For r<=s use the same interior Cauchy estimate about each point on the arc at r and center the Liouville form at gamma_r(t); the arc has length O(W) and stays within W. These arguments explain the harmless enlargement from omega(2h) to omega(4h). The inequality is valid in the extended-real sense at exceptional endpoints.

For W>0 put E_h={V_h>W^-1/2}. Outside E_h all short pairs obey |B_r|<=C W^2+sqrt(W). Let A_h=integral_{1-h<|z|<1}|f'|^2 dA ->0. Cauchy–Schwarz on each ray, then integrate:
integral V_h(t)^2 dt <= h A_h/(1-h).
This improves the earlier L1/Markov estimate: |E_h|<=h A_h W/(1-h)=o(h), by applying Markov to V_h^2. If |B_r|>=delta>0 and C W^2<=delta/2, then V_h(t)+V_h(u)>=delta/W and max V_h>=delta/(2W). In particular the angular measure of {V_h>=delta/(2W)} is at most 4 h A_h W^2/((1-h)delta^2). All estimates are paper-level.

This gives quantitative concentration requirements, not impossibility of concentration. The actual spectral generators can be atomic and may always meet these exceptional sets. A local balanced action estimate cannot be identified with every preferred Floer action without a capping argument. No noncollapse theorem is established.

## 8. Remaining tasks and formalization scope

The geometric Floer gluing sequence, local boundary-depth upper bounds, low-energy graph separation or overlap-cocycle exclusion, and the connection between local signed area and preferred generator actions are open. The Lean module checks additive correction and scalar consequences (including action-gap squeeze, rank arithmetic, and radial inequalities), not a mechanization of Schoenflies, Floer theory, measure theory or harmonic analysis. No claim of novelty for standard theorems or proof of the general conjecture.
