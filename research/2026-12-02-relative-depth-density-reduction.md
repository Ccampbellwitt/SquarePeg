# Relative persistence, action periods and zero-area reduction (2026-12-02)

Status: paper-level geometric and filtered-chain deductions, with Lean algebraic support. The full Square Peg conjecture is not proved. This is independent of the pending branches and uses the already merged FilteredBarcode module.

## 1. End detector and continuation

Under a square-free Jordan limit, a compact middle band of the ordered configuration annulus is disjoint from the diagonal and the rotated product. Choose 0<a<b<c<d<2pi. A smooth cutoff supported near the band [a,d], equal to one near [b,c], and a smooth ambient function constant 0 and 1 on the two transition collars give eta=chi dF. The cutoff must be one on every changing part of the primitive along the approximating product; choose disjoint neighborhoods of the compact bands, and keep the transition collars constant. Thus the restriction is exact on the ordered annulus with distinct end values, while eta vanishes on the other product. This avoids trying to extend distinct end labels across the diagonal. Uniform parameter convergence preserves the strict neighborhood conditions. A detailed construction and admissible Floer regularization still need independent audit.

For a strip switching ends Stokes gives 1 <= M E in the standard holomorphic setting. For a perturbed equation the additional term involves d eta(partial_s u,X_H); it vanishes when the Hamiltonian perturbation is supported away from the detector. Uniform metric bounds are required. With continuation cost sigma and E_strip<=action_drop+sigma, an end change costs action_drop>=E_C-sigma. A comparison with chain-map costs p,q and homotopy cost h has beta_K<=max(beta_D+p+q,h), provided the filtered filling transfer hypotheses hold.

## 2. Thin normal tube and displacement obstruction

In unitary midpoint/difference coordinates m=(z+w)/sqrt(2), v=(z-w)/sqrt(2), the physical radius is |v|/sqrt(2). For bounded midpoint region B, the tube B x {|v|<r} can be displaced by translating v by 3r using a compactly supported Hamiltonian 3r Im(v) times cutoffs that are one on the full translation path. With normal support |v|<5r its Hofer norm is at most 30r^2. This isotopy moves the diagonal.

If an isotopy preserving the diagonal at every time displaces the punctured tube B x {0<|v|<r}, its diagonal restriction must displace B: otherwise a point of the diagonal and its image lie in the interior midpoint region, and continuity gives nonzero normal points that remain in the punctured tube. The restriction is Hamiltonian for the induced symplectic form, with Hofer norm no larger than ambient. For a planar disk B, its area is a lower bound on this relative displacement cost, independent of r. Ordinary tube displacement cannot establish the required diagonal-avoiding Floer continuation.

## 3. Relative filling and persistence

Assume a finite filtered short exact sequence 0 -> K -> D -> B -> 0, strict on each filtration level, with nonincreasing differentials and filtration-preserving lifts. Write beta for boundary depth. For x a boundary in K at level a, fill it by y in D at level <=a+beta_D. The quotient q(y) is a cycle whose connecting homology class is zero. If B is acyclic, fill q(y) by z in B, lift z, and replace y by y-dz. This gives beta_K<=beta_D+beta_B.

In general let lambda bound the filtration excess required to lift each quotient cycle whose homology class is in im H(q) to a cycle c in D representing that class. Then q(y-c) is a boundary, and the corrected filling y-c-dz gives beta_K<=beta_D+beta_B+lambda. Sharpness: D has degree-zero x of level 0 and degree-one u,y at 0,L, with du=dy=x. K=<x,y>, B=<q(u)>. beta_K=L, beta_D=beta_B=0, lambda=L. Zero-length pairs are allowed (or perturb the level of u to a small positive number).

If D is acyclic, its elementary filtered pair normal form provides a contraction h of shift eps=beta_D. The connecting map delta:H_j(B_t)->H_(j-1)(K_t) and psi([x])=[q h i(x)] in H_j(B_(t+eps)) commute with persistence. The identity dh+hd=id yields both composites as structure maps of shift eps. Reindex B by B'_t=B_(t+eps/2); these modules are eps/2-interleaved. The finite-barcode isometry implies |beta_K-beta_B|<=eps. An interval of action width 2w supporting all of B gives beta_K<=2w+eps. This is conditional on a finite strict exact sequence and is not a construction of Floer data.

A local alternative uses windows P=(a,b] with subquotient C_P=C_(<=b)/C_(<=a). For P+eps<=Q coordinatewise suppose H(D_P)->H(D_(P+eps)) and H(D_Q)->H(D_(Q+eps)) vanish. Exactness and naturality give
rank(B_P->B_(Q+eps)) <= rank(K_P->K_Q) <= rank(B_(P+eps)->B_Q),
with degree shift understood. Proof: for the upper bound the map from K_P to K_(P+eps) lands in im delta, hence its image in K_Q lies in delta_Q(im B_(P+eps)->B_Q). For the lower bound any vector killed by the composite B_P->K_P->K_Q maps into ker delta_Q=im H(D_Q)->H(B_Q); its image in B_(Q+eps) vanishes, so rank of the B composite cannot exceed the K-map rank. For P=(m-h-d,m+h], Q=(m-h,m+h+d], choose d>=eps and h>w+eps; if B is supported in [m-w,m+w] with total rank two, both bounds are two. A fourfold window-map symmetry contradicts this when 2h+2d<E_C. Taking d=eps and choosing h in the available open interval is possible if 2w+4eps<E_C (for eps=0 take a sufficiently small positive d if needed). Hence 2w+4eps>=E_C under all these hypotheses.

## 4. Action periods invalidate naive central Morse placement

On a smooth Jordan product torus L=C x C the standard Liouville periods are A(k1+k2), where A>0 is enclosed area and ki are coordinate winding numbers. In a sufficiently small diagonal tube, inverse-parametrization continuity makes the two coordinate loops homotopic, so k1=k2 and periods are in 2A Z. Uniform parameter convergence gives a common thin tube threshold and areas A_n for approximations.

For a standard finite-energy strip with diagonal endpoints, close each boundary path with the same diagonal path. Rotation is unitary, so Stokes gives E=A(k1+k2-k3-k4). Nonconstant strips cost at least A; if both boundary paths stay in thin tubes, at least 2A. A conformal map f from an infinite strip onto the Jordan interior gives u=(f,f) entirely on the diagonal, of energy 2A, proving that normal radius alone cannot bound energy. Perturbed strips and bubbling require separate estimates.

In an ordinary capped extension using the constant capping and same action normalization, constant diagonal trajectories have action zero, with recappings in A Z (the admissible subgroup may be smaller). A controlled Morse perturbation puts actions within w of this lattice; there is no band at A/2. Mixed strip energy is bounded below by dist(a,A Z)-w for an off-diagonal preferred action a, if a compatible energy-action identity with these cappings exists. At |a-A/2|<=h the bound is A/2-h-w. Such an extension may be infinite/Novikov-filtered and is not automatically a finite exact sequence.

Under the finite acyclic extension hypotheses, the connecting map is an isomorphism on total homology and the birth b of its inverse class satisfies l<=b<=l+beta_D for a class born at l. Assume the two essential births l1<=A/2<=l2, l1+l2=A, and B's births are within w of A Z. If beta_D+w<A/2, the lift of l1 cannot reach the A band and therefore l1<=w, l2>=A-w. This spectral polarization is conditional; no uniform inexpensive extension is known.

## 5. Directional spectral gap and limitations

Use the spectral derivative and duality identities from Greene–Lobb, https://arxiv.org/abs/2604.17116 and https://arxiv.org/abs/2404.05179, with the precise degree-two convention and generic smooth approximations. If l2(0)=0 and l2'(theta)=R(P_theta)^2 a.e., upper bounds on admissible radii integrate to upper bounds on l2(pi/2). With l1+l2=A this gives a lower gap.

For convex enclosure K, D=(K-K)/2, radial function r_D, define U_D(theta)=max_phi min(r_D(phi)^2,r_D(phi+theta)^2). Every rectangle in K obeys R^2<=U_D; for centrally symmetric K it is attained by a centered rectangle in K, not necessarily on C. The angular budget J(K)=integral_0^(pi/2) U_D, and A-J(K)>0 suffices for an interior spectral gap. Convex hull minimizes this enclosure bound.

Ellipse semiaxes a>=b: at least one diagonal deviates by theta/2 from the major axis, giving U<=a^2 b^2/(b^2 cos^2(theta/2)+a^2 sin^2(theta/2)). Its integral is 2ab arctan(a/b). Gap >=2ab arctan(b/a) -(pi ab-A). Square enclosure [-a,a]^2: permitted directions modulo pi/2 have interval [alpha,pi/2-alpha], alpha=arccos(a/R) for R>=a. Thus U=a^2 sec^2(max(theta,pi/2-theta)/2). Integral=4a^2(2-sqrt(2)); area fraction >2-sqrt(2) suffices. Both bounds pass to area-convergent uniform approximations by enlarging the enclosures. They are only sufficient criteria.

The universal maximum-radius angular inequality fails: a thin annular sector of radii 1-eps and 1, opening 7pi/4, has area (7pi/8)(2eps-eps^2)->0. For every 0<theta<=pi/2, a rotation of the unit-circumradius rectangle has all vertices on the outer arc, since the union of four forbidden orientation intervals has length at most pi<2pi. Hence M_C(theta)=1 and its squared-radius integral is pi/2, independent of eps. Maximum-radius bounds cannot distinguish essential spectral selections.

## 6. Density reduction: unconditional elementary argument

For compact S in the plane and disk B(p,R), let f=area(S intersect B)/(pi R^2). Rotation T by pi/2 about p preserves the disk and area. The common intersection I of the four rotated copies of S inside B consists of complete square orbits (apart from p). The complement union bound gives area(I)>=4 area(S intersect B)-3 area(B). Thus f>3/4 guarantees a nondegenerate square centered at p. If every such square has radius at most rho, area(I)<=pi rho^2, hence rho^2 >=(4f-3)R^2. For compact S the largest such radius in the closed disk is attained. Equivalently, for any radius strictly below R sqrt(4f-3), a square of larger radius exists. This is elementary and no novelty claim is made.

Lebesgue density theorem implies every measurable positive-area set has complete nondegenerate square orbits at arbitrarily small scales about a density point. Therefore any hypothetical square-free Jordan curve has planar measure zero. For uniformly parametrized Jordan approximations with sup-distance delta_n, straight-line homotopy gives the same winding number at points more than delta_n from C. Thus the symmetric difference of interiors is contained in the closed delta_n-neighborhood of C. These neighborhoods have area tending to zero for a compact measure-zero curve, giving automatic convergence of enclosed areas. This applies to a hypothetical square-free curve, not to arbitrary positive-measure boundaries.

Caution: vanishing boundary-neighborhood area does not imply vanishing Hamiltonian displacement energy of the entire curve. Disjoint equal-area Jordan boundaries have disjoint interiors (proper nesting would give strict area inequality); an area-preserving map displacing the curve displaces its domain. The latter contains a disk of positive radius and has positive displacement energy.

## Remaining targets

Construct a genuine admissible relative filtered model, or establish a direct boundary-depth upper bound using localized modifications on measure-zero boundaries. Neither the relative exact sequence, the necessary low-cost continuation, nor the compatible fourfold Floer symmetry has been established. The Lean file checks additive identities, scalar inequalities, and the finite orbit counting implication only; it does not mechanize Lebesgue density, rotations, symplectic energy-capacity, barcode isometry, or the geometric construction. No general conjecture proof.
