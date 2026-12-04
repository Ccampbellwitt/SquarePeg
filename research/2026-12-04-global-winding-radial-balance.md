# Global winding, angular-gap continuation and radial-balance bridge — 2026-12-04

**Status.** Paper-level deductions and conditional degree arguments, with exact scalar algebra submitted to Lean. The arbitrary Jordan-curve Square Peg conjecture remains open. This note continues PRs 156–157; it does not claim a new unconditional existence theorem for all Jordan curves.

## 1. Single complex-power singularity and the limits of local parity

For p=a+ib with a>0 and a^2+b^2<2a, F_p(w)=(1-w)^p is injective on the closed disk by the half-plane logarithm argument in PR 157. It is continuous there, analytic and regular across every boundary point except 1. Its image of the circle is a Jordan curve. In particular, a complex-power singularity need not be accompanied by another singularity elsewhere.

Its pre-Schwarzian is (p-1)/(w-1). Writing P_rho for the Poisson kernel and Q_rho=2rho sin(theta)/|1-rho exp(i theta)|^2, the tangent-angle derivative is
T=(a+1)/2-(a-1)P_rho/2+b Q_rho/2.
Integrating over the circle yields 2pi, independently of p. Thus total signed turning does not forbid a single spiral singularity.

The interval script spiral_phase_certificate.py checks the phase enumeration associated with PR 157 using mpmath interval arithmetic. It brackets an exact real-center root, evaluates the branch switches and all critical phases on [-6,6], controls the infinite tails by the convergent logarithmic series, and brackets the triple root and both separation values. The script checks the analytic reduction, not the topology or the numerical library itself. The earlier numerical-only record is supplemented, not silently promoted to a Lean proof. The candidate index N(k,0.58)=1 depends on the wall-crossing argument, labeling and local transversality; it is not a counterexample to the conjecture.

For F_p the normalized equal-level configurations at physical circumradius r can be expressed using epsilon=r^(1/a), w=1-epsilon zeta. The normalized square has circumradius 1 and its parameters satisfy
Re zeta_j - epsilon |zeta_j|^2/2 = (1-rho^2)/(2epsilon).
If the limiting two-spiral boundary is square-free, local compactness follows by rescaling at the largest parameter norm: a nondegenerate limit on the imaginary axis is excluded by hypothesis; a collapsed limit away from zero is excluded by the tangent cone. In the small fixed neighborhood of the singularity, escape of the normalized parameters to infinity is therefore excluded. For index transfer one must also exclude zero-level solutions and use a proper degree homotopy on the fixed-radius normalized configuration space. The proposed relation between local index and N(p), and the relation B(C_p)+N(p)=1 mod 2 with boundary-square degree B, are paper-level conditional consequences of this compactness and degree framework. They do not force an odd B when N is odd.

## 2. Orientation flux and a connected equal-level branch

The equal-level section (B,V) of PR 157 has one scalar component reversing under theta -> theta+pi/2 and two vector components unchanged. Hence the target is nonorientable over the quotient orientation circle. An ordinary integer signed degree cannot be defined globally just by choosing local signs. Cutting at theta0 yields a signed degree D on an interval. With compatible orientations and compact zero sets, the contributions on the two cut faces add, since the domain and target signs both reverse:
D(r1)-D(r0)+2 C(r0,r1)=0 under square-freeness, where C is the signed cut-crossing index. This is a conditional oriented degree identity. For a homogeneous spiral branch theta(r)=theta_*+(b/a)log(r/r_*) modulo pi/2. Successive signed crossings alternate, even though their absolute number grows logarithmically. This is not a contradiction.

Let f be positive and smooth in Omega, zero continuously on C, with a unique nondegenerate maximum and distinct Hessian eigenvalues there, as constructed from conformal coordinates in PR 157. In the nondegenerate positive-level configuration space, perturbing f independently near the four distinct vertices makes the equal-level section transverse. A generic smooth perturbation can be taken with pointwise sufficiently small derivative bounds away from the maximum and small second derivatives near it, preserving positivity and the unique maximum. Such perturbations need not preserve radial conformal levels. This is a paper-level transversality claim using a compact exhaustion.

For a transverse f the solutions form a one-dimensional manifold. Under square-freeness the portion with radius at least epsilon>0 is compact. The component of the unique small-square end at the maximum is a line, not a circle. The other end must have radius tending to zero and centers tending to C: escape at positive radius contradicts square-freeness, and any interior accumulation would be a critical point, with the maximum end already unique. The component therefore attains a largest positive radius. The compactness argument uses the quotient by quarter-turn relabeling, so the single end is counted geometrically.

## 3. First and second order equilibrium at the largest radius

Write vertices p_j=x+r e_j, e_j=J^j e, gradients g_j and Hessians H_j of f, with common level t. At a critical point of radius along a regular branch the equations are
g_j dot (x'+r theta' J e_j)=t'.
The four-column matrix of center, angle and common-level variations is singular. Since the full matrix with the radius column included has rank four, there is a nonzero left-null vector lambda with
sum lambda_j=0, sum lambda_j g_j=0, sum lambda_j g_j dot J e_j=0,
and sum lambda_j g_j dot e_j !=0. Normalize this last coefficient to one.

Set v_j=x'+r theta' J e_j. Differentiating twice at r'=0 yields
r''=r(theta')^2-sum lambda_j v_j^T H_j v_j.
At a maximum the weighted Hessian sum is at least r(theta')^2. Under an increasing smooth reparameterization h(f), gradients scale by h'(t), Hessians gain h''(t) g_j g_j^T, and the extra weighted term is zero because all g_j dot v_j=t' and sum lambda_j=0. This is an intrinsic level-family condition.

Strict concavity alone cannot exclude local turning points. On the disk, for sufficiently small positive epsilon, take u=|z|^2 and
f=(1-u)[1+epsilon((u-1/4)Re(z^2)-Re(z^6)/4)].
Its Hessian is negative definite by uniform small perturbation of 1-u. For a centered square the remaining scalar constraint is
(u-1/4)cos(2 theta)-u^2 cos(6 theta)/4=0.
At theta=0 the solution u=2-sqrt(3) satisfies u'=0 and u''=-8u^2/(1-u/2)<0. The other two equality equations have independent center derivatives for small epsilon (the gradients of the leading radial term at the two adjacent vertices are independent), so this is a regular local branch. It does not establish anything about the distinguished global branch, and the boundary is a circle.

## 4. Angular-gap and antipodal completion degree

For circular conformal levels C_rho=F(rho S^1), consider positively cyclically ordered squares, counted modulo cyclic relabeling. The largest cyclic angular gap G between preimages is continuous. Under square-freeness, any sequence of such squares as rho->1 collapses, hence G->2pi by the uniform continuity of F^{-1}. At small rho the curve normalized by rho F'(0) is C^1-close to a circle. A homotopy within a small C^1 neighborhood to a slightly eccentric ellipse cannot develop a collapsed square (uniform narrow tangent cones) or G=pi (uniform convergence and the same noncollapse argument). The ellipse has one geometric square of nonzero mod-two index. The restricted relative index G<pi is thus one initially and zero near rho=1, forcing an odd relative crossing degree through G=pi, provided the usual relative degree construction is made on the positively ordered configuration space. Other boundary orderings are not needed for this restricted degree. This is paper-level.

At G=pi there is a unique such gap, since all four gaps are positive and sum to 2pi. Write a=F(w), b=F(-w) for its ordered endpoints, and complete the positively oriented directed side by c=b+i(b-a), d=a+i(b-a). Then G=pi is equivalent to c=F(e^{it}w), d=F(e^{is}w) with pi<t<s<2pi. Thus the two remaining radial equations can be regarded as a two-real-variable detector for w, with the angular order restriction. None of these reductions by itself establishes even crossing degree.

Define H_t(w)=[(1+i)F(-w)-iF(w)-F(e^{it}w)]/w. This is holomorphic with removable value F'(0)(-1-2i-e^{it}), never zero for w=0. At t=pi it is i(F(-w)-F(w))/w; at t=2pi it is (1+i)(F(-w)-F(w))/w. Both are nonzero by injectivity. On each compact radius disk, the zeros stay away from w=0 and the two angular endpoints.

Where c lies inside Omega, the holomorphic ratio C(w)=F^{-1}(c(w))/w has a removable value -1-2i at zero on its component there. On |C|=1 and Im C<0 its argument t lies in (pi,2pi) and cannot attain a local extremum along a nonconstant holomorphic contact branch, even at a critical point. **Caution:** a constant branch of the holomorphic ratio on another component would require a separate argument. For any fixed t in the lower semicircle the identity H_t=0 on an open set is impossible by the identity theorem on the disk and H_t(0)!=0, so such a constant contact branch is excluded.

A Schoenflies extension Psi of F^{-1} defines the cross ratio Q=(D-C)/(D-1), D=Psi(d)/w, continuously on the disk where both ratios are defined (or both extended). It is nonzero and approaches i at zero. With L an argument lift, on a first contact C=e^{it} the equality
e^{-it/2}(e^{is}-e^{it})/(e^{is}-1)=sin((s-t)/2)/sin(s/2)
detects the allowed second contact exactly by L-t/2 in 2pi Z. The lift depends on the extension; the following intrinsic detector does not.

Close the oriented arc of C_rho from c to a not containing b by the straight diagonal [a,c]. Let W be its winding about d. The fourth vertex cannot lie on the diagonal, so W is locally constant except at the admissible second contact; a transverse crossing changes W by +/-1. For regular truncation radius R, the first contact set is a finite analytic graph: use the local holomorphic description of C wherever |C|=1, with even valence at its critical points. Degree along its arcs, with interior vertex contributions canceled, gives
I_gap(R)=sum W over first contacts at |w|=R mod 2,
under the stated transversality/relative-degree conditions. The number of endpoints is even. Under square-freeness, I_gap=1 for R close to one; hence both winding parities occur. Subsequences give boundary first-contact configurations with different winding parity, because injectivity excludes t=pi,2pi at |w|=1 and square-freeness excludes d on C. On the compact boundary first-contact set K, W is locally constant. Thus K would be disconnected; connectedness or constant winding parity of K is a sufficient condition for square existence. Earlier selected-sign continuation does not preserve antipodality or the selected arc, so it does not establish that connectedness.

## 5. Liouville primitive route (literature bridge)

References:
- T. Asano and Y. Ike, The rectifiable rectangular peg problem, arXiv:2412.21057v3, Theorem 1.1 and Remark 5.5, https://arxiv.org/html/2412.21057v3 .
- T. Asano and Y. Ike, Liouville regular Jordan curves, arXiv:2609.11598, https://arxiv.org/abs/2609.11598 .

Theorem 1.1 assumes smooth Jordan approximations converging uniformly and normalized primitives of their pulled-back Liouville form converging uniformly on compact parameter intervals. It then gives every prescribed rectangular similarity class, including squares. This is an external theorem, not re-proved or formalized here.

With F=X+iY, let alpha=(X dY-Y dX)/2, P_rho(t)=integral of alpha along C_rho from angle 0 to t, and R_rho(t)=integral of alpha along F([0,rho]e^{it}). Green's theorem on the mapped sector yields
P_rho(t)=A_rho(t)+R_rho(t)-R_rho(0),
A_rho(t)=integral over that sector of |F'|^2 dA.
Since the full integral equals area(Omega), A_rho converges uniformly for t in [0,2pi]. Also Y dX=-alpha+d(XY)/2. Uniform convergence of R_rho(t)-R_rho(0) implies the required primitive convergence (extend to compact intervals on R by the convergent full-period increments). Thus it suffices to establish uniform radial-tail area convergence, not necessarily uniform radial-tail Euclidean length.

Choose direction 0 with finite radial length; Fubini and Cauchy–Schwarz on the outer annulus give such directions. For 1/2<r<s<1 and M=sup |F|,
|R_s(t)-R_r(t)|^2 <= M^2 (s-r)/4 integral_r^s |F'(ue^{it})|^2 du.
Integrating in t bounds the result by M^2(s-r)/2 times the annular conformal area. Hence radial primitives converge in L^2 and so do P_rho with this base direction. This does not establish uniform convergence.

A sufficient quantitative condition uses omega(delta)=sup |F(w)-F(xi)| for xi on the circle and |w-xi|<=delta. At depths comparable to d_n=2^-n, analytic mean value on disks of radius comparable to d_n bounds the radial length in that layer by K sqrt(E_n), where E_n is the conformal area in an enlarged dyadic annulus with bounded overlap. Center the one-form at the fixed endpoint F(e^{it}); the centered tail integral in a layer is bounded by K omega(d_n) sqrt(E_n), uniformly in t. The difference from the original one-form is the exact endpoint term det(F(e^{it}),F(se^{it})-F(re^{it}))/2, tending uniformly to zero. Therefore sum omega(2^-n)^2<infinity implies uniform convergence via Cauchy–Schwarz and the finite energy sum. This is a paper proof of a sufficient criterion, not a universal modulus bound or a novelty claim relative to existing literature.

## 6. Necessary winding concentration under square-freeness

A compact measurable planar set of positive area contains a square of every sufficiently small prescribed displacement v: the four translated intersections C cap (C-v) cap (C-iv) cap (C-v-iv) have measure tending to |C| by L^1 translation continuity and the union bound. Thus a square-free Jordan curve has measure zero. This is also a known observation in Asano–Ike Remark 5.5.

Under square-freeness, Theorem 1.1 and the sector bridge force failure of uniform primitive convergence. A radial tail from r_n to s_n at some angle has |integral alpha|>=epsilon while its diameter tends to zero. The straight closing chord contributes at most M times the endpoint separation divided by two, tending to zero. The resulting smooth-piecewise loop has signed area given by the integral of its winding. Its winding vanishes outside a containing disk of radius delta_n->0; hence sup |wind| >= epsilon/(2 pi delta_n^2).

The same obstruction is transferred to short arcs of approximations by L^2 convergence. If |P_s(t)-P_r(t)|>epsilon while ||P_s-P_r||_2->0, choose a nearby u with |P_s(u)-P_r(u)|<epsilon/2: Chebyshev gives a bad set of measure tending to zero, so a vanishingly small angular interval cannot be all bad if its length exceeds that measure. Subtracting forces the absolute area integral along at least one of the two short arcs to exceed epsilon/4. Close by its chord (vanishing error). These loops are on analytic approximations C_rho, **not on the original curve**. Uniform approximation alone does not transfer a growing winding number or polar graphs to the original curve, especially when the evaluation point approaches it.

## 7. Radial balance and a Poincare–Miranda square criterion

Fix an origin. For a square p_j=x+r J^j e let
S=|x|^2+r^2, U=2r x dot e, V=2r x dot J e.
Then the four squared vertex radii are S+U,S+V,S-U,S-V. In particular opposite sums agree. Conversely for S>0 and U^2+V^2<S^2 set
r^2=(S+sqrt(S^2-U^2-V^2))/2, x=(U e+V J e)/(2r).
The quadratic 4r^4-4Sr^2+U^2+V^2=0 gives |x|^2+r^2=S, yielding all four specified radii. The free orientation e is continuous and r>0.

For delta in (0,1/20], let s0,s1,s2 range independently in [1-delta,1+delta]. Set s3=s0+s2-s1, S=(s0+s2)/2, U=(s0-s2)/2, V=s1-S. Then S>=0.95, |U|<=0.05, |V|<=0.1, s3>=0.85. The discriminant is at least 0.89; hence r^2>0.94 and |x|/r=sqrt(U^2+V^2)/(2r^2)<0.06. Each vertex direction differs from its nominal quarter-turn direction by at most arcsin(|x|/r)<0.15 radians. Use continuous local angular lifts for each vertex.

Suppose four original boundary arcs are continuous polar graphs with squared radii R_j(theta)^2, defined on the requisite angular neighborhoods for a compact orientation interval [theta_-,theta_+]. Require the first three squared graph radii in [1-delta,1+delta]. Define three discrepancies E_j=s_j-R_j(arg p_j)^2, j=0,1,2, and
E_3=R_0(arg p_0)^2+R_2(arg p_2)^2-R_1(arg p_1)^2-R_3(arg p_3)^2.
Require opposite weak signs of E_3 on the two orientation faces, uniformly over the entire three-dimensional radius box (reverse E_3 if needed). The first three discrepancies have the requisite opposite face signs automatically. Poincare–Miranda on this four-dimensional box then gives a joint zero. The radial reconstruction and E_3=0 force s3=R_3(arg p_3)^2. All four vertices lie on the original boundary and r>0. This is an exact conditional geometric theorem; its scalar algebra is formalized, not the multidimensional topological theorem or the extraction of its hypotheses.

## 8. Remaining gap

The proposed square-free winding lemma is that signed radial-tail areas converge uniformly under square-freeness. We have reduced a hypothetical counterexample to unbounded winding in shrinking neighborhoods of the approximations, and we have a sufficient alternating polar-balance square theorem for the original boundary. What remains unproved is that this winding forces the polar graphs and uniform opposite sign faces, or that absence of such sign reversal forces enough geometric decay to make area summable. Even very high winding of an approximating arc alone is insufficient to assert these hypotheses. The antipodal winding criterion and connected branch equilibrium offer other conditional obstructions but do not bridge that gap. No proof of the general conjecture is claimed.
