# Conformal action and the boundary harmonic conjugate

## 1. Scope and theorem

Let F be the Riemann map of the disk onto a bounded Jordan domain, extended homeomorphically to the closed disk. Write g(theta)=|F(exp(i theta))|², let H be the circular Hilbert transform with convention H(cos k theta)=sin k theta for k>0, H(1)=0, and let P_r denote Poisson extension at radius r. In particular Hg is a well-defined real L² function, since g is continuous and the Hilbert transform is an L² contraction by its Fourier multiplier.

For the signed-area form lambda=(x dy-y dx)/2 define the level primitive
 A_r(t)=integral from 0 to t of lambda along F(r exp(i theta)),
 on 0<=t<=2pi. The following paper-level decomposition holds:
 A_r(t) = [P_r Hg(t)-P_r Hg(0)]/4 + M_r(t) + E_r(t),
 where M_r is a continuous nondecreasing area-distribution primitive, M_r converges uniformly to a continuous primitive M, and sup_t |E_r(t)|->0.

Consequently the canonical conformal level primitives converge uniformly to a continuous limit if and only if Hg has a continuous representative. More locally, a point of the boundary is action-good on the interior side in the sense of PR110 if and only if Hg has an essential continuous limit at its interior conformal angle (defined below). There is a corresponding statement for the exterior side. Combining this with PR110 gives a sufficient condition for square existence: at every boundary point, at least one of the interior/exterior boundary Hilbert transforms of the squared modulus has an essential continuous limit, in its own conformal coordinate.

These statements concern canonical levels, not all possible approximations. The square conclusion uses the external Asano–Ike implication from Liouville regularity, arXiv:2609.11598, and the mixed-side argument of PR110. No necessity of the Hilbert criterion for arbitrary square existence, no literature priority, and no general Square Peg solution are claimed.

## 2. Radial flux and the positive area measure

Put u(z)=|F(z)|² and nu=|F'(z)|² dA(z). The measure nu is finite, with total mass the area of the bounded Jordan domain by injectivity and change of variables; Delta u=4|F'|². Holomorphicity gives on a level circle
 lambda(dF/dtheta)=r/4 * partial_r u(r exp(i theta)).
This follows directly from polar Cauchy–Riemann equations.

For r<1 let h_r be harmonic on the disk of radius r with boundary values u(r exp(i theta)). Its harmonic conjugate normalized at zero has boundary values H[u(r exp(i .))]. The polar Cauchy–Riemann equations imply r partial_r h_r=partial_theta of that conjugate. Define a positive measure mu_r on the angular circle by
 dmu_r(theta)=(1/(2pi)) integral_(|z|<r) P(z/r,theta) dnu(z) dtheta,
 where P(w,theta)=(1-|w|²)/|exp(i theta)-w|².
Its density is the outward radial flux r partial_r(u-h_r)/4 at the circle. To see this, take any smooth boundary test function phi, extend it harmonically into the radius-r disk, and apply Green's identity to u-h_r, which is zero on the boundary and has Laplacian 4|F'|². The boundary normal derivative times r/4 integrated against phi equals the nu integral of the harmonic extension, exactly the displayed Poisson average. Equality against smooth tests establishes the identity. In particular mu_r is positive, and has total mass nu({|z|<r}).

Define M_r(t)=mu_r([0,t]), with value zero at t=0; mu_r has no atoms. Integration of the flux identity gives the exact expression
 A_r(t)=[H(u_r)(t)-H(u_r)(0)]/4+M_r(t),       (1)
 where u_r(theta)=u(r exp(i theta)). Each u_r is smooth. For each fixed z in the disk the Poisson densities P(z/r,.) converge in L¹ to P(z,.) as r->1 (with the density counted as zero when |z|>=r), and their L¹ norms with normalized angular measure are at most one. Dominated convergence with respect to the finite measure nu therefore gives convergence in total variation of mu_r to
 dmu(theta)=(1/(2pi)) integral_D P(z,theta) dnu(z) dtheta.
The density is integrable by Tonelli and mu has no atoms. Thus M_r converges uniformly to the continuous nondecreasing cumulative distribution M(t)=mu([0,t]). This estimate uses only finite conformal energy. It does not require zero boundary area.

## 3. Replace the radius-dependent Hilbert transform by a single boundary function

Let h be the harmonic Poisson extension of g to the disk. The disk Green potential formula is
 h(z)-u(z)=(2/pi) integral_D G(z,w) dnu(w),
 G(z,w)=log |(1-conj(w)z)/(z-w)|.
For rigor first apply the ordinary Green formula in disks of radius R<1 with boundary values u there, and let R increase to 1. The harmonic extensions converge to h locally uniformly by continuity of F on the closed disk and the Poisson formula. The positive Green kernels of these disks, extended by zero outside the source disk, increase to G by domain monotonicity (or the maximum principle on nested disks), giving the formula by monotone convergence. The normalization is Delta log|z|=2pi delta_0. On the circle z=r exp(i theta), put w=s exp(i phi), k=min(r,s)/max(r,s), with k=0 if s=0. The angular kernel is
 G(r exp(i theta),w)=log|1-r*s*exp(i(theta-phi))|
                  -log|1-k*exp(i(theta-phi))|-log max(r,s).
This holds away from the possible logarithmic singularity theta=phi when r=s, which is harmless in L². For 0<=a<=1 the nonconstant log kernel log|1-a exp(i psi)| has Fourier cosine coefficients -a^m/m, m>=1, and uniformly bounded L² norm by sum 1/m². At a=1 the Fourier identity follows by L² convergence and the integrable logarithmic boundary singularity. Its Hilbert transform is the imaginary part of log(1-a exp(i psi)), with principal argument in [-pi/2,pi/2] almost everywhere, including the radial limiting value when a=1.

Accordingly H applied to the angular Green kernel has the bounded representative
 K_r(theta,w)=arg(1-r*s*exp(i(theta-phi)))
                 -arg(1-k*exp(i(theta-phi))),
 with |K_r|<=pi. Define arguments at an isolated undefined point arbitrarily in the same interval. For each fixed w with |w|<1, both r*s and k tend to s<1 as r->1, so sup_theta |K_r(theta,w)|->0 by continuity away from the origin. For any fixed r sufficiently near one the angular Green kernels are uniformly L² bounded over w (the constant term is bounded by |log r|), so Fubini in L² and boundedness of H justify moving H through the nu integral. Dominated convergence then gives
 || H[h(r exp(i .))-u_r] ||_infinity
 <= (2/pi) integral_D sup_theta |K_r(theta,w)| dnu(w) -> 0.
The norm may first be interpreted as essential supremum; H of the smooth functions on each fixed level is continuous, so the same bound is an ordinary supremum. Finally H commutes with Poisson extension by Fourier multipliers, giving H[h(r exp(i .))]=P_r Hg. This proves
 ||H(u_r)-P_r Hg||_infinity -> 0.                         (2)
Substitute into (1) to obtain the announced decomposition, with E_r bounded in absolute value by half the norm in (2).

## 4. Global and local consequences

Write k=Hg in L². If k has a continuous representative, P_r k converges uniformly to it by the Poisson approximation theorem. Equations (1)-(2) then give uniform convergence of A_r to a continuous function. Conversely if A_r converges uniformly, then so does P_r k(t)-P_r k(0), by uniform convergence of M_r and the small remainder. Since P_r k has mean zero, the missing constants P_r k(0) are determined by the negative means of these differences and also converge. Thus P_r k converges uniformly to a continuous function; its L² limit is k, so this function is a continuous representative. The same reasoning using Arzela–Ascoli shows that equicontinuity of all near-boundary A_r is equivalent to this condition: any sequence has a uniformly convergent subsequence by boundedness after normalization at zero, and the L² identity gives the unique limit. Uniform convergence of the levels' y dx primitives is equivalent, since y dx+lambda=d(xy/2) and F has continuous boundary values.

For a fixed angle theta0, say k has an essential continuous limit there if there exists a finite number L such that for every epsilon>0 there is delta>0 with |k(theta)-L|<=epsilon for almost every theta within circular distance delta of theta0. This is a condition on the L² equivalence class. We claim it is equivalent to
 lim_(delta downarrow 0) limsup_(r upward 1)
  sup_(theta,phi within delta of theta0) |P_r k(theta)-P_r k(phi)|=0.       (3)
In one direction split the Poisson integral into the neighborhood where |k-L|<=epsilon a.e. and its complement. On a smaller neighborhood of theta0 the kernel for the complement is bounded by a constant times 1-r; its contribution tends uniformly to zero since k-L is integrable. This makes the oscillation small. In the other direction L² convergence P_r k->k supplies a sequence converging almost everywhere. For any desired epsilon, (3) bounds the pairwise differences on a fixed small angular interval by epsilon for all sufficiently large r. Passing along the a.e. convergent sequence gives essential oscillation of k there at most epsilon. On nested intervals these essentially bounded ranges are nonempty, have shrinking diameters, and lie in a fixed bounded interval once one small interval is selected (the L² function is finite a.e.). The nested essential range closures therefore determine one finite value L and yield the essential continuous limit. This proves the equivalence.

M_r is uniformly convergent to continuous M, and E_r vanishes uniformly. Hence (3) is equivalent to the local action-good criterion of PR110 for lambda and for y dx. Angle coordinates are converted to the common boundary parameter via the boundary homeomorphism. In particular this identifies the analytic locus of possible local action concentration, rather than just bounding its angular measure.

## 5. Exterior collar

Use the exterior chart F_ext(z) on the punctured disk, meromorphic with a simple pole at zero and continuous on the unit boundary, mapping onto the unbounded complementary domain (with infinity at zero). It is holomorphic away from the pole, with the usual reversed physical boundary orientation relative to the interior; reversing signs has no effect on local oscillation. Write F_ext(z)=c/z+G_0(z), where G_0 is holomorphic on the full disk and continuous on its closure. It need not be injective, but its Dirichlet energy is finite: on a fixed outer collar the energy of F_ext is finite by injectivity and bounded collar area, the pole derivative has finite energy there, and G_0 is analytic on the remaining compact disk. The proof of Sections 2-4 used injectivity only for finite energy, so it applies to G_0.

The boundary squared moduli differ by
 |F_ext(exp(i theta))|²-|G_0(exp(i theta))|²
   = |c|²+2 Re(conj(c) exp(i theta) G_0(exp(i theta))).
The Hilbert transform of this difference is continuous: the latter term is the real part of a holomorphic function continuous on the closed disk, so its conjugate, normalized at zero, is its continuous imaginary part. Thus the two boundary Hilbert transforms have identical essential-continuity loci.

Also the level action primitive of F_ext differs from that of G_0 by uniformly convergent continuous terms. Indeed using z=r exp(i theta), its action density minus that of G_0 is
 -|c|²/(2r²) + Re(conj(c)*(z² G_0'(z)-z G_0(z)))/(2r²)
 = -|c|²/(2r²) + partial_theta Im(conj(c) z G_0(z))/(2r²)
                       - Re(conj(c) z G_0(z))/r².
Integrating the angular derivative gives endpoint terms, and the other terms are ordinary integrals of uniformly convergent continuous functions as r->1. Consequently the local criterion and global equivalence hold for the physical exterior action with its own boundary squared modulus. For the common positively oriented boundary parameter reverse the exterior angular orientation as necessary.

## 6. Consequence for the square-peg obstruction

By PR110's paper-level mixed-side theorem, if every physical boundary point has an essential continuous limit of at least one of these two boundary Hilbert transforms at its corresponding conformal angle, then the Jordan curve is Liouville regular and has a square by Asano–Ike. Therefore a hypothetical square-free Jordan curve must have one boundary point where both of these specific L² boundary functions lack an essential continuous limit. This is an analytic reformulation of the two-sided concentration condition. It is not yet a contradiction: ordinary continuity of g does not by itself imply continuity of its Hilbert transform, and the two conformal angular coordinates are related by a possibly very irregular welding homeomorphism.

The new reduction separates a finite positive area measure (whose distribution is always continuous and uniformly approximated) from the potentially singular conjugate term. Future work should exploit the fact that both boundary data are the squared norm of the same embedded Jordan curve in two conformal coordinates. Merely proving finite conformal energy, or L² boundedness of the Hilbert transform, cannot establish the essential-continuity condition. We have not proved that such a double singularity is impossible or that it forces a square.

Supporting Lean additions in QuantitativeStability.lean formalize the radial flux identity in real coordinates and the scalar decomposition/concentration bounds. Poisson/Green formulas, Fourier kernels, integral estimates, essential-continuity equivalence and exterior analytic decomposition remain paper-level and require independent review. The use of Asano–Ike, Liouville regular Jordan curves (https://arxiv.org/abs/2609.11598), and PR110 is explicitly conditional on the stated external and earlier results; no full Lean proof or priority claim.
