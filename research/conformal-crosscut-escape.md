# Narrow conformal crosscuts and local escape geometry

## 1. Scope

This paper-level result strengthens the semicircle near-return localization in PR118. Instead of controlling only the distance between opposite conformal boundary endpoints, we use the actual length of an embedded crosscut in the complementary domain. We obtain a geometric one-sided escape condition sufficient for action-goodness. The square-existence consequence relies on the earlier paper-level criteria PR110, PR114 and PR117, and the external Asano–Ike Liouville regularity theorem (arXiv:2609.11598). Neither a general Square Peg theorem nor literature priority is claimed.

Let Omega be one of the two complementary domains of a Jordan curve Gamma. Use its disk conformal chart F, with the pole at zero if Omega is the unbounded exterior, and write f(t)=F(exp(it)). Restrict all constructions to a sufficiently small closed collar avoiding the pole. For 0<u<delta let d_t(u), q_t(u) and D_t(u) denote respectively the maximum distance from f(t) to f(t±u), the distance between f(t±u), and their squared-distance imbalance, as in PR118.

## 2. Crosscut length energy

In the upper half plane Cayley chart phi_t(z)=exp(it)*(1+i*z)/(1-i*z), put G_t=F composed with phi_t. Let x=tan(u/2). The upper semicircle |z|=x, Im z>=0 maps to an embedded crosscut J_t(u) with endpoints f(t-u),f(t+u) and otherwise in Omega. Its length L_t(u) is finite for almost every u by polar Fubini and the Cauchy–Schwarz estimate
 L_t(u)^2 <= pi*x²*integral_0^pi |G_t'(x exp(i v))|² dv.
Indeed the image arc is continuous at its endpoints; if the integral is finite, its derivative is integrable and its total length is the integral of speed, by truncation away from the endpoints. The length is a measurable extended-real function (it can also be expressed as a supremum of continuous polygonal lengths using rational angular subdivisions). Integrating in x and using du/u<=dx/x and injective area change of variables gives the stronger form of PR118's estimate:
 integral_0^delta L_t(u)^2 du/u <= pi*E_t(delta),                 (1)
where E_t(delta) is the area of the image of the corresponding open upper half disk. Uniform collar continuity implies E(delta)=sup_t E_t(delta)->0 as delta->0. We always have q_t(u)<=L_t(u).

By Jordan separation, the crosscut cuts off a component C_t(u) of Omega adjacent to the boundary interval [t-u,t+u], the conformal image of the open upper half disk of radius x. In the exterior this image is bounded because the half disk avoids the pole. The boundary of this component consists of the crosscut and the corresponding boundary arc. One can see this directly in the disk collar or by applying the Jordan separation theorem to their union. Any continuous path in Omega from a point in C_t(u) to a point outside its closure must meet the interior of J_t(u), as the other boundary portion lies in Gamma. The whole cap closure shrinks uniformly in physical diameter as delta decreases to zero.

## 3. Concentration occurs at narrow crosscuts

The reverse triangle inequality gives |D_t(u)|<=2*d_t(u)*q_t(u)<=2*d_t(u)*L_t(u). On the set L_t(u)>=k*d_t(u), for k>0, this is bounded by 2*L_t(u)^2/k. Since the conjugate Poisson kernel Q_r satisfies 0<=Q_r(u)<=2/u on (0,pi), (1) gives
 (1/(2pi))*integral_{L_t(u)>=k*d_t(u),0<u<delta} Q_r(u)*|D_t(u)| du
 <= 2*E(delta)/k.                                                (2)
Exceptional infinite-length radii are null and do not affect the integrals.

Suppose a canonical sequence exhibits a nonvanishing signed-action concentration. By PR117 select t_n, delta_n->0 and r_n->1 with the absolute signed near integral at least c>0. Put k_n=sqrt(E(delta_n))>0. Equation (2) shows that the absolute contribution outside L_(t_n)(u)<k_n*d_(t_n)(u) tends to zero. Hence the signed contribution over finite-length crosscuts satisfying the strict narrowness condition has magnitude at least c/2 for all large n. In particular choose u_n in that set. Write J_n=J_(t_n)(u_n), L_n=length J_n, d_n=d_(t_n)(u_n)>0 and p_n=f(t_n). Then L_n/d_n->0, and both J_n and the whole cap closure approach the same limiting physical boundary point along the concentration subsequence. This is stronger than merely q_n/d_n->0: the near-return endpoints are joined by an actual short path on the specified complementary side.

For the endpoint a_n attaining distance d_n from p_n, every point z of J_n lies at distance <=L_n from a_n. Thus dist(p_n,J_n)>=d_n-L_n. Choose x_n inside C_(t_n)(u_n) with |x_n-p_n|<=d_n/4, possible since p_n is in its boundary. For large n L_n<=d_n/4. Then
 dist(x_n,J_n)>=d_n/2.
Every rectifiable path in Omega from x_n to a point outside the cap closure must meet J_n at some first crossing z. Its length s up to z is at least d_n/2, whereas dist(z,Gamma)<=L_n/2, since a nearer endpoint along J_n has arclength distance at most L_n/2. Consequently
 s/dist(z,Gamma)>=d_n/L_n -> infinity.                           (3)
The conclusion holds for every such escape path. It does not bound its absolute length away from zero, since d_n itself vanishes. For the exterior, the destination may be any fixed physical point sufficiently far from the limiting cap.

## 4. A local one-sided carrot condition implies action-goodness

Fix p in Gamma. Say Omega has a local uniform escape-carrot property at p if there are rho>0 and C>0 such that for every x in Omega intersect B(p,rho), there is a rectifiable path in Omega starting at x and reaching the complement of B(p,rho), with the following condition up to its first exit from the ball. Parameterize it by arclength s from x; at every point y on that initial path segment require
 s <= C*dist(y,Gamma).
There is no requirement on its subsequent path, or on short paths connecting arbitrary pairs of points in Omega. This is a local sufficient geometric property, of the usual John-domain carrot type. The property is stronger than mere accessibility of p; it is uniform over nearby starting points.

For t in a fixed sufficiently small angular neighborhood of the angle corresponding to p, and every sufficiently small delta, the cap closures of Section 2 lie strictly inside B(p,rho), by collar continuity. For every finite-length J=J_t(u) with 0<u<delta, take any x inside its cap. The path furnished by the carrot property must leave the cap through an interior point z of J before leaving B(p,rho). At the first such crossing,
 |x-z|<=s<=C*dist(z,Gamma)<=C*L_t(u)/2.
Let x approach f(t) from within the cap. The distance from z to each endpoint of J is at most L_t(u), so for both signs the triangle inequality and passage to the limit give
 d_t(u)<= (C/2+1)*L_t(u).
This uses a possibly different escape path for every x, which is harmless because the inequality is uniform. The squared chord imbalance is therefore at most (C+2)*L_t(u)^2. Integrating with (1) gives
 integral_0^delta |D_t(u)| du/u <= pi*(C+2)*E(delta) ->0
uniformly for t in the fixed angular neighborhood. The absolute weighted imbalance criterion of PR117 holds there, so p is action-good on this complementary side.

**Paper-level sufficient condition for squares:** if every boundary point has the local uniform escape-carrot property in at least one of its two complementary domains, allowing the side, radius and constant to depend on the point, PR110 implies Liouville regularity and hence square existence. This need not require a globally chosen side. In particular a bounded interior John domain satisfies the local property at every boundary point: choose a John center x0 in the domain, take rho less than its distance from p, and use the usual arclength John paths to x0. The identical reasoning applies to an exterior domain with such paths to a fixed exterior point locally at its boundary. This deduction does not assert that this class is new in the square-peg literature.

## 5. Two-sided obstruction on the original domain

For a hypothetical square-free curve PR111 supplies, for any prescribed pair of canonical depth sequences, simultaneous concentration near one physical point along a subsequence. Apply Sections 2-3 to each side separately. In each complementary domain there are cap components converging to that point, bounded by actual short crosscuts whose lengths are negligible relative to the trapped excursions. Each has a starting point from which every escape path has an arclength-to-boundary-clearance ratio tending to infinity at the crosscut. In particular the local uniform escape-carrot property must fail on both sides at the common concentration point. This also follows logically from the sufficient criterion in Section 4, but the crosscut argument gives explicit geometric witnesses in the original domains, rather than only bad paths on approximants.

This does not prove that the two sides' caps are nested together, that they have the same boundary endpoints, or that their diameters are comparable. Nor is any arbitrary Jordan complementary domain known to satisfy the local escape-carrot property. Ordinary narrow necks do not themselves force squares. The next meaningful task is to exploit the simultaneous signed action and the relative positions of actual crosscut caps on the two sides, not simply to classify arbitrary John domains. No positive absolute square-size lower bound follows from shrinking caps.

## 6. Verification

Supporting Lean additions in ConformalSignedArea.lean verify the triangle-inequality escape-distance bound, scalar carrot bound, squared-imbalance estimate and escape-ratio inequality. The conformal semicircle integral estimate, cap topology, path construction and Liouville regularity deductions are paper-level arguments needing independent review. The general conjecture remains unresolved.
