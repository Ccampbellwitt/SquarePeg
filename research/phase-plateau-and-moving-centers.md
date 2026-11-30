# Plateau phase certificates and the moving-center obstruction

Two independent paper-level results. The first handles some continuous phase profiles with identically vanishing alternating quarter-turn harmonic. The second shows why concentration of signed winding, even on one fixed Jordan curve, does not by itself imply an infinitely winding arc around a fixed point.

## 1. Quarter-periodic phase with a plateau

### Theorem

Let s(theta)>0 be continuous on an infinite tail, tend to zero, and satisfy strict nesting s(theta+2pi)<s(theta). Suppose theta*s(theta)^p-a(theta)->0 for p>0, where a is positive, continuous, nonconstant, pi/2-periodic, and constant on a nontrivial interval. Then the actual spiral sqrt(s(theta))*exp(i theta) contains exact nondegenerate squares of diameter comparable to sqrt(e) at every sufficiently small scale e>0. This uses the exact membership interpolant of PR93; no differentiability or amplitude bound on a is assumed.

### Proof

Put g=log a. Choose a maximal closed plateau [l,b] of positive length, with g=g0 there. Nonconstancy and periodicity make it bounded, and there are points arbitrarily close to b from the right with g different from g0 (otherwise the plateau could be extended). Choose alpha>0 smaller than both (b-l)/4 and pi/8. Put x=tan alpha, so 0<x<1. Use the normalized square vertices W_j=e^(it)*(x+i^j), j=0,1,2,3. Their phase arguments, modulo pi/2, are t,t-alpha,t,t+alpha respectively. The first, second and third vertices have squared radii (1+x)^2, 1+x², (1-x)^2; the fourth has squared radius 1+x².

Set t1=b-alpha. Select 0<delta<alpha/2 with g(b+delta)!=g0 and put t2=t1+delta. Throughout [t1,t2], the first three phase arguments, reduced by the appropriate quarter turns, lie strictly inside [l,b]. The fourth phase at the two endpoints is b and b+delta, with distinct g-values. Its squared radius at the reference shape is independent of t. Therefore the fourth log leading value differs at t1 and t2.

Now allow the first three squared radii r0,r1,r2 to vary independently near their reference values. Set
 m=(r0+r2)/2, u=(r0-r2)/2, v=r1-m,
 q²=(m+sqrt(m²-u²-v²))/2, q>0,
 C=(u+i*v)/(2*q).
The square W_j=e^(it)*(C+q*i^j) has squared radii r0,r1,r2,r0+r2-r1. At the reference shape the discriminant is (1-x²)^2>0, q=1 and C=x. Thus all four radii remain positive and the square parameters depend continuously on the independent radii near the base point. All vertex arguments have continuous local lifts. By compactness of the orientation interval, a sufficiently small closed box of the first three radii keeps the first three reduced phases strictly inside the plateau throughout the box.

Write L_j=g(arg W_j)-p*log(|W_j|²) for the leading log phase values. On the plateau the first three outputs are exactly L_j=g0-p*log(r_j). Use independent coordinates z_j=L_j, j=0,1,2, choosing r_j=exp((g0-z_j)/p). Take a sufficiently small closed box of z_j around their reference values. On the three corresponding face pairs the first three residuals from their reference targets have strict opposite signs. At the reference z the fourth log value L_3 differs between t1 and t2. Choose its target strictly between those two values. Shrink the z-box, if needed, so by continuity L_3 retains strict opposing signs relative to this target on the two entire orientation faces. We have a robust four-coordinate degree box for the leading log samples. This argument does not depend on the signs or derivatives of the phase away from the plateau.

As in PR93, use the exact angle-count field T(r,phi) to define E_e,j=e^p*(T(e*|W_j|²,arg W_j)-arg W_j). These converge uniformly to exp(L_j) on the fixed box. The limits are bounded away from zero, hence their logs converge uniformly. Exponentiate the four log targets and round in the original lattice 2pi*e^p*Z^4, then take logs of the positive rounded targets. All strict face signs persist for small e. Poincare-Miranda gives an exact zero; by the interpolation membership characterization all four physical vertices sqrt(e)*W_j lie on the original spiral. The diameter 2q*sqrt(e) is positive and comparable to sqrt(e).

The theorem applies to nonconstant continuous eighth-periodic or quarter-periodic plateau profiles, including a Cantor staircase reflected on a half period and extended periodically. Such singular phases may have zero derivative almost everywhere and H_g identically zero. This is a new sufficient condition, not a theorem for every continuous phase: profiles without plateaus, and general nonsymmetric phases, are still not covered by this argument.

## 2. Moving-center concentration on a fixed Jordan curve

### Proposition

There exists a zero-area Jordan curve Gamma with subarcs I_n of diameters tending to zero whose chord-closed paths have signed winding areas of absolute value exactly 5pi/8 and winding numbers about suitable centers tending to infinity in absolute value. Nevertheless no point of Gamma admits a one-sided approaching subarc with unbounded lifted polar argument about that point.

This is a counterexample to an intermediate geometric implication, not to the Square Peg Conjecture. It also does not establish that every sequence of smooth approximations must have concentrated winding.

### Explicit construction

For n>=1 let c_n=2^(-n) on the real axis, R_n=c_n/8, N_n=R_n^(-2) (a positive integer at least 2), and b_n=3R_n²/(8pi*N_n)>0. The closed disks centered at c_n with radius R_n are pairwise disjoint, lie in the right half-plane, and accumulate only at 0.

Inside disk n construct a paired spiral arc, described relative to c_n. Its inward track has squared radius
 s_in(theta)=R_n²-b_n*theta, 0<=theta<=2pi*N_n,
 and point sqrt(s_in(theta))*exp(i theta). It begins at the right boundary point and ends at radius R_n/2 on the positive ray. The outward track is
 s_out(phi)=R_n²-b_n*phi-b_n*pi, -pi<=phi<=2pi*N_n,
 traversed with phi decreasing from 2pi*N_n to -pi. It starts at radius sqrt(R_n²/4-b_n*pi)>0 on the positive ray and ends at the left boundary point. Join the two inner endpoints by the radial segment along the positive ray.

Both tracks have strictly monotone radii as functions of their lifted angles and are individually embedded. If a point belonged to both tracks, their angles would differ by an integer multiple of 2pi and equality of squared radii would give theta-phi=pi, contradiction. The joining radial segment meets the tracks only at its endpoints: all earlier hits of the positive ray on the inward track have squared radius at least s_in(2pi*N_n)+2pi*b_n, and those of the outward track at least s_out(2pi*N_n)+2pi*b_n>s_in(2pi*N_n). Both tracks and the join are inside the open disk except for the two specified boundary endpoints. Thus the paired coil is a simple piecewise smooth arc joining the two diameter endpoints.

Replace each interval [c_n-R_n,c_n+R_n] of the real segment [0,1] by this paired coil, traversed from left to right. Reparameterize each coil homeomorphically over its replacement interval. Keep the identity parametrization on the complement. This gives a continuous injective arc from 0 to 1: distinct disks are disjoint, coil interiors avoid the unmodified segment outside their own disk, and continuity at the only accumulation point 0 follows from c_n+R_n->0. Close it with the three straight sides from 1 to 1-i to -i to 0, which avoid the top arc except at its endpoints. The resulting Gamma is Jordan. It has zero planar measure because it is a union of countably many smooth compact arcs and a subset of the original real segment. In fact the four rectangle corners already form an inscribed unit square.

### Concentrated signed winding

Take the inward track alone as I_n, ignoring its reversed traversal in the full left-to-right arc when choosing the sign. It is contained in disk n, so diam(I_n)<=2R_n->0. Close it by the radial chord along the positive ray, which avoids the center. Its winding number about c_n is N_n, and its signed winding area (the integral of winding number over the plane, equivalently the polar signed-area line integral for this piecewise smooth closed path) equals
 (1/2)*integral_0^(2pi*N_n) s_in(theta) dtheta
   = (2pi*N_n)*(R_n²+R_n²/4)/4
   = 5pi/8.
The radial closing chord contributes zero in centered polar coordinates. The center c_n need not lie on Gamma; this is allowed in the winding concentration reduction. The inward track is a finite affine squared-radius spiral, so PR82 even excludes squares on that individual track.

### No infinite winding about a fixed point of Gamma

At any point P!=0 on Gamma, a sufficiently small neighborhood meets only finitely many of the coil pieces, and the Jordan parametrization locally approaches P on finitely many regular smooth pieces with one-sided nonzero tangent at the endpoint if P is a joint. In particular on either approaching side the secant direction (gamma(t)-P)/|gamma(t)-P| has a limit, so its continuous lifted argument is bounded sufficiently close to P. The smooth spiral tracks have nonzero velocity since the radius is positive and their angular parameter derivative is nonzero. The radial connectors and straight segments also have nonzero velocity. At P=0 the top arc is contained in the open right half-plane away from its endpoint, so its argument has a lift in (-pi/2,pi/2); the other approaching side is the straight vertical segment. Thus no point has a one-sided approach of unbounded winding. A point outside Gamma cannot be a limit of an approaching subarc since Gamma is compact.

Consequently even intrinsic, fixed-curve concentration on shrinking subarcs does not force a fixed-center infinite spiral. A proof based on concentration needs additional information, possibly cancellation or interaction of the outgoing tracks with the incoming tracks, or global topology. The construction does not refute the stronger necessary condition involving every approximating sequence from PR76; we have not verified that quantifier here.

## Verification and next steps

Supporting Lean additions in QuantitativeStability.lean verify the three-radius coordinate identities, half-turn versus integer-turn separation, and the constant signed-area arithmetic. The plateau degree proof, geometric embedding, and winding integral argument are paper-level and require independent review. No full Lean proof, literature priority, or solution of the general Square Peg Conjecture is claimed. The moving-center example suggests returning to global interaction between incoming and outgoing winding, rather than expecting a single fixed-center spiral to arise from concentration alone.
