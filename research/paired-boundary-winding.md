# Paired winding on the original boundary from conformal action

## 1. Scope and statement

Assume Gamma is a zero-planar-area Jordan curve (the positive-area case already contains squares by the translation argument). Use the conformal action reduction of PR114, the centered conjugate formula of PR117, and the crosscut length energy estimate of PR119. Suppose a sequence of canonical levels on one complementary side has nonvanishing signed-action concentration. Then, along a subsequence, there are pairs of disjoint subarcs of the ORIGINAL boundary, in shrinking physical neighborhoods, whose chord-closed winding functions are integrable and have simultaneously large winding of the same sign about a common point when both arcs are oriented away from the conformal pivot. Quantitatively, if rho_n is a containing disk radius tending to zero, the common winding magnitude is bounded below by a fixed positive constant times rho_n^(-2). No monotonicity of the radius or lifted argument, no affine coil law, and no square-existence conclusion is asserted from this winding alone.

This strengthens mere crosscut multiplicity by producing winding on two original boundary flanks rather than on unrelated approximations. The deductions are paper-level and depend on earlier paper-level results. No priority claim.

## 2. Half-disk coordinates and selecting the two short end crosscuts

Use G_t=F composed with the Cayley chart phi_t(z)=exp(it)*(1+i z)/(1-i z), on the upper half disk of radius X=tan(delta/2). The physical boundary pivot is p=G_t(0); the opposite boundary endpoints at radius x are G_t(-x),G_t(x), corresponding to angular offsets u=2 atan x. In the exterior choose the collar small enough to avoid the pole. In the following calculations omit t, and put
 D(x)=|G(-x)-p|²-|G(x)-p|²,
 d(x)=max(|G(-x)-p|,|G(x)-p|),
 L(x)=length of G on the upper semicircle of radius x.
Let E be the physical open half-disk area and rho a positive containing radius about p for its image and closure. Along the concentrating sequence of PR117, X_n->0, E_n->0 and rho_n->0 by uniform collar continuity. By the direct polar calculation of PR119, before changing variables to u,
 integral_0^X L(x)^2 dx/x <= pi E.
Also |D(x)|<=2d(x)L(x).

The normalized near conjugate integral extracted by PR117 is
 I=(1/pi)*integral_0^X w_r(x) D(x) dx/x,
 w_r(x)=4r x²/(((1-r)²+(1+r)² x²)*(1+x²)).
This follows by substitution u=2 atan x in Q_r(u)du/2. For 0<r<1 the function w_r is between 0 and 1, vanishes at x=0, and is unimodal: differentiating in y=x² gives the sign of (1-r)²-(1+r)² y². Thus every positive superlevel set in (0,X) is an interval with strictly positive lower endpoint, possibly ending at X. The weighted integral is absolutely convergent for fixed r (D is bounded and w_r=O(x²) as x->0).

On a subsequence choose sigma in {+1,-1} with sigma I>=c>0. Layer cake and signed Fubini show that some positive superlevel interval (a,b) of w_r has
 integral_a^b sigma D(x) dx/x >= pi*c/2.
Indeed otherwise the integral over superlevel parameters s in (0,1) is at most pi*c/2, contradicting the weighted lower bound pi*c. Endpoint conventions are immaterial.

Let k=sqrt(E)>0, and call a radius narrow if L(x)<k*d(x) and L(x) is finite. The unweighted absolute integral outside narrow radii is at most 2*pi*E/k, since |D|<=2 L²/k there (the infinite-length radii are null). Hence for large n this loss is arbitrarily small, independently of the selected interval. The narrow set within (a,b) must have positive measure. Trim to two radii x_1<x_2 in that set close to its essential infimum and supremum (choose from the set outside its null exceptional points). The remaining narrow mass outside [x_1,x_2] can be made arbitrarily small in absolute value, by integrability on the fixed interval a>0 and continuity of its indefinite integral. All non-narrow mass removed has absolute integral <=2*pi*sqrt(E). Thus for sufficiently large n choose such endpoints with
 integral_(x_1)^(x_2) sigma D(x) dx/x >= pi*c/4.                 (1)
Both end crosscuts are rectifiable and have length L_i<=sqrt(E)*rho. Their endpoints are distinct, and x_1>0. This selection does not assert they are in the same physical radius band or their necks coincide.

## 3. Polar action and uniform radial transfer

For a fixed pivot write lambda_p=(1/2) Im(conj(z-p) dz). Holomorphicity gives partial_theta G=i*x*partial_x G. At almost every x the angular semicircle has integrable speed, so integrate the angular derivative of |G-p|² from theta=0 to pi, using continuity at endpoints and truncation. One obtains
 D(x)=-4*x*integral_0^pi lambda_p(partial_x G(x exp(i theta))) dtheta.
For theta strictly between 0 and pi define the outward ray action
 A(theta)=integral_(x_1)^(x_2) lambda_p(partial_x G(x exp(i theta))) dx.
Since x_1>0 and the half-disk conformal energy is finite, Cauchy–Schwarz gives absolute integrability of this action density over the rectangle in (x,theta); in polar energy use the weight x, with integral dx/x finite on the interval. Fubini and (1) imply that the angular average of -sigma A(theta) is at least c/16.

For any two interior angles theta,phi, their two ray arcs and two pieces of the end semicircles bound a simple rectifiable Jordan sector in the original complementary domain. Apply Green's theorem:
 |A(theta)-A(phi)| <= E + rho*(L_1+L_2)/2.
The bound is uniform in both angles; each radial arc is smooth on the compact interval away from the real axis, and the end crosscuts are rectifiable by selection. The right side tends to zero. With tau=-sigma, for every theta in (0,pi) and all sufficiently large n,
 tau A(theta)>=c/32.                                           (2)
Thus the action is not confined to a single exceptional ray.

Let P_theta be the oriented ray from x_1 to x_2 followed by its straight closing chord. Its winding function w_theta(z) is the integer index off its image, defined arbitrarily as zero on its image (a null set). For a rectifiable closed curve supported in a disk of radius rho, the winding function is integrable with
 integral |w| dArea <= 2*rho*length(curve).
Indeed the absolute index kernel is bounded by (1/(2*pi))*integral_curve |d zeta|/|zeta-z|, and the support of the winding function lies in the disk. Integration of the kernel in the disk is bounded by the integral over B(zeta,2*rho), namely 4*pi*rho. Also integral w dArea=integral lambda_p along the closed curve. For completeness, Fubini applies by the same bound, and the complex integral of 1/(zeta-z) over the disk centered at p is pi*conj(zeta-p) for zeta in that disk (integrate on circles about p using the geometric series inside and outside |zeta-p|). This gives the signed-area formula, including for self-intersecting chord closures. The closing chord contributes at most rho² in absolute action since its length is at most 2*rho. Thus (2) gives
 tau*integral w_theta dArea >= c/64                             (3)
for all sufficiently large n.

## 4. Transfer to the actual two boundary flanks

For each fixed n define the two outward boundary arcs
 gamma_+(x)=G(x), gamma_-(x)=G(-x), x_1<=x<=x_2.
They are disjoint embedded subarcs of Gamma since their two real parameter intervals are disjoint and the conformal chart extends injectively on the collar. They need not be rectifiable. Close each by its own straight chord, obtaining continuous closed loops with winding functions w_+,w_- defined off their images. Their images have zero area by the zero-area hypothesis on Gamma and the straight chords.

We prove w_theta -> w_+ in L¹ as theta down to 0, and w_theta -> w_- as theta up to pi. For the first limit compare the boundary flank and the ray with the two short endpoint pieces of the end semicircles. These four pieces bound a Jordan sector (image of the corresponding closed polar rectangle, with disjoint edges), possibly nonrectifiable on the boundary flank. Its index is 0 or ±1. Its open interior area tends to zero by conformal area change of variables and continuity from above on the shrinking open angle wedges, whose intersection in the original domain is empty. Its boundary has area zero: the original flank lies on Gamma and the other edges are rectifiable. Therefore its index L¹ norm tends to zero.

Index additivity for concatenated continuous paths now compares the chord-closed ray and chord-closed boundary flank: their winding difference is the index of that Jordan sector plus the index of a closed residual loop using the two endpoint pieces and the two straight closing chords, with orientations chosen to cancel the sector edges. This identity holds off all images involved, hence a.e. The residual loop splits into a straight-edged quadrilateral with the same four endpoints and two small loops consisting of an endpoint piece and its straight chord (split by adding the two opposite-oriented copies of these short chords). Each endpoint piece length tends to zero as theta approaches 0, because the two selected full end semicircles are rectifiable and their parametrizations continuous and absolutely continuous in arc length. Each small loop lies in a disk of radius at most the piece length and has total length at most twice that length, so the preceding absolute winding bound makes its L¹ norm tend to zero. The quadrilateral has winding magnitude at most two (decompose into two oriented triangles). As theta approaches 0 its two corresponding pairs of vertices coalesce and its edges uniformly approach the common closing chord or a singleton. For every point outside the limiting chord its index is eventually zero, by uniform convergence to the chord traversed forward and backward and homotopy invariance of index off the point. Dominated convergence on the fixed containing disk shows its winding L¹ norm tends to zero. The same proof works at theta approaching pi.

In particular the original boundary flank winding functions are integrable, even though the flanks need not have finite length: the index decomposition expresses each as the sum of an integrable ray index, a Jordan-sector index and a rectifiable residual-loop index. Passing (3) to the L¹ limits shows
 tau*integral w_+ dArea >= c/64,    tau*integral w_- dArea >= c/64. (4)
This passage is crucial. Mere uniform convergence of loops would not suffice for signed winding integrals.

## 5. Both original flanks wind strongly around a common point

Compare the two boundary flanks directly, using the two full end crosscuts. Their four sides bound the image of the closed upper half annulus x_1<=|z|<=x_2. It is a Jordan disk by injectivity on the collar; its open interior has area <=E and its boundary area is zero. The two flanks are both oriented outward in x, so their difference forms part of the oriented boundary of this disk. As before, add the closing chords and use index additivity:
 ||w_+-w_-||_1 <= E+||w_res||_1.
The residual loop consists of the two selected end crosscuts and the two straight chords. Its length is at most L_1+L_2+4*rho, and it lies in the disk B(p,rho). Thus
 ||w_+-w_-||_1 <= E+2*rho*(L_1+L_2+4*rho) -> 0.               (5)
This estimate does not require the two crosscut necks to be in the same small cluster relative to rho. All curves used in the index comparison have null images; no assertion about indices at points on the paths is needed.

For real a,b one has max(a,0)-|a-b|<=min(max(a,0),max(b,0)). Apply this with a=tau*w_+, b=tau*w_-. Equations (4)-(5) give, for sufficiently large n,
 integral min((tau*w_+)^+,(tau*w_-)^+) dArea >= c/128.
Here x^+=max(x,0). Both winding functions vanish outside the containing disk of area pi*rho². Therefore there exists a point z_n in that disk, outside Gamma and both closing chords (all null sets), with
 tau*w_+(z_n)>=c/(256*pi*rho²),  tau*w_-(z_n)>=c/(256*pi*rho²).  (6)
Indeed if the common positive minimum were smaller everywhere outside null sets, its integral would be <=c/256. The two winding integers share the same sign and diverge in magnitude as rho->0. For each actual boundary flank the continuously lifted argument about z_n changes by 2*pi times its chord-closed index minus the argument increment of the closing chord. A straight chord avoiding z_n has argument increment in [-pi,pi]. Thus both outward flanks have large signed net argument change about the same point, not just large total variation. In the original cyclic orientation one flank is traversed in reverse, so the two signed changes oppose one another in that orientation, consistent with a paired incoming/outgoing winding geometry.

For a hypothetical square-free curve PR111 supplies concentration on both complementary sides near a common boundary point. Apply this theorem separately: both sides yield pairs of actual disjoint boundary subarcs with common-center high winding, but the two selected centers or pairs need not be identical, and no alternation between those two families is proved.

## 6. Additional logarithmic modulus criterion (completes earlier energy calculation)

This independent sufficient criterion records the improvement previously suggested from the same semicircle energy bound. Suppose on one fixed closed-collar angular neighborhood the conformal map has a uniform modulus of continuity omega(h)<=C/(log(e/h))^alpha for small h (including interior collar points relative to the corresponding boundary pivot). Use the half-disk radii X_j=exp(-2^j), so integral_(X_(j+1))^(X_j) dx/x=2^j. On such a shell the pivot distances are at most B_j=omega(2X_j), and the image area of the full containing half disk is at most pi*B_j². Cauchy–Schwarz and the crosscut length energy bound give
 integral_(X_(j+1))^(X_j) |D| dx/x
 <= 2*B_j*sqrt(2^j*pi*E_j) <= 2*pi*2^(j/2)*B_j²,
where E_j is that containing area. This is summable uniformly in the pivot when alpha>1/4, since B_j=O(2^(-alpha*j)). Its tail vanishes uniformly. As du/u<=dx/x, the absolute centered chord tail criterion of PR117 follows. The same calculation works at alpha=1/4 if the modulus has an additional factor (log log(e^e/h))^(-beta) with beta>1/2, since the shell bound is then O(j^(-2*beta)). This is a sufficient logarithmic modulus estimate, not a necessity or a sharpness claim. If every physical boundary point has such a local modulus on at least one side, PR110 gives Liouville regularity and the square-existence implication of Asano–Ike (arXiv:2609.11598). No claim of novelty relative to the literature; the calculation is an improvement over the earlier square-Dini sufficient estimate in our project.

## 7. Verification and remaining gap

The paired-winding result supplies genuine common-center net winding on two flanks of the original zero-area Jordan curve. It does not guarantee monotone lifted arguments, radial ordering relative to the common center, a fixed winding law, or a connector contained in any prescribed annulus. In particular the earlier exact-square results for explicit coil laws cannot yet be applied to arbitrary such pairs, and a square in a shrinking rescaled limit would not alone prove a nondegenerate square in the original curve. The next task is to control the geometry of these actual paired winding arcs sufficiently to apply an exact-square existence mechanism, or find a counterexample to a proposed mechanism. The general Square Peg Conjecture remains unresolved.

Lean additions in SignedContact.lean verify the scalar polar Cauchy–Riemann action identity, action-error transfer, common positive-part estimate and inverse-area multiplicity rearrangement. The crosscut selection, layer cake, Green comparisons, winding index integrability and boundary transfer, conformal geometry, logarithmic modulus calculation and external results remain paper-level and need independent review. No full Lean proof or priority claim is made.
