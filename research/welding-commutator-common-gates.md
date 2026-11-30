# A welding commutator identity at common conformal gates

## 1. Notation and scope

Let Gamma be a Jordan curve and orient it positively with respect to its bounded complementary domain. Let F_i be an interior Riemann map of the unit disk and F_o the meromorphic exterior disk chart with a simple pole at zero, both continuously extended as boundary homeomorphisms. The common physical parameter is t=interior angle. On any local parameter interval I of length less than one period, use a continuous decreasing lift w of the exterior angle welding: F_i(exp(it))=F_o(exp(iw(t))). The lift is strictly decreasing because the exterior chart traverses the boundary in the opposite orientation. Define g_i=|F_i|² and g_o=|F_o|² on their respective boundary circles, and k_i=H g_i, k_o=H g_o, with the circular Hilbert transform convention of PR114.

The following result relates the two conjugates at common good endpoints. It does not assert the existence of such endpoints for a completely singular welding. It depends on the paper-level conformal action decomposition in PR114, whose hypotheses and proof must be reviewed separately.

## 2. Almost-everywhere gate sets

On each conformal angular circle define a good angle to satisfy both:

- its physical radial path has finite length on a fixed outer collar, say 1/2<=r<=1 (or a narrower fixed collar for the exterior);
- the angle is a Lebesgue point of the corresponding L² function k_i or k_o, with the precise Lebesgue representative used at that angle.

Each condition holds at almost every angle for the relevant angular Lebesgue measure. For radial length, injectivity gives finite Dirichlet energy on the bounded physical collar; since r is bounded below there, Fubini gives finite integral of |F'|² in r for almost every angle. Cauchy–Schwarz gives finite radial length. The Lebesgue differentiation theorem supplies the second condition. At such an angle the radial tail length tends to zero by absolute continuity of the length integral, and P_r k tends to the precise representative by the standard Poisson convergence theorem at Lebesgue points.

Denote the resulting sets by G_i,G_o and the common gate set by G=G_i intersect w^(-1)(G_o), defined locally in I. The separate full-measure assertions do NOT imply that G has full measure, or even is nonempty, for an arbitrary welding: two different harmonic measures can have disjoint full-measure sets. The statements below that use an anchor require G nonempty on I.

## 3. Exact sector comparison in the limit

Use the topological annular collar H(t,s) as in PR107, with negative s interior and positive s exterior. Fix a,b in G with a<b in the chosen local lift, and take arbitrary interior and exterior depths h_i,h_o tending to zero. The corresponding horizontal arcs are both traversed in increasing physical boundary order. Join their endpoints by the actual conformal radial segments through the common boundary points at a,b. These two bridges are rectifiable by the gate hypotheses, simple, and disjoint. Their lengths tend to zero; hence their integrals of lambda=(x dy-y dx)/2 tend to zero in the fixed bounded collar.

The four pieces form a rectifiable Jordan loop bounding the sector H([a,b] times [-h_i,h_o]). This uses the collar homeomorphism and the fact that the angular coordinates are matched at the fixed physical endpoints. Its orientation when traversing the inner horizontal arc forward, then the outward bridge at b, then the exterior arc backward, then the inward bridge at a, is clockwise: the annular sector is exterior to the inner positively oriented curve and is on the right along that arc. Green's theorem therefore gives
 A_i(a,b;h_i)-A_o(a,b;h_o)+J_b-J_a = -Area(sector),
where A_i,A_o are the horizontal lambda integrals in the common positive physical orientation, and J_a,J_b are the outward bridge integrals.

As both depths tend to zero, the sector area tends to the planar measure of the original boundary subarc gamma([a,b]). Indeed it is squeezed between closed collar sectors of symmetric depths min(h_i,h_o) and max(h_i,h_o), whose intersections as depth decreases are exactly that compact subarc. Continuity from above of finite planar measure proves the claim, without assuming the entire boundary has zero area. The radial bridges vanish in action. Consequently
 lim (A_i-A_o) = -Area(gamma([a,b])).                      (1)
In particular the action increments coincide in the limit for zero-area Jordan curves. The result holds for arbitrary jointly chosen depth sequences, provided the endpoints are fixed common gates. It makes no uniform assertion as the gate endpoints themselves vary with depth.

## 4. Boundary conjugate identity

By PR114, the interior action primitive on the angular lift is
 A_i(a,b;h_i)= [P_(1-h_i) k_i(b)-P_(1-h_i) k_i(a)]/4
                   + M_i(b)-M_i(a)+o(1),
with an error uniform over bounded angular intervals. The limiting area primitive M_i is absolutely continuous and has bounded variation on compact intervals: its density is the positive Poisson sweep of the finite Dirichlet energy measure. The term involving the full-period increment is handled by extending the primitive on the real angular lift.

For the exterior let F_o(z)=c/z+G_0(z). By PR114 the holomorphic part G_0 has finite Dirichlet energy and its area primitive M_G is absolutely continuous. The cross terms in the exterior action are explicitly
 -|c|²/(2r²) + (1/(2r²))*partial_theta Im(conj(c) z G_0(z))
                - Re(conj(c) z G_0(z))/r²
in the angular action density, z=r exp(i theta). The boundary Hilbert transform k_o differs from H(|G_0|²) by 2 Im(conj(c) exp(i theta)G_0(exp(i theta))), a continuous function. Its endpoint increment accounts for the integrated angular derivative term in the limit (the factor 1/r² tends to one uniformly). Thus an exterior area correction on the angular lift is
 M_o(theta)= M_G(theta)-|c|² theta/2
       - integral from 0 to theta of Re(conj(c) exp(i u)G_0(exp(i u))) du.
It is absolutely continuous and has bounded variation on compact intervals. The limiting decomposition is therefore
 A_o(a,b;h_o)= [P_(1-h_o) k_o(w(b))-P_(1-h_o) k_o(w(a))]/4
                   + M_o(w(b))-M_o(w(a))+o(1).
The decreasing limits of integration are intentional: they follow the same physical orientation as the interior arc. There is no additional sign change in the endpoint-increment formula.

Fix a common gate a0 in I and define a continuous boundary area primitive S on I by S(a0)=0 and S(b)-S(a)=Area(gamma([a,b])) for a<b. This is well-defined and nondecreasing: subarcs overlap only at endpoints of zero planar measure. It is continuous by finite measure continuity from above on shrinking parameter intervals and the fact that singletons have zero measure.

Let Q(t)=k_i(t)-k_o(w(t)) on G, using the precise gate representatives. For any pair of gates equation (1) and pointwise Poisson convergence give
 Q(b)-Q(a)=4*(M_o(w(b))-M_o(w(a))-M_i(b)+M_i(a)-S(b)+S(a)).
Hence on G,
 Q(t)=B(t),
 B(t)=Q(a0)+4*(M_o(w(t))-M_o(w(a0))-M_i(t)+M_i(a0)-S(t)).
The correction B is continuous and of bounded variation locally on I: M_i,M_o,S have bounded variation on compact intervals, and composition with the monotone homeomorphism w preserves bounded variation. The correction S is identically zero when Gamma has zero planar measure.

This is a common-gate commutator formula; it is not an assertion of equality of arbitrarily selected representatives at non-gates.

## 5. One-way and two-way transport of local continuity

Suppose the monotone welding w is locally absolutely continuous on I, equivalently it maps angular null sets in I to null sets in w(I). Then w(G) has full measure in w(I): the complement is contained in the null bad exterior angles and the image of the null bad interior angles. In particular G is nonempty and the common-gate identity holds at almost every exterior angle. If k_i has an essential continuous limit at t* in I, its values at EVERY interior Lebesgue point sufficiently near t* are close to that limit. Indeed an a.e. bound on a fixed open neighborhood transfers to all Lebesgue-point values in that neighborhood by the averaging definition of the representative. Since B and w are continuous, the commutator identity now shows that k_o has an essential continuous limit at w(t*). This argument only uses one-way preservation of null sets; it does not assume w inverse is absolutely continuous.

Conversely, if w inverse is locally absolutely continuous, then G has full interior measure and exterior essential continuity at w(t*) implies interior essential continuity at t*. Thus for a locally bi-absolutely-continuous welding the two essential-continuity loci coincide at the matching physical points. On such an interval the two conjugate functions differ by a continuous BV correction after welding, with equality of their precise representatives on the common gates. For global bi-absolute continuity the same conclusion follows everywhere using overlapping local lifts.

The formula also implies same-sign transfer of a nonvanishing conjugate increment between common gates whose parameter separation tends to zero, since their increment discrepancy equals a B increment tending to zero on any fixed compact subinterval. If |k_i(b)-k_i(a)|>=c>0 and the B increment has magnitude <=c/2, the exterior conjugate increment in the common order has the same sign and magnitude >=c/2. The converse transfer is immediate. This concerns boundary representatives, not all level-circle excursions at varying radii.

## 6. Consequence for the global research strategy

Together with PR110 and PR114, local action-goodness on either side is transported to the other side under the corresponding one-way null-set hypothesis. Under global bi-absolute continuity, switching between the two conformal sides does not enlarge the pointwise action-good locus; both are good or both bad at the same physical point. This is a restriction on the mechanism of a mixed-side proof, NOT a proof of squares for every bi-absolutely-continuously welded curve.

For a hypothetical square-free curve, which has zero planar measure by the elementary positive-area square argument, the commutator has no boundary-area term. At any common gates the remaining correction is continuous BV. But without a hypothesis on welding, the common gate set may be too small to control the essential continuity or the level-circle concentrations on either side. Neither absolute continuity of an arbitrary welding nor the presence of suitable common gates on every arc has been proved. Even with bi-absolute continuity, simultaneous singularities are not excluded. The actual unresolved problem is to rule out, control, or exploit such paired singularities using the embedded Jordan geometry.

Supporting Lean declarations in ConfigurationDefects.lean check the algebraic commutator identity and the continuity-error and sign-transfer inequalities. The analytic gate sets, Green comparison, area convergence, exterior correction and measure transport remain paper-level and require independent review. No complete Square Peg proof or literature-priority claim is made.
