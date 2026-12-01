# Matched crosscuts and the paired welding energy obstruction

## 1. Statement and conventions

This paper-level result combines the crosscut-length energy estimate of PR119 with an opposite-side crosscut having exactly the same boundary endpoints. It gives a new sufficient condition for action-goodness and identifies a quantitative welding degeneration that must support any surviving action concentration. The proof depends on PR117–119 and the earlier mixed-side regularity theorem PR110. The ultimate square conclusion uses Asano–Ike's Liouville regularity theorem (arXiv:2609.11598). These are not full Lean proofs or a general Square Peg solution.

Let F be either complementary-domain conformal disk chart, and F_op the opposite chart, meromorphic at zero when appropriate. Both are continuous up to the circle. Use f(t)=F(exp(it)) and the angular welding w matching physical boundary points, with a monotone lift on the small interval under discussion. It reverses orientation if both disk charts are holomorphic. All charts and crosscut constructions below take place sufficiently close to the boundary to avoid poles.

For a pivot t and positive small u let p=f(t), endpoints a=f(t-u), b=f(t+u), d=max(|p-a|,|p-b|), q=|a-b| and D=|p-a|²-|p-b|². As in PR119, let L(t,u) be the length of the image of the centered upper semicircle in the Cayley chart at t with real endpoints ±tan(u/2). This is a proper crosscut J in the chosen domain, finite for almost every u. Its energy satisfies
 integral_0^delta L(t,u)² du/u <= pi E(t,delta),
where E is the image area of the corresponding upper half disk and tends to zero uniformly in t.

In the opposite chart use the Cayley chart at the matching pivot w(t). Its two real endpoint coordinates are -A(u) and B(u), ordered increasingly, regardless of whether w reverses the boundary orientation. Here A,B>0 are continuous strictly increasing functions of u with A(0)=B(0)=0. They are tan of half of the absolute opposite angular offsets, and interchange labels if orientation is reversed. The opposite matched crosscut K is the image of the upper semicircle with these two real endpoints. Denote its extended-real length by T(t,u). It is continuous as a parametrized arc up to its endpoints but need not have finite length at every u.

## 2. Opposite crosscuts cannot both screen off the same excursion cheaply

The union J ∪ K is a Jordan curve: the two arcs are embedded, their interiors lie in disjoint complementary domains, and their two endpoints are shared. The two open subarcs of Gamma between a and b lie in different complementary components of this union. One justification is to cut the chosen Jordan domain by J into its two components, each adjacent to its corresponding open boundary arc. At an interior point of the smooth crosscut J the two local sides lie in different components of the complement of J ∪ K by Jordan separation; the two cut-domain components avoid K and connect these local sides to neighborhoods of the respective open boundary arcs. Each open boundary arc avoids J ∪ K and is connected, so each lies in the corresponding component. This argument also works for the exterior domain, on the sphere, with infinity outside the local cap.

Both crosscuts shrink uniformly in diameter as u decreases to zero, uniformly in the pivot: the welding and both closed-collar charts are uniformly continuous, and the opposite semicircle is contained in the half disk of radius max(A,B) about zero. The short local boundary arc through p also shrinks uniformly. The complementary long boundary arc contains a point a definite distance from these small crosscuts, uniformly for all pivots: choose two fixed distinct boundary points and at least one of them remains a fixed positive distance from the shrinking neighborhood. This point belongs to the unbounded component of the complement of J ∪ K, since the union is contained in a small Euclidean disk. Thus the short boundary arc through p lies in the bounded component of J ∪ K, for all sufficiently small u.

If both lengths are finite, the diameter of the Jordan loop J ∪ K is at most (L+T)/2: any pair of points on a rectifiable closed loop are connected by one of its two arcs of length at most half the total. Its bounded region is in the convex hull of the loop, which has the same diameter as the loop (by convex combinations and the triangle inequality). Including its endpoints and p gives
 2d <= L+T.                                                       (1)
For infinite lengths the inequality holds in the extended-real sense. In particular a sequence with L/d->0 from PR119 has liminf T/d>=2 for the opposite crosscuts with exactly the same endpoints. It is impossible for both to be narrow at those endpoints. This does not imply that other opposite-side narrow crosscuts cannot occur at different endpoints.

The reverse triangle inequality and q<=L yield, on finite-length scales,
 |D|<=2d*q <= (L+T)*L = L²+LT.                                   (2)

## 3. Energy of the asymmetric nested opposite semicircles

Suppress t. Define R(u)=(A(u)+B(u))/2 and m(u)=(B(u)-A(u))/2. R is a continuous strictly increasing homeomorphism onto its range; regard m as a function of R. Since both endpoint distances are increasing,
 |m(R2)-m(R1)| <= R2-R1 for R2>R1.
Thus m is 1-Lipschitz. The semicircles
 z(R,v)=m(R)+R exp(iv), 0<v<pi,
are nested and pairwise disjoint: if R2>R1, the strictly increasing left and right endpoint distances imply |m(R2)-m(R1)|<R2-R1, so the smaller closed disk is strictly contained in the larger disk. In the upper half plane they foliate the open largest half disk apart from a possible zero-radius endpoint on its boundary. We only need their disjointness, not surjectivity. On compact R ranges bounded away from zero the map (R,v)->z is Lipschitz and one-to-one, with absolute planar Jacobian
 R*(1+m'(R)*cos v)
at almost every R. Direct differentiation gives this formula; it is nonnegative because |m'|<=1. Use the opposite holomorphic or antiholomorphic conformal chart G centered at the opposite pivot, and use |G'| to denote its conformal speed in either orientation.

For almost every R with |m'|<1, Cauchy–Schwarz along the upper semicircle gives
 T(R)^2 <= [integral_0^pi |G'(z)|² R(1+m' cos v) dv]
                  * [integral_0^pi R/(1+m' cos v) dv]
         = [energy density] * pi R/sqrt(1-m'^2).
The last integral follows by the substitution tan(v/2). It is legitimate to truncate the integration away from v=0,pi and pass to the endpoints by continuity and the finite weighted energy for almost every nondegenerate R. The area formula for the Lipschitz injective coordinate map, followed by conformal change of variables, implies
 integral_0^R(delta) T(R)^2 sqrt(1-m'(R)^2) dR/R <= pi E_op(t,delta), (3)
where E_op is the area of the physical image of the largest opposite half disk. On |m'|=1 define the integrand to be zero even if T is infinite. The coordinate map is locally Lipschitz on compact rectangles, so apply the area formula on a countable exhaustion, then monotone convergence. The image is contained in the largest opposite half disk; this supplies the bound. The area E_op tends to zero uniformly in t as delta->0 by the closed-collar continuity and uniform continuity of the welding. These arguments use no global absolute-continuity hypothesis on the welding.

## 4. Pull back the energy to the original angular scale

The increasing functions A,B,R have finite ordinary derivatives almost everywhere in u. Define the dimensionless nonnegative paired weight
 W(t,u) = u*sqrt(A'(u)*B'(u))/R(u)
where those derivatives exist and are finite, and define W=0 on the remaining null set. This function is measurable in u for every pivot. At almost every u with R'(u)>0 the ordinary chain rule gives
 m'(R(u))*R'(u)=(B'(u)-A'(u))/2,
 R'(u)=(A'(u)+B'(u))/2.
The possible R-values of nondifferentiability of m have zero Lebesgue measure; their preimage intersected with R'>0 is null, by the monotone change-of-variable inequality below. Algebra therefore gives
 sqrt(1-m'(R(u))²)*R'(u)=sqrt(A'(u)*B'(u)).
When R'=0 both endpoint derivatives vanish, so W=0.

For completeness the substitution inequality for an increasing continuous R, not necessarily absolutely continuous, is
 integral phi(R(u))*R'(u) du <= integral phi(v) dv
for nonnegative measurable phi on its range. The pushforward of R'(u)du is dominated by Lebesgue measure: on any interval the integral of the nonnegative derivative of a monotone function is bounded by its increment, and the inverse image of an interval under R is an interval. Extend the bound to Borel sets and then to nonnegative functions. This also justifies the chain-rule null-set claim above. No equality of substitution is asserted for a singular welding.

Apply this inequality to the integrand in (3). On scales with W=0 set the weighted integrand to zero, even when T is infinite. It follows that
 integral_0^delta T(t,u)^2 W(t,u) du/u <= pi E_op(t,delta).          (4)
This is the matched opposite-side energy estimate in the original angular coordinate. The weight is not simply a ratio of chord lengths; it measures the geometric mean of the two welded endpoint expansion rates relative to the current opposite half disk radius.

## 5. Nondegenerate weight suppresses concentration

For k>0 set S_k={u in (0,delta):W(t,u)>=k}. Equations (2),(4) and the original-side energy estimate give
 integral_(S_k) |D| du/u
 <= integral L² du/u + integral_(S_k) L*T du/u
 <= pi E(t,delta)+pi sqrt(E(t,delta)*E_op(t,delta)/k),              (5)
where the second term follows by Cauchy–Schwarz and the weighted bound. The lengths are finite almost everywhere on S_k. Since Q_r(u)<=2/u for the conjugate Poisson kernel, the absolute contribution of S_k to the normalized near conjugate integral is at most
 E(t,delta)+sqrt(E(t,delta)*E_op(t,delta)/k).
The bound is uniform in radial depth r.

In particular, suppose on one fixed angular neighborhood of a point, for all sufficiently small delta, the weight W(t,u) is bounded below by a common k>0 for almost every u in (0,delta), for every pivot t there. Then the entire weighted squared-chord imbalance tail tends uniformly to zero by (5) and the uniform area decay. PR117 gives action-goodness on this side. If every physical boundary point satisfies this condition on either side, allowing the neighborhood and k to depend on the point, PR110 gives Liouville regularity and hence a square. The assumption is a new formulated sufficient condition, not a proven property of general conformal welding. We do not claim novelty relative to established regular curve classes. For example, locally bi-Lipschitz angular welding gives the uniform lower bound at small offsets by ordinary derivative bounds, but general absolute continuity alone supplies no such uniform bound.

Conversely suppose canonical action concentration persists. By PR117 obtain t_n, delta_n->0, r_n->1 and c>0 with absolute normalized near conjugate integral at least c. Let E_n and E_op,n be the respective physical local areas at t_n,delta_n, both positive and tending to zero. Choose k_n=sqrt(E_n*E_op,n). Then k_n->0 and the upper bound on S_(k_n) tends to zero:
 E_n+(E_n*E_op,n)^(1/4) -> 0.
Thus the signed integral over W(t_n,u)<k_n has absolute magnitude at least c/2 for large n. In fact PR119's narrow original crosscut localization and the present estimate can be imposed simultaneously: remove both the scales with W>=k_n and the scales with L>=sqrt(sup_t E(t,delta_n))*d. The sum of their absolute contribution bounds tends to zero. The remaining scales have finite original crosscut length a.e., nonvanishing signed contribution, L/d->0 uniformly on the selected sets and W->0 uniformly there. Select u_n in these sets outside the null set of undefined ordinary endpoint derivatives. Then the matched opposite crosscuts satisfy (1); their lengths may be infinite when W=0. There is no claim that the selected scales have a fixed positive logarithmic measure.

This gives an actual correlation between the two domains: narrow crosscuts supporting action concentration must occur where the geometric-mean welding expansion weight degenerates; the opposite crosscuts with exactly the same endpoints are not narrow. Degenerate weights can result from slow expansion, highly unequal endpoint speeds, or derivatives vanishing on singular portions. For arbitrary log-singular or other singular weldings the weight estimate may give no control, so the theorem is not a contradiction.

## 6. Remaining problem and verification

Apply PR111 to the two canonical sides of a hypothetical square-free curve, then the result independently to each orientation. Both sides must have such concentration near one common physical point, but the selected intervals and their welded endpoint pairs need not be the same. In particular the opposite long crosscut corresponding to a short one on one side is not necessarily one of the independently chosen concentrating crosscuts on the other side. The new estimate neither rules out simultaneous degeneracy of the corresponding weights on distinct intervals nor turns it into four exact square contacts. The absolute positive square-size problem remains open.

Lean additions in ArcDistortion.lean verify the product bound (2) under the geometric length hypothesis, the matched length lower bound, scalar weight control, the extraction from a small complementary action, and the geometric-mean Jacobian algebra. The Jordan separation argument, Lipschitz area formula, monotone substitution, conformal-energy integrals, limiting extraction and square-existence deductions are paper-level and require independent review. No general conjecture or literature-priority claim is made.
