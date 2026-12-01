# Finite-band matched crosscut energy without welding derivatives

## 1. Scope

This is a paper-level follow-up to PR120, replacing its infinitesimal paired welding weight by strictly positive finite increments. The price is a geometric error accounting for boundary arcs between independently selected opposite crosscuts. The argument does not assert a new literature-priority result or a full Square Peg proof. It uses the earlier paper-level conformal action and localization results PR114, PR117–119 and the mixed-side criterion PR110, whose square-existence implication uses Asano–Ike's Liouville regularity theorem.

Use the same notation as PR120: a boundary conformal coordinate t on one side, f(t)=F(exp(it)), welding w to the opposite coordinate, and for small u>0 the two endpoints a=f(t-u), b=f(t+u), pivot p=f(t). Put d(u)=max(|a-p|,|b-p|), q(u)=|a-b|, D(u)=|a-p|²-|b-p|². The own-side centered conformal semicircle crosscut J(u) has extended length L(u), finite a.e., with
 integral_0^delta L² du/u <= pi E(t,delta).
Here E is the image area of the centered upper half disk in the own-side Cayley chart. In the opposite chart at w(t), the matched real endpoint coordinates are -A(u), B(u), both distances strictly increasing continuous, zero at u=0. The labels may interchange under orientation reversal. All charts avoid the exterior pole for sufficiently small angular windows.

## 2. Dyadic bands and an independently selected opposite cut

For each j>=0 let s_j=delta*2^(-j-1), I_j=(s_j,2s_j). Define
 A0=A(s_j), A1=A(2s_j), B0=B(s_j), B1=B(2s_j),
 a_j=A1-A0>0, b_j=B1-B0>0,
 Rmax_j=(A1+B1)/2,
 kappa_j=sqrt(a_j*b_j)/Rmax_j>0.
Use affine endpoint interpolations A_lambda=A0+lambda*a_j, B_lambda=B0+lambda*b_j for 0<lambda<1. These are not assumed to arise from the same original offset u. Instead, each endpoint lies on the corresponding physical boundary band f([t-2s_j,t-s_j]) or f([t+s_j,t+2s_j]).

The semicircles with real endpoints -A_lambda and B_lambda have centers m_lambda=(B_lambda-A_lambda)/2 and radii R_lambda=(A_lambda+B_lambda)/2. They foliate the open upper-half-disk shell between the inner and outer endpoint semicircles. They are pairwise disjoint by strict increase of both endpoint distances, and continuity plus the nested disk geometry proves that the shell is swept out. Surjectivity is not essential for the following energy upper bound. For z=m_lambda+R_lambda exp(iv), 0<v<pi, the coordinate Jacobian is R_lambda*(R'+m'*cos v), with R'=(a_j+b_j)/2 and m'=(b_j-a_j)/2. Both constants are finite and R'>|m'|. In particular R'^2-m'^2=a_j*b_j.

Let G be the opposite conformal map in its Cayley chart and let T_lambda denote the physical image semicircle length. Weighted Cauchy–Schwarz gives
 T_lambda² <= [integral_0^pi |G'(z)|² R_lambda*(R'+m'*cos v) dv]
                  * [integral_0^pi R_lambda/(R'+m'*cos v) dv]
            = [energy density]*pi R_lambda/sqrt(a_j*b_j).
As in PR120 this is justified by truncating the angular interval and then taking limits; endpoints extend continuously and the length is finite for a.e. lambda. The integral identity follows by the tangent half-angle substitution. Integration in lambda and the conformal area formula yield
 integral_0^1 T_lambda² sqrt(a_j*b_j)/R_lambda dlambda <= pi E'_j,
where E'_j is the physical area of the opposite half-disk shell. Thus there is some lambda in (0,1) with finite length
 T_j² <= 2*pi E'_j/kappa_j.
The factor 2 avoids any requirement to attain an average. Choose one such opposite crosscut K_j independently in each band. The shells for different j have disjoint interiors, since their boundary endpoint intervals are nested with coincident successive shell boundaries. Therefore sum_j E'_j <= E'(t,delta), the area of the largest opposite cap. Both E and E' tend uniformly to zero as delta->0, by closed-collar and welding uniform continuity. The construction never differentiates w and the positive kappa_j remain meaningful even when w is singular.

## 3. Connect unequal endpoints by short-diameter boundary arcs

Let B_j be the maximum of the diameters of the two physical boundary bands f([t-2s_j,t-s_j]) and f([t+s_j,t+2s_j]). (This scalar B_j is distinct from the opposite endpoint function B(u).) It controls diameter, not length.

Fix u in I_j. Join the two corresponding endpoints of J(u) and K_j along the subarcs of these bands. The resulting union of the two crosscuts and the two connector subarcs is a Jordan loop; if a pair of endpoints coincides, omit that degenerate connector, and the same statement holds. The crosscut interiors lie in different complementary domains, and the two connectors are disjoint boundary subarcs except for the stipulated endpoint joins. The pivot p lies on the open central boundary arc between the connectors, while the complementary long open arc lies outside the connector ranges. These two arcs lie on opposite sides of the loop: the two components of the own-side domain cut by J(u) avoid the rest of the loop, lie on opposite local sides of a smooth interior point of J(u), and have the respective central and long boundary arcs in their closures. Since those open arcs avoid the loop, each belongs to the appropriate complementary component of the loop. All pieces of the loop shrink uniformly in diameter and lie near p as delta decreases. The long arc contains a point a definite distance from the loop, uniformly for small delta, by choosing two separated fixed boundary points and using uniform continuity. Hence p lies in the bounded component of the loop for small enough delta.

The bounded component lies in the convex hull of the loop, so d(u) is at most the diameter of the loop. The diameter of this connected finite chain of pieces is at most the sum of their diameters, by the triangle inequality along the chain. Each crosscut diameter is at most its length. Consequently for finite L(u),
 d(u) <= L(u)+T_j+2 B_j.                                      (1)
The same inequality with extended L is vacuous at infinite-length radii. Crucially this reasoning does not assert finite length of the two boundary connectors.

On offsets where B_j<=d(u)/4, (1) implies d(u)<=2*(L(u)+T_j). Combining q<=L and |D|<=2*d*q gives
 |D(u)| <= 4*(L(u)^2+L(u)*T_j).                               (2)
This is a derivative-free substitute for PR120's exact matched-endpoint product estimate. The extra hypothesis is a relative physical oscillation bound on the two endpoint bands.

## 4. Uniform energy control on good offsets

For k>0 define the good offset set
 S_k={u in I_j for some j: kappa_j>=k and B_j<=d(u)/4}.
The countable dyadic endpoints omitted here have zero angular measure. By selection and disjointness of the opposite shells,
 integral_{S_k} T_j² du/u
 <= log(2) sum_{j:kappa_j>=k} T_j²
 <= 2*pi*log(2)*E'(t,delta)/k.
Apply Cauchy–Schwarz to (2), together with the original energy estimate, to obtain
 integral_{S_k} |D| du/u
 <= 4*pi*[E(t,delta)+sqrt(2*log(2)*E(t,delta)*E'(t,delta)/k)].    (3)
The conjugate Poisson kernel bound Q_r(u)<=2/u then bounds the normalized near action contribution on S_k by
 4*[E+sqrt(2*log(2)*E*E'/k)].
All estimates are independent of the canonical radial depth r.

There is also a separate sufficient condition that does not require the relative band-oscillation bound. Equation (1) gives |D|<=2 L*(L+T_j+2 B_j). If every band has kappa_j>=k>0 and the squared band diameters have finite sum, then
 integral_0^delta |D| du/u
 <= 2*pi E + 2*pi sqrt(2*log(2)*E*E'/k)
      +4 sqrt(pi E log(2) sum_j B_j²).                          (4)
For example, a fixed neighborhood of pivots with a uniform lower bound on all finite-band kappa_j and a uniform bound on the sum_j B_j² for sufficiently small delta satisfies the PR117 weighted imbalance tail criterion. The sum itself need not tend to zero: it is multiplied by E->0. The uniform sum assumption is a genuine additional hypothesis and has not been shown for arbitrary Jordan curves. At each physical boundary point, if this condition holds on at least one side in a fixed angular neighborhood, PR110 yields Liouville regularity and square existence. No claim of novelty relative to previously established regular curve classes is made.

## 5. Necessary obstruction to square-free curves

By PR117, any persistent canonical action concentration supplies pivots t_n, localization radii delta_n->0, depths r_n->1, and fixed c>0 such that the absolute normalized near integral on (0,delta_n) is >=c. Put E_n=E(t_n,delta_n) and E'_n=E'(t_n,delta_n), positive and tending to zero. Set k_n=sqrt(E_n E'_n), so the upper bound (3) for the normalized good-set contribution tends to zero. The signed contribution on the remaining offsets has absolute value at least c/2 for large n. In fact by PR119 we may additionally discard offsets with L(u)>=sqrt(sup_t E(t,delta_n))*d(u), whose absolute contribution tends to zero. The surviving signed contribution remains bounded below in magnitude (reduce c by a fixed factor as needed).

Thus concentration is supported on narrow own-side crosscuts for which at least one of the following holds:
 (a) the derivative-free finite-band expansion ratio kappa_j<k_n->0;
 (b) the physical boundary band diameter B_j>d(u)/4.
The second alternative says that the two endpoint bands cannot both have negligible physical oscillation compared to the central excursion. One can select offsets in the remaining sets, and by a subsequence select a fixed alternative that occurs infinitely often. If discussing nonvanishing signed contributions for a fixed alternative rather than mere existence, partition the remaining set disjointly by assigning overlapping offsets to (a); the triangle inequality shows one part has magnitude at least half that of the whole, along a subsequence.

The conclusion applies independently on both sides along PR111's synchronized concentration subsequence at one physical boundary point. It remains meaningful even if the derivatives in PR120 vanish identically a.e. The two sides' selected bands are not asserted to have matching endpoints or comparable physical scale. Neither finite-band degeneration nor comparable band oscillation is ruled out for general curves, and neither has been shown to force a square. This is a derivative-free reduction, not an absolute square-size noncollapse theorem.

## 6. Verification and limitations

Lean additions in LocalCutoff.lean check the absorption of the diameter error, scalar product estimate, geometric-mean Jacobian identity, finite-band energy rearrangement and the opposing length lower bound. The independently selected semicircle families, Jordan separation with nonrectifiable connector subarcs, area and Cauchy–Schwarz integrals, uniform limits and prior theorem applications remain paper-level and require independent review. The argument uses the conformal decomposition and regularity results from earlier PRs conditionally. The general Square Peg Conjecture remains unresolved.
