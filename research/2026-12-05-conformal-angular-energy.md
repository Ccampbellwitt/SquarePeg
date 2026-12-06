# Conformal angular energy and annular extraction (post-165)

This note records paper-level analytic/geometric deductions and supporting algebra in SquarePeg/ConformalAngularEnergy.lean. No general square peg proof, analytic Lean formalization, or claim of literature novelty is made.

## 1. Cancellation of crosscut-pocket chains

For a finite nested chain of signed pockets containing q, 2 sum sigma_i = sigma_1+sigma_N+sum_{i<N}(sigma_i+sigma_{i+1}), so |W(q)|<=1+number of consecutive reinforcing signs. Short chord pockets lie within distance ell+rho(ell) of a chord endpoint, where rho(ell)=sup_{|x-y|<=ell} min(diam of the two joining arcs), tending to zero by compactness. Integrating gives an upper bound pi(ell+rho(ell))² plus the sum of reinforcing child-pocket areas. A uniformly vanishing reinforcing-area sum therefore suffices for the integrated winding criterion in PR165.

Extend the chord to the whole supporting line, and root the disjoint proper crosscuts in each domain at a reference point off that line (in the exterior compactify by infinity; the single crosscut through infinity is exceptional). On a nested chain of separating full-line crosscuts the crossing signs alternate: successive crossings of the entire line switch half-planes, with excursions across nonseparating cuts canceling in pairs. Only selected crosscuts contained in the chord contribute to W. Group consecutive chain positions (1,2),(3,4),...; |W|<=1+number of pairs with exactly one selected crosscut. Charge each mixed pair to its child pocket. If either crosscut length l is >=c d², with d the smaller joining-arc diameter, a sufficiently short controlled pocket has area <=pi l/c; charge to that member. For several children of one parent, their areas sum to at most the parent area.

The proposed paired-bottleneck sufficient theorem requires a uniform bound on both the localization of the charged controlled cuts and the contribution of long cuts. Here is a precise conditional version: for each threshold tau, assume the mixed-pair child regions contributing inside the support disk have total area charged to long cuts <=C(1+1/tau)(ell+rho(ell))², and that the sum of the lengths of distinct charged short controlled cuts is <=C(ell+rho(ell)+rho(tau)). Then if B_c(S,tau) is the sum of child areas from pairs with both cuts short and uncontrolled,
 integral |W| <= C(1+1/tau)(ell+rho(ell))² + C/c*(ell+rho(ell)+rho(tau)) + B_c(S,tau).
Uniform vanishing of B_c in the iterated limit suffices. The full-line exterior-root, immediate-parent and localization arguments need independent audit before claiming the earlier unrestricted paired-bottleneck theorem. In particular, the artificial crosscuts are not strands of Gamma.

## 2. Correct conformal area normalization

Let F:D->Omega be a conformal map with F(0)=0, extending homeomorphically, gamma_r(t)=F(r exp(it)), gamma=gamma_1. Dirichlet energy is |Omega|. For u=|F|², Delta u=4|F'|². Let h be the harmonic extension of u's continuous boundary values, htilde its harmonic conjugate normalized at 0. With G(z,a)=log|(1-conj(a)z)/(z-a)|,
 u=h-(2/pi) integral_D G(z,a)|F'(a)|² dA(a).
For A_r(t)=1/2 integral Im(conj(gamma_r) gamma_r') dt, the correct coefficient is A_r'=r/4 partial_r u (the earlier r/2 was a factor-of-two error). Hence
 A_r(t)=1/4[htilde(r exp(it))-htilde(r)]+E_r(t),
 E_r(t)=-(1/(2pi)) integral_0^t integral_D r partial_r G(r exp(is),a)|F'(a)|² dA(a) ds.
For |a|<r, r partial_r G is minus one half of the sum of Poisson kernels with parameters r a and a/r; for |a|>r it is one half of their difference (the second parameter r/conj(a)). Thus its L1 angular norm <=2pi, and for fixed a it converges in L1 to -P_a as r->1. Dominated convergence against the finite energy measure gives E_r->E uniformly,
 E(t)=1/(2pi) integral_0^t integral_D P_a(s)|F'(a)|² dA(a) ds,
 E(2pi)=|Omega|. Hence radial conformal primitives converge uniformly iff htilde extends continuously to the disk closure. For the reverse implication from a convergent subsequence, subtracting htilde(r_n) is harmless because the normalized harmonic conjugate has zero angular mean at each r; thus the unsubtracted functions converge uniformly on that subsequence and the Poisson formula gives continuous boundary extension. This is a criterion for this specific radial approximation, not necessity for arbitrary Liouville-regular approximations.

## 3. Signed asymmetric distance criterion

B(t,s)=|gamma(t-s)-gamma(t)|²-|gamma(t+s)-gamma(t)|². The conjugate Poisson formula gives htilde(r exp(it)) = 2 Im(conj(gamma(t))F(r exp(it))) +(1/(2pi)) integral_0^pi Q_r(s) B(t,s) ds, with Q_r(s)=2r sin(s)/(1-2r cos(s)+r²). The first term tends uniformly to zero. For epsilon=1-r the difference Q_r(s)-1_(s>=epsilon) cot(s/2) has uniformly bounded absolute integral on (0,pi), and its absolute integral outside every neighborhood of zero tends to zero. Indeed use Q_r=cot(s/2)*2r(1-cos s)/[(1-r)²+2r(1-cos s)], bound the integral below epsilon by O(1) and the difference above epsilon by O(epsilon²/s³). Uniform continuity of B at zero makes the error vanish uniformly. Since cot(s/2)=2/s+O(s), continuity of htilde is equivalent to
 lim_(delta->0) sup_(t,0<epsilon<eta<=delta) |integral_epsilon^eta B(t,s) ds/s|=0.
The absolute version is sufficient but not necessary. Parseval and pi sum k|a_k|²=|Omega| give integral_t |B(t,s)| <= 8s|Omega| (|exp(ix)-1|²<=2|x|), actually o(s) by dominated convergence. Thus integral_t integral_0^eta |B|ds/s=o(eta); exceptional t with absolute tail >=c have measure o(eta)/c. This is not uniform pointwise control.

Layer cake: for R=omega(eta) and L_r the signed difference of the logarithmic measures of the sets where the two distances exceed r, integral_epsilon^eta B ds/s=integral_0^R 2r L_r dr. A signed imbalance >=c forces sup_{0<r<=R}|L_r|>=c/R² (or arbitrarily close to that bound). Uniform |L_r|<=C r^-p with p<2 suffices.

## 4. Crosscut energy and narrow returns

For fixed t, let p=gamma(t), a=|gamma(t-s)-p|, b=|gamma(t+s)-p|, d=|gamma(t-s)-gamma(t+s)|. The circular crosscut in the parameter disk centered at exp(it) has radius x=2 sin(s/2), not s. Its image length L satisfies d<=L, L²<=2pi x integral_section |F'|² ds_arc. Integrating dx/x over x<=2sin(eta/2) gives <=2pi energy of that disk cap. Since ds/s=(tan(s/2)/(s/2)) dx/x, for eta<=1 one may use the safe constant 4pi:
 integral_0^eta d² ds/s <=4pi E(eta),
 E(eta)=sup_t integral_{D intersect B(exp(it),eta)}|F'|² dA ->0.
This corrects the earlier exact radius/constant identification. |B|<=d(a+b), so on d>=k max(a,b), |B|<=2d²/k. More generally K=|B|/d², the region K<=M contributes <=4pi M E. If a truncated signed imbalance has magnitude >=c, take M=c/(8pi E); the K>M set contributes signed magnitude >=c/2, has d/(a+b)<1/M, and with a,b<=R=omega(eta) it has |B|<=4R²/M. Its logarithmic measure >=cM/(8R²). Thus severe imbalance comes from extremely narrow returning arcs; it does not by itself force winding. Uniform |B|<=C d² suffices for Liouville regularity.

## 5. Logarithmic strip and radial signed area

Set H_t(w)=F(exp(it)*(1+i exp(w))/(1-i exp(w)))-p, w=u+iv, 0<v<pi. Its boundary points at v=0,pi are gamma(t+s)-p and gamma(t-s)-p with s=2atan(exp(u)); Z(u)=H_t(u+i pi/2) is the radial path for u<0. The strip map is conformal and has finite energy. Define E(U)=sup_t integral_{u<=U+1,0<v<pi}|H_t'|² and R(U)=sup of |H_t| on that closed tail. Both tend to zero as U->-infinity. Let ell(u) be the vertical section image length. Cauchy-Schwarz gives integral ell² du<=pi E(U). The mean-value estimate on unit disks centered on the middle path gives integral_{u<=U}|Z'|² du<= (4/pi) E(U) (safe constant). By CR, partial_v |H_t|²=-2 Im(conj(H_t) partial_u H_t), so B(t,s(u))=-2 integral_0^pi Im(conj(H_t) H_u) dv, for a.e. u by the Sobolev section theorem. For finite a<b<=U, integrate:
 integral_a^b B du=-4 integral_0^pi A_v(a,b)dv,
 A_v(a,b)=1/2 integral_a^b Im(conj(H_t) H_u)du.
To compare A_v with A_mid, first move endpoints to good sections within unit intervals with ell<=sqrt(pi E(U)); if b-a<2, the B integral is O(R²) and the middle area is O(R sqrt(E)). Otherwise take good sections in [a,a+1], [b-1,b]. For almost every horizontal v, Green on the intervening strip rectangle (strictly interior horizontal boundaries) bounds difference of its two signed-area integrals by E(U) plus R(U) times the two endpoint crosscut lengths. Integrate over v; shifting endpoints back costs O(R²+R sqrt(E)) for the B integral and middle area. Thus
 |integral_a^b B du+4pi A_mid(a,b)| <= C(E+R sqrt(E)+R²).
Since ds/s divided by du tends to 1 with an exponentially integrable error as u->-infinity, the uniform signed-Cauchy criterion in section 3 is equivalent to uniform vanishing of signed middle-path tail areas. No absolute path-length bound required.

In polar form Z=rho exp(i theta), dA_mid=1/2 rho² dtheta. On the wide set ell>k rho, use Cauchy-Schwarz with the two energy bounds to get integral_wide |dA_mid|<= E(U)/k. Hence if the curve were square-free, some signed middle-path areas remain >=c on shrinking tails and on the thin set ell<=k rho (with k tending to zero slowly enough that E/k->0), weighted signed angular motion remains nonzero; total absolute angular variation there grows at least as c/R². Thin crosscuts put the two boundary endpoints within k rho of Z, hence within angular distance arcsin(k) when k<1. These facts do not by themselves yield a connected thin full turn.

## 6. NEW: annular extraction using four-corner clearance

Define nu_Gamma(s)=inf over geometric squares of side>=s of max distance of their vertices to Gamma. Under square-freeness nu>0 by compactness: a sequence of such squares with error->0 has bounded vertices and a nondegenerate limiting square. Use nu=nu_Gamma(sqrt(2)r) for a band r<=|Z(u)|<=2r.

Matschke, Theorem 1.3, https://arxiv.org/pdf/1001.0186, states the winding-generator case in the annulus with ratio 1+sqrt(2). For our strict ratio 2, its arbitrary nonzero-winding consequence follows without assuming the closed path is simple: approximate by generic closed polygonal paths in [r-eps,2r+eps] still of ratio <1+sqrt(2); split crossings into oriented simple polygonal cycles; a cycle of winding +1 or -1 exists by additivity, and reversing orientation if necessary applies the theorem. Compactness as eps->0 gives a square of side>=sqrt(2)r in the original path. The ratio margin is essential to this particular approximation argument.

Take a middle-path subinterval contained in [r,2r], with lifted angular oscillation spanning N full turns. In the direction from a minimum to a maximum (or reversed), use successive first hits of theta0+2pi j. Fix integer m>=1 with m>4r/nu. Divide these hits into disjoint blocks of m full turns separated by one unused full turn. In any block, m+1 hits are on the same ray. Two radii differ by <=r/m<nu/4. Close the intervening middle subarc by its straight radial connector. Its winding is a nonzero integer and it stays in [r,2r]. The annulus theorem gives a geometric square of side>=sqrt(2)r. If every middle point in this block had dist(Z+p,Gamma)<=nu/2, every point of the short connector would have error <3nu/4 by the 1-Lipschitz distance function. All four square vertices would then have error <nu, contradicting the definition of nu. Consequently each complete block contains a fat middle point at distance >nu/2 from Gamma. This is an exact obstruction to an entirely thin sequence of many confined turns; no artificial connector point is claimed to lie on Gamma.

## 7. NEW: energy cost of fat middle points

At w=u+i pi/2, dist(H_t(w)+p,Gamma)=d. The inverse conformal map, composed with tanh((w-w0)/2) from the strip to the disk, maps the physical open disk of radius d about H_t(w) into the unit disk, taking center to zero. Schwarz's lemma yields |H_t'(w)|>=d/2. Conversely Koebe's quarter theorem on a unit disk about w gives |H_t'(w)|<=4d<=4|Z(u)|, since p belongs to Gamma. Therefore |theta'|<=4. A full turn between blocks separates their parameter intervals by >=pi/2. Disks of radius 1/2 centered at selected fat points are consequently disjoint. By the subharmonic mean-value inequality, each such disk carries conformal energy >=pi nu²/64 (since |H_t'|>nu/4 at its center). All disks lie in the strip. If the confined interval is [a,b], let E_loc be its strip energy on a-1<=u<=b+1. For k complete blocks:
 k<=64 E_loc/(pi nu²).
Since k=floor(N/(m+1)) complete blocks can be used (each block uses m+1 hits, next block starts after one full turn), we obtain the safe bound
 N < (m+1)(1+64 E_loc/(pi nu²)).
This bound applies to angular oscillation by first restricting to a path between its extrema, with floor(osc/(2pi)) full turns. It is quantitative at any fixed positive physical scale, not a scale-uniform estimate as nu may shrink arbitrarily rapidly.

There is also a purely spatial energy bound: on the radius-1/2 disks just used, the unit-disk Koebe estimate remains valid at every point (distance to strip boundary >1), so |H_t'/H_t|<=4. Integrating the logarithmic derivative along a straight segment in the disk shows e^-2 r<=|H_t(w)|<=2e² r there. Conformality and injectivity turn the total disjoint-disk energy into area of their images, hence <=4pi e^4 r². Therefore the same count estimate holds with E_loc replaced by min(E_loc,4pi e^4 r²). In particular, under the hypothetical linear clearance condition nu_Gamma(s)>=c s for all sufficiently small s, every confined middle-path interval in [r,2r] has angular oscillation bounded by a constant K_c independent of t and r.

## 8. NEW: radial variation criterion with linear four-corner clearance

Assume toward contradiction a square-free Gamma with nu_Gamma(s)>=c s for sufficiently small s. Also assume
 V(U):=sup_t integral_{u<=U} |(rho_t²)'| du ->0.
This includes uniformly eventually monotone radial moduli, where V(U)<=R(U)². We show the two assumptions are incompatible.

On an arbitrary finite interval [a,b] in a sufficiently small tail, partition greedily starting from a: from each starting radius h>0, stop at the first radius h/sqrt(2) or sqrt(2)h, or at b. Each piece stays in an annulus of outer/inner ratio 2. On a compact interval rho is bounded below and uniformly continuous, so there are finitely many completed exits. By sections 6-7, |theta(u)-theta(start)|<=K_c on every piece. Integration by parts gives
 |integral_piece rho² theta' du| <= K_c (rho(end)² + integral_piece |(rho²)'| du).
For each completed piece the radial square changes by either h² or h²/2, so rho(end)²<=2 integral_piece |(rho²)'| du. The final incomplete piece has rho(end)²<=R(U)². Summing gives
 |A_mid(a,b)| <= (K_c/2)(R(U)²+3 V(U)).
This tends uniformly to zero. Section 5 and the harmonic-conjugate criterion give radial Liouville regularity, then the published Asano-Ike theorem gives a square, contradiction. Thus a square-free curve cannot simultaneously have a linear relative four-corner clearance lower bound and uniformly vanishing squared-radial variation on conformal tails. Equivalently, conditional on square-freeness and that variation property, liminf_{s->0} nu_Gamma(s)/s=0. The latter does not itself yield a nondegenerate square since s tends to zero.

## 9. Remaining objective and limitations

We have proved an annular energy/clearance count and a conditional sufficient criterion. We have not proved a positive relative clearance lower bound under square-freeness, nor vanishing radial variation on arbitrary Jordan curves. Nor have we proved that nonzero thin-passage area necessarily concentrates in confined annular intervals. The general obstruction is that extremely accurate approximate squares at shrinking scales can coexist with large radial excursions and arbitrarily small fat-point energy cost. The next priority is to exploit actual boundary strands to force a nondegenerate exact square rather than merely approximate contacts. All topology, complex analysis, and integration in this note are paper-level; the Lean file verifies supporting scalar/finite-sum identities only.

References:
- Benjamin Matschke, On the Square Peg Problem and Its Relatives, Theorem 1.3, https://arxiv.org/abs/1001.0186 (generator hypothesis verified in source).
- Tomohiro Asano and Yuichi Ike, The rectifiable rectangular peg problem, https://arxiv.org/abs/2412.21057.
- Tomohiro Asano and Yuichi Ike, Liouville regular Jordan curves, https://arxiv.org/abs/2609.11598.
- Standard Schwarz lemma, Koebe quarter theorem, Poisson and conjugate Poisson kernels, Green's identity and area formula.
