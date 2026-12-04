# Signed square-completion overlap, localization and reciprocal shell identity

2026-12-03. Continuation of PR #154. The general conjecture remains open. The new Lean file checks planar Jacobian, change-of-coordinate, product and reciprocity algebra only. All analytic and topological arguments below are paper-level. In particular, no uniform noncollapse theorem for inscribed squares is claimed.

## 1. Notation and orientation

Let Omega be the bounded Jordan domain, C its positively oriented boundary, u its indicator, A its area, J the positive quarter turn, P=(I-J)/2 and Q=(I+J)/2. For a,b on C put c=Pa+Qb, d=Qa+Pb. The map (a,b)->(c,d) is orthogonal, and interchanging a,b interchanges c,d. For rectifiable C use Lipschitz arclength coordinates t,s. Direct differentiation gives det Dc= a'(t) dot b'(s)/2 and det Dd= -a'(t) dot b'(s)/2, almost everywhere.

For d=z and b=w the other vertices are a=z+J(w-z), c=z+(I+J)(w-z). With signed distance positive inside, F_z(w)=(signed_dist(a),signed_dist(c)). Off C and the three-vertex fourth trace, N(z)=wind(F_z(C),0). At transverse crossings of the positive vertical axis, the winding sign is minus the sign of a' dot b': the derivative of the first coordinate along b has sign a' dot b', since Jb' dotted with the inward normal Ja' has that sign. Hence for generic polygonal z,

N(z)=sum_{d(a,b)=z, c in Omega} sign det Dd.

For Lipschitz boundary maps the signed pushforward defines an L1 density N almost everywhere by the signed area formula; the generic polygon crossing calculation suffices for the winding interpretation there. Do not assume the older graph winding formula W+1_Omega=N for nongeneric graphs. It requires compatible orientations and degree hypotheses; the arguments here do not depend on it.

The signed degree of c from the parameter torus to the plane is zero, as is that of d. Thus int N = int_{c in Omega} det Dd = -int_{c in Omega} det Dc =0. The signed measure on pairs with c in C vanishes for rectifiable C by the area formula for c and equality of the absolute Jacobians; C has zero planar area. At almost every z with nonzero N there must be pairs of both inside and outside c type mapping to d=z, with opposite net signed counts. int |N| <= L^2/2 for perimeter L. For a fixed rectifiable curve collar integrals of |N| tend to zero by absolute continuity, not uniformly over all approximating curves.

For a polygon with a nonvertex boundary point q that is not a vertex of any inscribed square, small nontrivial three-vertex squares cannot collapse at q (one local straight edge). Compactness therefore excludes the noncollapsed fourth trace near q. Under the additional generic oriented-graph identity, N jumps by one across that edge; the zero integral then implies both positive and negative regions. This conditional observation is not needed below and its local gap need not be uniform along approximations.

## 2. Double Green identity

For smooth Phi(c,d), write T(Phi) = int_{C x C} Phi(c,d) det Dd dt ds. Apply Green's theorem first to a and then to b (for rectifiable Jordan boundaries use the usual Green theorem or the finite perimeter Gauss-Green formulation). This gives

T(Phi) = -1/2 int_{Omega^2} sum_i partial_{a_i}partial_{b_i} Phi(c,d) da db
       = -1/2 int_{Omega^2} (grad_c dot grad_d) Phi(c,d) da db.

The pure Hessian blocks contract with skew matrices and vanish, while the two mixed blocks give the identity coefficient. With Phi=chi(c)phi(d), this gives -1/2 int_{Omega^2} grad chi(c) dot grad phi(d). Since the completion transform preserves volume, its absolute value is bounded both by A^2 ||grad chi||_infty ||grad phi||_infty/2 and by ||grad chi||_1 ||grad phi||_1/2. The matrix of coordinate mixed moments is -A^2 I/2. These moments measure two-boundary-vertex configurations and do not require four boundary vertices.

Define T by the volume formula for any bounded measurable domain, even without a rectifiable boundary. If Delta=|Omega_n symmetric difference Omega|, then |Omega_n^2 symmetric difference Omega^2| <= (A_n+A)Delta. Thus fixed smooth tests converge under area convergence. A square-free Jordan boundary must have zero planar area: any measurable set of positive finite area has a density point, and the intersection of four appropriately translated copies in a sufficiently small neighborhood has positive measure (union bound on the missing portions), giving a nonzero square. Uniform parametrized polygonal Jordan approximations then converge in area by winding stability off C and dominated convergence. This is not a claim that arbitrary Jordan boundaries have zero area.

## 3. Center-displacement formulation and smooth noncollapse

Set m=(c+d)/2 and v=(c-d)/2. Then a=m+Jv, b=m-Jv, c=m+v, d=m-v. The four-dimensional Jacobian da db=4 dm dv and grad_c dot grad_d=(Delta_m-Delta_v)/4 give

T(G)=1/2 int u(m+Jv)u(m-Jv)(Delta_v-Delta_m)G dm dv.

Let omega(h)=sup_{|e|<=h} ||u(.+e)-u||_1, tending to zero. The product differs from u(m) in L1(dm) by at most 2 omega(|v|). For smooth fixed G and a radial cutoff eta_r(v) supported in |v|<=2r, equal to 1 on |v|<=r, the displacement-Laplacian term paired with u(m) integrates to zero in v. Its remaining contribution is O_G(omega(2r)), because the O(r^-2) cutoff derivative is integrated over O(r^2) area. The center-Laplacian part is O_G(A r^2). Thus T(eta_r G)->0, uniformly over domains converging in area. This does not apply automatically to a varying sharp indicator or singular G.

For G_r(v)=log^+(|v|/r), smooth the radial derivative jump, with a distant compact cutoff outside the support of the domain product. Delta_v G_r=delta(|v|-r)/r. If g(v)=|Omega intersect (Omega+2Jv)|, translation continuity gives

T(G_r)=1/2 int_0^{2pi} g(r e_theta) dtheta.

This is pi A in the limit r->0. If Omega contains a disk of radius R and r<R, it is >=pi^2(R-r)^2. It is exactly the rectifiable boundary weighted integral with det Dd, and vanishes on pairs with |a-b|<=2r. It does not force c or d to lie on C.

For a spatially localized variant take smooth nonnegative phi(m) and solve G_ss+s^-1 G_s=Delta_m G for s=|v|>r, G(r)=0, G_s(r)=phi/r; extend by zero for s<r. The linear wave equation with smooth bounded damping on any finite interval s>=r has a smooth solution there and finite propagation speed (standard energy estimate). Use a distant cutoff outside the support of u(m+Jv)u(m-Jv). Its distributional source is phi(m)delta(s-r)/r. After smoothing the radial cutoff, translation continuity justifies T(G)=pi int phi(m)rho_r(m) dm, where rho_r is the circular average of u(m+re_theta)u(m-re_theta). If dist(supp phi,C)>r and supp phi is inside Omega, this equals pi int phi. If supp phi lies in B(x,epsilon), support of G requires |m-x|<=s-r+epsilon, so each contributing circumdisk contains B(x,r-epsilon) for epsilon<r. This is a paper-level wave-equation argument, not a claim about diagonals passing through x.

## 4. Fixed-scale sharp localization and signed crossings

Under square-freeness and on the compact set |a-b|>=2r>0, gamma_r=min max(dist(c,C),dist(d,C))>0, whenever the set is nonempty. If d is in a sufficiently narrow boundary collar, c stays at least gamma_r away. This persists with a slightly reduced margin for close parametrized polygons. Thus a fixed smooth inside weight chi(c) equals the sharp inside indicator on these pairs; no shrinking chi transition is required.

For smooth geometric cutoff kappa supported away from collapse, put w(c,d)=chi(c)kappa(c,d). For tests phi(d) supported in the collar, the double Green formula gives the signed distribution N_r=div B_r+H_r, with B_r(d)=1/2 int P0(c,d) grad_c w dc and H_r(d)=-1/2 int P0(c,d) grad_c dot grad_d w dc, P0=u(a)u(b) in completion coordinates. H_r is bounded and |B_r(z+h)-B_r(z)| <= C_r(omega(|h|)+|h|): for fixed d each a,b is an invertible similarity of c, so change variables in the translation differences. Against a fixed smooth rescaled bump in a radius-delta disk the bound is O_r(delta(omega(delta)+delta)), by subtracting B_r at its center. Cover a collar with a bounded-overlap grid of O(V(k delta)/delta^2) such bumps, where V(delta)=area of the delta-neighborhood of C and omega(delta)<=V(2delta). For a compatible smooth grid cutoff, the signed bound is O_r(V(k delta)+V(k delta)^2/delta). It vanishes if V(delta)=o(sqrt(delta)), for example upper Minkowski dimension <3/2. This is not an absolute-variation estimate and constants may diverge as r->0.

A different cutoff avoids the dimension requirement. For q=gamma(t_q) on a square-free C, F_q(t) nonzero except t_q. Outside an open parameter interval I around t_q, its minimum norm is positive. On a small disk about q times the complementary closed parameter interval, F_z/|F_z| has a real argument lift theta; the corresponding polygonal lifts can be chosen uniformly close. A smooth beta vanishing near I yields the weighted positive-vertical-axis crossing count N_beta(z)=int beta dk_z, k_z=floor((theta-pi/2)/(2pi)). For generic polygonal z the finite crossing count satisfies integration by parts N_beta=-int beta' k_z, bounded by ||beta'||_1 osc k_z, uniformly in approximations. Tangencies contribute zero. A finite cover of C and partition of unity in z gives a cutoff excluding a sufficiently small square-size neighborhood and equal to one for sizes above any prescribed ell>0, by uniform continuity of gamma and its inverse. It yields int_collar |N_beta|<=M_ell V(delta)->0. This cutoff is parameter-dependent, not automatically equal to a fixed geometric cutoff; a bound on the signed crossings does not control arbitrary geometric weights or absolute crossing counts.

## 5. Parameter-weighted overlap potential

For fixed smooth periodic beta on the b parameter, H(b)=int_Omega u(Pa+Qb) da = |Omega intersect [b+(I+J)(Omega-b)]|. For a smooth indicator replacement chi, Green in a gives int_C chi(Pa+Qb) da=-grad_b H_chi(b) (JQ=-P). Consequently

int N_beta(z) dz = -1/2 int beta'(t) H(gamma(t)) dt.

For rectifiable C the sharp limit follows by the signed area formula as in section 1; the overlap converges uniformly by the invertible a similarity. The bound |H(b+h)-H(b)|<=2 omega(|h|/sqrt(2)) and sup_b |H_n-H|<=3 Delta follow by translation and change of variables. A beta supported in a boundary arc of radius epsilon about q, with bounded total variation, has signed total integral of size at most ||beta'||_1 omega(epsilon/sqrt(2)), by subtracting H(q). Fixed beta integrals converge under uniform parametrized and area convergence. No monotonicity of H under square-freeness has been proved.

## 6. Logarithmic transfer and shape derivative

For fixed r>0 define K_r(lambda)=int_{|v|>r} u(m+Jv)u(m-Jv)u(m+lambda v) dm dv/|v|^2. With D a diameter bound, |v|<=D/2 on its support. K lies between 0 and 2pi A log(D/(2r)) for r<D/2. Its modulus in lambda is at most 2pi log(D/(2r)) omega(D|h|/2); for a common D, uniform error under area approximation is at most 6pi log(D/(2r)) Delta.

Let S_in=T(chi(c)G_r(v)) in the sharp limit. Expanding the mixed derivative of chi(c)G_r in (c,d) gives the two terms chi(c) Delta_v G_r/8 and grad chi(c) dot grad_v G_r/4 in the a,b volume integral. After changing to m,v, this yields

S_in = B3(r)/2 + K_r'(1),

where B3(r) is the angular integral of the overlap of the three translates on |v|=r. For smooth chi this is exact. For rectifiable C it also holds with the sharp indicator: u is BV, with distributional derivative a finite normal measure on C. On any compact lambda interval around 1, the derivative is represented by integrating v dot Du(c) against u(c+(J-lambda I)v)u(c+(-J-lambda I)v)/|v|^2, over |v|>r. Both linear maps of v are invertible, so for each c the exceptional v for which either argument is on C form a null set. With |v| bounded on the support, dominated convergence against |Du|(dc)dv gives continuity in lambda and convergence of the smooth indicator derivative (equivalently approximate Du by convolution and apply the same null-set argument). The shell integral converges by translation continuity and dominated convergence. This justifies ordinary differentiation for rectifiable C, not for arbitrary Jordan C.

With B2 the two-translate angular overlap, S_out=(B2-B3)/2-K_r'(1). Their sum is the positive logarithmic budget B2/2. Uniform convergence of K does not imply convergence of derivatives.

## 7. Four-vertex reciprocity and exact symmetric derivative

For lambda>0 put L_r(lambda)=int_{|v|>r} u(m+Jv)u(m-Jv)u(m+lambda v)u(m-lambda v) dm dv/|v|^2. Substitute w=lambda Jv. The density dv/|v|^2 is invariant, the two pairs interchange, and the cutoff becomes lambda r. Hence L_r(lambda)=L_{lambda r}(1/lambda) for every bounded measurable Omega.

Let B4(s,lambda) be the angular integral of the corresponding four-translate overlap at radius s. It is continuous by L1 translation continuity. For real t near zero, with signed integral convention for t<0,

L_r(exp t)-L_r(exp(-t)) = -int_r^{r exp t} B4(s,exp(-t)) ds/s.

Divide by 2t and use continuity after s=r exp(y). The symmetric log-derivative is -B4(r,1)/2. Ordinary differentiability is not needed. If a radius-R disk lies in Omega and r<R, B4>=2pi^2(R-r)^2, so the symmetric derivative is strictly negative.

Set M_r=K_r-L_r, the nonnegative overlap of three inside vertices and one outside (boundary null set when appropriate). Wherever ordinary derivatives exist, S_in=(B3-B4)/2+M_r'(1); the same algebra applies to symmetric derivatives if the transfer to K is justified in that sense. The shell difference is nonnegative and <=pi omega(2r), because for each direction the one-sided translate difference has measure at most omega(2r)/2. Therefore S_in-M_r'(1)->0 as r->0 under the rectifiable derivative interpretation. This cancels the four-interior-vertex part exactly, not the remaining mixed-sign derivative. There is no established universal sign for M_r'(1).

## 8. Scope, prior correction and open target

In PR #154 section 2, reaching a nearest radius R does NOT contradict the positive clearance bound rho<=L-delta; likewise reaching L does not contradict the negative clearance bound rho>=R+delta. Use instead the perpendicular-extremum iteration already described there: if an invariant component forces c to hit every nearest (respectively farthest) boundary point, the equality of squared radii forces both perpendicular endpoints to be extremal, and applying the same fact to one perpendicular point supplies the opposite point of the original extremal direction, making a centered square. More strongly at least one extremal q is omitted by the entire selected K_x image c(K_x); otherwise the same iteration applies. The path avoidance argument then lifts the angle on all of K_x, not just one invariant component. This is a paper-level correction and strengthening, not new Lean topology.

The decisive gap is to derive an incompatible sign or size constraint for the mixed derivative from the selected-sign continuation. Positivity of the total logarithmic budget is a two-boundary-vertex statement and does not by itself constrain the selected quadrant. Neither the smooth collapse estimate nor parameter-localized collar control licenses a sharp geometric-weighted limit uniformly as r->0. Even the exact reciprocity for arbitrary measurable domains only supplies a symmetric derivative of L, not the mixed derivative of M. No proof of Toeplitz's conjecture follows. The next research should test the proposed sign implication on explicit domains before attempting to use it in a universal contradiction.
