# An area comparison when the graph arm changes with scale

**Paper theorem.** At the landing selected in [Folded rays, §§4–6](folded-rays.md) under square exclusion, the two arms cannot have a common limiting direction and the overlapping graph windows below. Both arms may fold infinitely often. Section 7 also treats a fixed narrow cone in which neither direction has to converge. The argument uses genuine widening trapezoids from the same embedding and excludes an additional possibility for collapse. The unrestricted common midpoint problem remains open.

## 1. Hypotheses and conclusion

Put the landing at the origin, the common limiting direction along the positive horizontal axis, and call the horizontal coordinate depth. Fix short closed local arms each running out from the origin. All references to visits concern **all** visits on the indicated local arm. Fix $0<m<\sqrt2-1$ and let $r_n=2^{-n}r_*$ for some $r_*>0$.

**Window condition.** For every sufficiently large $n$, one of the two arms has its visits to $[r_n,6r_n]$ in depth forming one subarc traversed in increasing depth, a graph of Lipschitz constant at most $m$. The arm may be chosen anew for each $n$.

We prove a contradiction. In particular if every possible landing has either distinct limiting directions, one of the other exclusions of [Folded rays](folded-rays.md), or a common limiting direction with this condition, the curve contains a square of positive size.

**Why switching matters.** For an example of the local hypotheses take arms parametrized by $s\mapsto(s+\chi_\pm(s),\pm s^2)$ near zero. At $d_j=16^{-j}$ place a triangular bump of height $d_j^2$ on $[d_j,d_j+d_j^2]$, zero at the endpoints and peaking at the midpoint. Assign successive bumps alternately to $\chi_+$ and $\chi_-$, with zero elsewhere. Both arms are embedded by strict vertical monotonicity, yet both turn back in depth in every neighborhood of the tip. For small $r$ at most one bump can meet $[r,6r]$ in depth by the ratio of the successive $d_j$. The other arm there is a portion of a parabola. These are local arcs illustrating the extra cases covered.

### Grouping consecutive windows

Choose qualifying arms. A final infinite run of the same arm would give one graph down to zero by gluing and continuity, excluded in [§7 of the earlier proof](folded-rays.md). Otherwise use maximal finite runs $j\le n\le k$ far enough along that both neighboring windows exist. Write $l=r_k,\ L=r_j$. The selected graph pieces glue on $[l,6L]$ by overlap and uniqueness, with the same Lipschitz constant by subdivision. The other arm has a unique visit to each of $1.7l$ and $5.3L$, since it is the graph at indices $k+1$ and $j-1$. The subarc $S$ between those visits lies in $[1.7l,5.3L]$ and contains all its visits to $[1.9l,5.1L]$, by continuity and uniqueness of the two visits. It can fold arbitrarily in between. The ratio $L/l$ has no assumed bound. All small errors below are therefore measured against the local depth.

## 2. Geometry used from the earlier proof

Suppose the curve $\Gamma$ is square-free. The common direction at the selected point implies [condition (4) and the role coverage in §6](folded-rays.md). The proof there excludes a triple on one arm, so the widening trapezoids have $Y,Z$ on one arm, $W,X$ on the other. In outward order $Z$ precedes $Y$ and $W$ precedes $X$. Every sufficiently near mark of either arm is attained as its outer vertex, and the other marks of these witnesses tend to the tip as the specified mark does. We need no continuous choice of partners.

In any one run take $Y,Z$ on the graph, reversing the list to $(X,W,Z,Y)$ if necessary. The identities
$$
 A=W-Y,\qquad B=X-Z=\pm i A,\qquad D=X+Z-Y-W=-h(A+B),\qquad 0<h<1
$$
are preserved with the corresponding choices of signs. If the prescribed outer mark $X$ has depth $x$ in $[2l,5L]$, all four marks differ from $X$ by $o(x)$ uniformly as $L\downarrow0$. Indeed let $M$ be the maximum depth of the marks. All their heights are $o(M)$ by convergence to the tip and the common direction. The equal perpendicular diagonals then have length $o(M)$, since their vertical components control both coordinates. The displayed formula bounds the other distances by a fixed multiple of the diagonal length. Hence $x=M-o(M)$, proving the claim. In particular all partners of a central mark are in the true window.

Near the tip one Jordan component, called the thick side, contains the complement in a small punctured disk of a narrow closed cone about the positive axis. This follows by connectedness and the common direction. The other component, the thin side, has $|y|=o(x)$ locally, since the cone can be made arbitrarily narrow and the negative horizontal ray always identifies the same thick side. Work inside a fixed small open disk about zero where the local arms contain all boundary points and the closed thin side lies in $|y|\le x$. For depths $x\le 6L$ the local thin side therefore stays away from the rim, with heights $o(x)$. The same uniform estimate holds on the chosen local arms there by compactness after shrinking the initial arms to positive depth away from zero.

Reflect vertically in this run if needed so the graph $f$ is below $S$. Connectedness and disjointness give this strict ordering throughout $S$. Over $[1.9l,5.1L]$ all other-arm visits are in $S$, so the thin side locally lies above the graph. Indeed points below it can escape vertically to the thick side. Immediately above a graph point lies the other component by Jordan separation.

## 3. The square map on a finite run

Extend $f$ constantly outside $[l,6L]$. For depths $u,v$ put $w=u-v$, $b=f(v)-f(u)$. Use the [area-preserving graph map](landing-cap.md), §4,
$$
 G(u+b,w+f(u))=(v+b,w+f(v)).
$$
The two graph points and the two displayed points are the corners of a square for $w\ne0$. The cited calculation gives a bi-Lipschitz area-preserving homeomorphism of the plane. In particular its horizontal rows in the two parametrizations have secant slopes at least $1-2m-m^2>0$ and the two Jacobians agree almost everywhere. The map fixes the graph and preserves each side of it. Both vertical clearances from the graph are within $m^2|w|$ of $w$, and the decrease of depth is exactly $w$.

For a point on $S$ of depth $x$, its clearance is positive and $o(x)$. Taking the point either as input or as output gives $0<w=o(x)$, $|b|\le mw$, so both graph depths differ from $x$ by $o(x)$. They lie in $[l,6L]$ for all sufficiently small runs, even at the two ends of $S$. Thus both $G(S)$ and $G^{-1}(S)$ avoid the entire curve by square exclusion. Each lies wholly in one Jordan component by connectedness. The same displacement estimates hold for the image and inverse of any thin point at depth $x\in[2l,5L]$.

### The inverse sends the other arm to the thick side

Use the inverse estimate in [Folded rays, §7](folded-rays.md). Here we need only its algebra, independent of any assumption that the graph extends to the tip. For clarity let $q=Z-Y$. At a trapezoid with $X$ central we have $q_x<0$, $|q_y|\le m|q_x|$. The orientation $B=iA$ would give $A_x+A_y>0$ because both diagonals go from the graph to above it, while $2q=A-B-h(A+B)$ gives $A_x+A_y=2(q_x-hq_y)/(1+h^2)<0$. Hence $B=-iA$.

For $P=X-(Y-iq)=-hA=(p_1,p_2)$ we have $W-(Z-iq)=iP$. Write $a_1,a_2$ for the secant slopes of the changes to the two graph marks needed to give $W$ as output instead of $Z-iq$, and $d$ for the second mark's change of depth. Subtraction in the square map yields
$$
 G^{-1}(W)-X=(-a_2d-p_2,\ p_1+d),\quad
 Jd=a_1p_1-p_2,\quad J=1-a_1+a_2+a_1a_2>0.
$$
In particular $J(p_1+d)=(1+a_2+a_1a_2)p_1-p_2$. The coefficient $c=1+a_2+a_1a_2$ satisfies $m<c$ and $cm<1$. The diagonal inequalities give $p_2\le m|p_1|$ and $-p_1\le m|p_2|$. Thus $cp_1-p_2>0$ for every nonzero $P$ in this closed cone. For $p_1<0$ the inequalities imply $p_2<0$ and the bound $(1-cm)|p_2|$ suffices. For $p_1\ge0$ use $c>m$. By compactness on the unit cone and the slope box, the vertical gain exceeds $k_0$ times the absolute horizontal displacement for some $k_0>0$ depending only on $m$.

Maximize $y-k_0|x-3.5l|$ on the closed thin side in the local disk with $2l\le x\le5l$. The heights are $o(l)$ there and the graph at $3.5l$ supplies a test point, so a maximum occurs at depth $3.5l+o(l)$. A small vertical increase excludes an interior point and a graph point. The maximizing point is on $S$. Use it in role $X$ by §2. In particular $W$ belongs to $S$ and $G^{-1}(W)$ still lies strictly between the two depth cuts, near the tip. The gain just proved strictly increases the score. This rules out membership of $G^{-1}(W)$ in the closed thin side. Consequently **all of $G^{-1}(S)$ lies in the thick side**.

### Forward inclusion

Let $U$ be the open thin side in the local disk restricted to $2l\le x\le5L$. Images of these points stay above the graph and have depth in $[1.9l,5.1L]$ by the uniform $o(x)$ displacement. Thus $G(U)$ misses $\Gamma$, since any such boundary hit would belong to $S$.

We justify the side of the images even when $U$ has disconnected pockets. Go vertically from the graph at $3l$ to the first other-arm point $T$ above it. The open segment is thin. Its image avoids $\Gamma$ and is thin near its lower endpoint by preservation of the graph side. Hence $G(T)$ is thin also, since $G(S)$ misses $\Gamma$. This puts all of $G(S)$ on the thin side. For any point in $U$ go vertically down to its first boundary point. This endpoint is on the graph or on $S$. In the graph case the image of a sufficiently near point of the segment is thin. In the other case the image endpoint itself is thin. The remaining image segment misses the boundary in both cases. Thus $G(U)$ is contained in the local thin side. Its depth can fall below the lower cut.

## 4. Area crossing a depth cut

Write $x=x(z)$ and $x'=x(Gz)$ for a point $z\in U$. Define the flux
$$
 F(t)=\operatorname{area}\{z\in U:x\ge t>x'\}.
$$
It is the area of the points moved from the right of a vertical cut to its left. It is nonincreasing for $2l\le t\le5L$. To compare $a<b$, partition $\{z\in U:x\ge a,\ x'<b\}$ in two ways, using $x'<x$. This gives
$$
 F(b)+\operatorname{area}\{z\in U:a\le x<b\}
 =
 F(a)+\operatorname{area}\{z\in U:a\le x'<b\}.
$$
The last area is bounded by the area on the left by injectivity, area preservation and forward inclusion. Thus $F(b)\le F(a)$.

For $2.2l\le t\le4.8L$ the flux is strictly positive. A point of positive clearance just above the graph at $t$ lies in the thin side and moves strictly to the left of the cut. An open set of points just to its right also crosses. Moreover $F(t)=o(t^2)$ uniformly on this range as $L\downarrow0$. Indeed $x-x'=o(x)$ so contributing points have $x=t+o(t)$ and $|y|=o(t)$.

## 5. Exact comparison between neighboring runs

The two runs at a switch have different graph arms. Let $r$ be the radius of the outermost window of the inner run, so $2r$ is the radius of the innermost window of the outer run. Center the comparison at $b=4.5r$. On $I=[4.25r,4.75r]$ both arms are genuine graphs and both runs include this whole interval in the depth cuts defining $U$. Orient vertically so the graph used by the inner run is the lower one, denoted $f$, and the upper is $H$. Here each vertical open segment between them is thin, with no other local thin points at that depth. Extend both functions constantly outside $I$ for the calculations in this section. The fluxes near $b$ are unchanged. In fact the points contributing to a cut at $b+o(r)$ are at depths $b+o(r)$ with both graph inputs there too, by §§3–4. Conversely the extended calculation on the strip between the two extended graphs only involves depths $b+o(r)$ near such a cut, since both extensions are uniformly $o(r)$ everywhere. The maps agree wherever their two input graph marks agree by uniqueness of the inverse parametrization.

For any real inner depths $a,b$ on the lower and upper graphs respectively define
$$
 V(a,b,h)=
 \int_b^{b+h}H(t)\,dt-\int_a^{a+h}f(t)\,dt+
 \tfrac12((a-b)^2-h^2),\qquad
 T(a,b)=\max_{h\ge0}V(a,b,h).
$$
The maximum exists since the extended functions are bounded. The variable $h$ here is a depth increment, independent of the trapezoid parameter of §2. We claim
$$
 F_{\rm inner}(b)=\min_a T(a,b),\qquad
 F_{\rm outer}(a)=\min_b T(a,b)                                      \tag{1}
$$
at the indicated central cuts. In the second equality the variable $b$ is free. The first minimizer is $a_*=b+o(r)$.

### Computing the first flux

Fix $b$. At each $h\ge0$ the function of $a$ has derivative
$$
 V_a=a-b-f(a+h)+f(a)
$$
with all secant slopes of this derivative at least $1-2m>0$. It has a unique minimum at $a(h)$ with $a(h)-b=f(a(h)+h)-f(a(h))$. This minimizer is continuous by the uniform increase and continuity of the derivative, and $|a(h)-b|\le mh$. Set $P(h)=V(a(h),b,h)$. The function $P$ is strongly concave with modulus $1-2m$. Indeed $V_h=H(b+h)-f(a+h)-h$ decreases at least at this rate for fixed $a$, and taking an infimum preserves that concavity bound. Also
$$
 P'(h)=H(b+h)-f(a(h)+h)-h.
$$
This follows by bounding the change of the minimum by the two changes at the old and new minimizers and using continuity. We have $P(0)=0$, $P'(0)=H(b)-f(b)>0$ and a unique maximizing $h_*>0$ with $P'(h_*)=0$. In particular $h_*\le (H(b)-f(b))/(1-2m)=o(r)$.

On the vertical line at $x=b+h$ the point mapped to depth $b$ has height $h+f(a(h)+h)$. Substitute graph depths $u=a(h)+h,\ v=a(h)$ in §3 to check this. Higher points move strictly past the cut and lower points fall short. To verify the order, at fixed $x$ and prescribed depth decrement $w$ solve
$$
 d=f(x+d)-f(x-w+d).
$$
The right side is a contraction in $d$ with constant $2m$. For two decrements we have $|\Delta d|\le m|\Delta w|/(1-2m)$. The corresponding input height $w+f(x+d)$ is strictly increasing with secant slope at least $1-m^2/(1-2m)>0$, and varies over all reals. The threshold height is at or above $f(b+h)$ by the clearance bound $(1-m^2)h$. Thus the vertical length contributing to flux at $x=b+h$ is exactly $\max(P'(h),0)$. Integrating gives
$$
 F_{\rm inner}(b)=P(h_*)-P(0)=V(a_*,b,h_*),\qquad a_*=a(h_*).
$$
At this point $V_a=V_h=0$. The separate convexity in $a$ and concavity in $h$ give
$$
 T(a,b)\ge V(a,b,h_*)\ge V(a_*,b,h_*)=T(a_*,b)
$$
for every $a$. This proves the first identity of (1), including $|a_*-b|\le mh_*=o(r)$.

For the reflected pair $(-H,-f)$ the roles of $a,b$ exchange and the same integral expression is obtained. This proves the second identity. We conclude
$$
 F_{\rm outer}(a_*)=\min_{b'}T(a_*,b')\le T(a_*,b)=F_{\rm inner}(b).
$$
This comparison uses one value of the same function even though the two area maps use different graph arms.

## 6. Contradiction across all scales

Define $Q_n$ as the flux of the run containing $n$ at the cut $2.4r_n$. It is positive and tends to zero. Within one run $Q_{n-1}\le Q_n$ because the cut moves outward. At a switch with $r=r_n$ we have $a_*=4.5r+o(r)$ and $2.4r_{n-1}=4.8r$. Hence for sufficiently large $n$
$$
 Q_{n-1}\le F_{\rm outer}(a_*)\le F_{\rm inner}(4.5r)\le Q_n.
$$
This holds at every remaining switch with uniform margins, independent of the number of windows in each run. The positive nondecreasing tail of $Q_n$ cannot tend to zero. This proves the theorem.

## 7. A fixed narrow cone suffices, even without limits

In fact replace the common limiting direction by the assumption that near the tip both arms lie in
$$
 x>0,\qquad |y|\le\delta x,\qquad \delta=10^{-5}
$$
off the tip. Use this same depth axis for the window condition. Neither arm needs to have a limiting direction. We give the estimates to make the replacement precise.

First [condition (4) of Folded rays](folded-rays.md) still holds with the positive horizontal direction on each arm. For a mark $z$ of radius at most $4R$ the radial-model error is at most $2\delta x\le8\delta R<R/4096$. Thus the two-arm assignment, coverage and convergence from that proof remain valid. The local closed thin side lies in the same closed cone. With maximum depth $M$ as in §2, both vertical components of the diagonals have magnitude at most $2\delta M$. The diagonal length is at most $2\sqrt2\delta M$. In the widening frame of [§4 there](folded-rays.md) the diameter is at most $\sqrt2$ times the diagonal length, hence at most $4\delta M$. For the specified vertex of depth $x$ the partners differ from it by at most $5\delta x$.

**Uniform slope for the inverse step.** One may use $k_0=\mu=\sqrt2-1$ in §3 for every $m<\mu$. Write $a=a_1,\ b=a_2$ and let $U_1,U_2$ denote the two coordinates of $J(G^{-1}(W)-X)$. The formulas of §3 give
$$
 U_1=-abp_1-(1-a+ab)p_2,\qquad U_2=(1+b+ab)p_1-p_2.
$$
The input cone lies in $p_2\le\mu p_1,\ p_1\ge\mu p_2$. This follows from the two absolute-value inequalities of §3 by splitting at the signs of $p_1,p_2$ and using $m<\mu<1$. This larger cone is generated by $(1,\mu)$ and $(-\mu,-1)$. At the first generator
$$
 U_1=-\mu+\mu a-(1+\mu)ab\le0,\qquad
 U_2+\mu U_1=(\mu+b)(1+\mu a)>0,
$$
using $\mu^2(2+\mu)=\mu$. At the second generator
$$
 U_1=1-a+(1+\mu)ab>0,\qquad U_2-\mu U_1=(\mu-b)(\mu+a)>0.
$$
Thus both linear forms $U_2\pm\mu U_1$ are strictly positive throughout the nonzero input cone.

In the case of a final infinite run, use [Folded rays, §7](folded-rays.md) with the resulting one graph down to zero. Its inverse inclusion uses the two graph partners, the local thin cone, Jordan separation and area preservation. These arguments use only $|y|\le m_0x$ on the closed thin side, with $m_0=\max(m,\delta)<\mu$. The role and no-tip facts were obtained above. The remaining maximum argument there requires $|y|\le k_0x/8$, supplied by $\delta<\mu/8$. Thus that case is excluded as well.

**Window margins.** For $S$ and $U$ in §3 the vertical clearance is at most $2\delta x$. Hence $w\le 2\delta x/(1-m^2)<3\delta x$ in either direction of the map. The two input graph depths differ from $x$ by at most $(1+m)w<5\delta x$, so the gate and graph margins used there hold. In the score comparison at $3.5l$ the maximum is at a depth differing from $3.5l$ by at most $8.5\delta l/\mu<0.01l$, by testing the graph at the central depth. The inverse point of the partner stays strictly between $2l$ and $5l$. The inclusion and flux monotonicity follow as before. A point contributing to the flux satisfies $t\le x\le t/(1-3\delta)$ and $|y|\le\delta x$. This gives $F(t)=O(t^2)$, enough for decay.

At the switch the constant extensions in §5 have absolute values at most $4.75\delta r$. We may use both extended flux formulas for any cut within $0.01r$ of $4.5r$. Indeed for the true maps any contribution has $x\le t/(1-3\delta)$ and the graph input depths are within $5\delta x$ of $x$. In the extended strip the decrement is at most $9.5\delta r/(1-m^2)<12\delta r$ and the graph depths differ from the incoming depth by at most $17\delta r$. In both calculations every contributing point and graph input is in the true overlap in depth. Also $h_*\le9.5\delta r/(1-2m)<56\delta r$ and $|a_*-b|<24\delta r<0.01r$. The same exact switch comparison therefore applies. The contradiction in §6 proves the fixed-cone version.

For an example with no limiting arm directions, replace the two heights of the local example in §1 by $\pm\delta s(2+\sin(\log s))/4$. Their absolute values increase strictly with $s>0$ since $2+\sin(\log s)+\cos(\log s)>0$. They fit the cone and on bump-free portions have slopes of magnitude below $\delta$. The slopes from the origin oscillate on each arm because the depth divided by $s$ tends to one.

## 8. Scope

This is a paper argument using the earlier degree, winding and area results. The comparison at switching depths uses the same integral structure as the [paired-depth action](paired-depths.md), with a direct evaluation as area crossing a cut. It does not assume smoothness of the two graphs or differentiability of the boundary parametrization.

A surviving landing in the specified cone must fail the window condition. For every fixed $0<m<\sqrt2-1$ and initial scale $r_*$, arbitrarily far along the dyadic sequence there must be windows where **both** arms fail the required graph test. They may fail through loss of depth order or excessive slope. This proof leaves those simultaneous failures and configurations outside the cone open.
