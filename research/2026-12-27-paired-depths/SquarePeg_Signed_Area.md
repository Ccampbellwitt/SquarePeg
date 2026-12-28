# Area comparison with reversals and with folds on both arms

27 December 2026 · Square Peg research · Follow-up to One Arm

**Status.** This is a paper proof of three sufficient tests for an inscribed square. Some steps have been formally checked. The unrestricted conjecture and the repository's C4 objective remain open. Section 8 states the verification boundary.

## 1. What the tests cover

Let Γ be a Jordan curve and Ω its bounded complementary domain. Take $O\in\Omega$ and finitely many distinct rays from O with successive gaps at most 180°. On each ray require that Γ is met at exactly one point E and that the perpendicular through E supports Γ. Call E a selected tip. Two opposite rays suffice, for instance along a diameter with open segment in Ω.

At E measure depth along EO, with E at zero. The two initial subarcs leaving E are its arms. A tip is a candidate if the arms are on opposite sides of the axis and their absolute heights u and depths s satisfy $0<u<s$ on sufficiently short punctured subarcs. This is the same cone test as in the preceding note.

**Theorem.** Γ contains a nondegenerate square if at every selected candidate tip one of the following tests holds. The choice can vary among tips. There are no additional regularity conditions on the rest of Γ.

**A. Two graphs with bounds on products.** Let the two absolute heights be graphs $f,g$ over depth near E. Suppose their secant slopes lie in $[-a,b]$ and $[-c,d]$, respectively, for finite nonnegative constants with

$$ ac\le1,\qquad bd\le1. $$

In particular Lipschitz constants L and M with $LM\le1$ suffice. For example, one can use $1/2$ on one side and $2$ on the other. The proof allows the Jacobian of the square construction to change sign. It does not require $ab<1$.

**B. Reversals of one map and a folded opposite arm.** Both arms satisfy $0<u\le s/100$ locally. One arm is a graph f with secants in $[-a,b]$, $0\le a\le1/2$, $b\ge0$ finite and $ab<1$. On the other arm in the direction away from E, write a point as $(t,v)$ with v its absolute height. At each sufficiently small positive label take a label neighborhood on which every ordered chord satisfies

$$ \Delta t-q\,\Delta v>0
\quad\text{for every secant slope }q\text{ of }f
\text{ on }[4t/5,6t/5]. \tag{1} $$

The t in the window is the depth at the central label. This is a local test on the two arms. It allows backward travel in depth, as the example in section 7 demonstrates.

**C. Both arms can fold at arbitrarily small scales.** Assume the same thin cone $0<u\le s/100$. On one arm assume every earlier depth is at most twice every later depth, in boundary order away from E locally. On the other arm require recurring intervals $[A,B]$ with $A>0$ and $B\to0$ where the part of the local arm in those depths is a single graph f of Lipschitz constant at most $2/5$. For each interval require a depth $\delta\in[A,B]$ with

$$ \delta\le B/32,\qquad F=f(\delta)\ge64A. \tag{2} $$

No graph is required on an entire initial portion of either arm. The large separation of scales in (2) is a real restriction. The numerical bounds used here are sufficient and have not been optimized.

The common source is a connected family of actual boundary contacts. Tests A and B then use an ordered cancellation of multiple preimages. Test C uses an area comparison that pays explicitly for the portion below the interval. None requires iterating a single earlier placement.

## 2. A boundary contact at each mark of the opposite arm

Assume for contradiction that Γ has no square. For distinct ordered points U,V on Γ in complex coordinates write

$$Y=U+i(V-U),\qquad Q=V+i(V-U).$$

Let ρ denote signed distance, positive inside. Give Γ its positive orientation. We use the [Jordan winding theorem](https://www.math.ntnu.no/emner/TMA4175/2011v/continuousLogs2.pdf) and the odd residual winding in [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340). Both winding inputs remain explicit in Lean.

At each tip designate one arm to supply U and Y if the cone test passes. In A choose the order with $a\le1$, possible because $ac\le1$. In B designate the graph, and in C designate the arm with recurring graph intervals. In positively oriented coordinates put $E=(0,0)$, $O=(-R,0)$. If the designated arm is upper, require the weight $K_n=n$ near E, and otherwise require $K_n=1/n$. Prescribe these on disjoint closed local subarcs and interpolate continuously and positively elsewhere. At tips where the local description fails use an arbitrary positive choice.

The theorem adaptive_angles from the preceding supplement supplies a compact connected family over $\varepsilon_n\le\beta\le\pi$, $\varepsilon_n\downarrow0$, with

$$ \rho(Q)=K_n(U)\rho(Y)>0,\qquad
 \arg(U-O)-\arg(V-O)=\beta\pmod {2\pi}.$$

Here K is evaluated at the first boundary parameter. Briefly, divide the residual direction by the direction of $1+iK_n(U)$ and multiply by that of $1+i$. Homotopy of the positive weight to 1 leaves the winding nonzero. The [spanning level theorem](https://github.com/Ccampbellwitt/SquarePeg/blob/737ddbccb62d22e94ab53fa213fbd56cfcb797c0/SquarePeg/PhaseLocalization.lean) gives a connected crossing of a wide closed band of parameter gaps. On that crossing the true turn about O minus $2\pi-\beta$ has strict opposite signs at the two ends, uniformly for the requested β interval. [Continuum projection](https://github.com/Ccampbellwitt/SquarePeg/blob/737ddbccb62d22e94ab53fa213fbd56cfcb797c0/SquarePeg/RootProjection.lean) gives the family.

The components of the common translation along the outward radii at U and V are $|V-O|\sin\beta$ and $|U-O|\sin\beta$. Strict interior membership excludes every selected ray at either mark. At $\beta=\pi$ the marks occupy different open sectors. Their sectors stay fixed by connectedness. Pass to a subsequence with the same ordered sectors. Since $\varepsilon_n\to0$, these must be adjacent, straddling a single fixed selected ray for small β. The order determines the ray even with two antipodal sectors. Uniqueness of its boundary intersection forces uniform convergence of the two marks to E as β decreases to zero.

Trim to $[\varepsilon_n,\beta_1]$ for a sufficiently small fixed $\beta_1>0$, retaining a connected compact subset meeting both ends. This trimming fact follows since components of a compact metric space are quasi-components. If no component joined the ends, a clopen separation of the end sets in the restricted space could be extended with the two tails to disconnect the original family.

In the local coordinates write

$$ U=(-s,u),\quad V=(-t,-v),\quad H=u+v,\quad D=t-s, $$
$$ Y=(-s+H,u-D),\qquad Q=(-t+H,-v-D). $$

The straddling order gives positive heights and the support gives $s,t>H$. At $\beta_1$ the height H is at least $\operatorname{dist}(O,\Gamma)\sin\beta_1$, by adding the two transverse projections. The boundary parameter projections are intervals reaching arbitrarily close to E at the other end. Thus each sufficiently short punctured initial arm satisfies the cone test. The local part of $\overline\Omega$ lies in that cone with the sides excluded away from E. The regions beyond the sides in a small disk connect to the exterior beyond the supporting line without crossing Γ. The same reasoning applies to the narrower cone if assumed, allowing its boundary. We can shrink the fixed cutoff after identifying the subsequence. If needed reflect in the axis and exchange the two marks and their corners, so the designated arm is upper and the effective ratio is n.

**Stronger contact conclusion.** At this E every sufficiently near lower mark V admits a placement with U and Y on the local upper arm and Q strictly inside. The placements can be confined to any preassigned sufficiently small tip neighborhood by shortening the lower portion. No continuous choice of a placement is asserted.

To see this, first fix a lower mark $V_0$ in the covered portion maximizing $\min(v,c)-kt$ on a short closed lower arc, with $c,k>0$ chosen to put the maximum there. The tail outside the desired portion has a positive minimum depth m. Take a point of depth $t_0<m/2$ and height $v_0>0$ in the desired portion, set $c=v_0$ and $k=c/(2t_0)$. The score is positive there and negative on the tail. Fix the local arcs before shrinking the cutoff so that vertical exits below the small placements stay on them. At any strict placement with $V_0$ one has $D<0$. If $D\ge0$, continuing downwards from Q to the boundary finds a strictly greater lower height at a strictly smaller depth, increasing the score.

For a specified sufficiently near V choose $0<\beta_0<\beta_1$ small enough that trimming instead to $[\beta_0,\beta_1]$ covers both V and $V_0$ in the lower projection for every sufficiently large n. This is possible by the uniform localization and the fixed bound at $\beta_1$. Take a Hausdorff convergent subsequence of these compact connected families in the compact product of the interval and the two parameter circles. The limit is compact and connected. Both marks remain in its projection. At every limiting placement U and V are distinct, since $\beta\ge\beta_0$. We have $Y\in\Gamma$ and $Q\in\Omega$ by the ratio and square exclusion. Neither base mark reaches the selected ray because the radial components are strictly positive at these angles even for a corner on the boundary.

The corner Y cannot equal E. That would mean $s=H$ and $D=u$, putting Q at depth u with absolute lower height $H>u$, outside the cone. Thus Y stays on one punctured arm by connectedness. At $V_0$ it is on the upper arm by $D\le0$ in the limit. This proves the assertion at V. The positive lower angular cutoff can depend on V. The conclusion holds for all the specified marks at the **same** selected tip.


## 3. Signed area along a row

From now on reflect both plane coordinates, measuring depth toward O and height positively downwards. The upper graph is $(s,-f(s))$. Extend f constantly past its ends, so it is bounded and zero to the left of zero. In C use the specific continuation given in section 6. Put

$$
 h=s-r,\quad D=f(s)-f(r),\quad
 P=(s+D,h-f(s)),\qquad T=(r+D,h-f(r)).
$$

With the upper marks $(s,-f(s))$ and $(r,-f(r))$ these are V and Q of the square. The adjacent side vectors are $(D,h)$ and $(-h,D)$. At $h>0$ there is no degeneracy. The output depth equals the input depth minus h. The maps are continuous and proper since boundedness of either output first bounds its displayed depth parameter, then h, then both parameters.

On a row of fixed second coordinate w the two first coordinates are, respectively,

$$
 L_w(s)=s+f(s)-f(s-f(s)-w),\qquad
 R_w(r)=r+f(r+f(r)+w)-f(r).
$$

The omitted parameter is $r=s-f(s)-w$ or $s=r+f(r)+w$. The two derivatives in the increasing row variables are almost everywhere the same expression in the original pair

$$ J(s,r)=1+f'(s)-f'(r)+f'(s)f'(r). \tag{3} $$

For P first fix s and change r to w by a reflection and translation. For T first fix r and change s to w by translation. These changes preserve null sets by Fubini, so the pair where either derivative of f is undefined can be discarded before taking the row derivatives. All our graph functions used for these rows are Lipschitz.

For a bounded Borel parameter set $\mathcal D$ we can therefore compute $\int_{\mathcal D}J\,ds\,dr$ either by the P rows or the T rows. For example with the T rows it equals

$$ \int_{\mathbb R^2}
 \sum_{\substack{R_w(r)=x\\(r+f(r)+w,r)\in\mathcal D}}
 \operatorname{sgn}R_w'(r)\,dx\,dw. \tag{4} $$

Apply the [Lipschitz area formula, Theorem 1](https://web.math.ucsb.edu/~kcraig/math/260R_S26/The_Area_Formula_for_Lipschitz_Maps_Notes.pdf) in dimension one separately on the positive and negative derivative sets. Lipschitz maps send null sets to null sets, and the derivative-zero set has null image by that formula. For almost every row and target all roots are differentiable with nonzero derivative. They are isolated and finite by properness. All row arguments below ignore these null exceptions. Equivalently the planar area formula applied to the two maps gives the same signed counts, since both planar determinants in $(s,r)$ order are $-J$.

**Cancellation rule.** A continuous proper row differing from the identity by a bounded amount has signs $+,-,+,\ldots,+$ in increasing root order. Each crossing changes the indicator of being above target by its sign. All roots together contribute one. Keeping only an initial segment gives zero or one. On a subinterval starting above the target, each initial sum is at most zero. This is also valid for a row with many turning points between the regular roots. Keeping an arbitrary subset would be invalid, since keeping the first and third of three roots would give two.

## 4. Proof of A

Use $a\le1$ by the choice in section 2 and extend g constantly as well. Define

$$ A(s,r)=h-f(s)-g(s+D),\qquad B(s,r)=h-f(r)-g(r+D). $$

Here A and B refer to gaps, not the interval endpoints of test C. For any secant p of f and q of g, $pq\le1$ by the two product bounds. The secants of A in r at fixed s are $-1+pq\le0$. The secants of B in s at fixed r are $1-pq\ge0$.

### Propagating the boundary order

For each sufficiently small $s>0$ the roots $A(s,r)=0$ form a compact interval below s since $A(s,s)<0$ and the limit at $r\to-\infty$ is positive infinite. The union of these fibers over $0<s\le\sigma$ is connected. Over any compact interval bounded away from zero the root set is compact by boundedness of f and g, and a separation would project to two disjoint closed pieces since each fiber is connected. Exhaust by nested compact intervals.

The relatively open condition $r>0,\ B(s,r)<0$ holds somewhere there by section 2, and is relatively closed. At a limiting point with $r=0$ one has $B(s,0)=s-g(f(s))>0$. For $0<r<s$ both lower depths are positive since $D\ge -(s-r)$ and $r+D\ge r-f(r)>0$. They are small when σ is small. Equality of both gaps to zero would give an actual square. The condition therefore holds on every fiber. In particular $A(s,0)>0$.

For all sufficiently small $s>0$ and $r<s$, the implication

$$ A(s,r)\le0\quad\Longrightarrow\quad r>0,\quad B(s,r)<0 \tag{5} $$

follows. Indeed $r>0$ follows by monotonicity. At fixed r increase s to the fixed σ, where $A(\sigma,r)>0$ by continuity at $r=0$. At an intervening zero of A the second gap is negative, so it was negative initially by monotonicity.

### The signed cap

For small $\delta>0$ use the parameter set and planar region

$$
 \mathcal D=\{h>0,\ 0<P_1\le\delta,\ A(s,r)\le0\},\qquad
 C=\{(t,w):0<t\le\delta,\ -f(t)<w\le g(t)\}.
$$

The first condition on the gap allows P to be on the other side of the upper graph. This is intentional. We never use positivity of the factor $1+mn$ for two slopes of f in this test.

On $\mathcal D$ one has $s>0$ since otherwise $P_1=s\le0$. For $r\le0$ we have $P_1\ge s$, and for $r>0$ we have $P_1\ge r$ and $s\le P_1+f(r)\le(1+b)\delta$. Thus (5) applies for small δ, so $0<r<s$ and $\mathcal D$ is bounded. Each output has $0<T_1<\delta$ and $T_2<g(T_1)$.

On a P row the positive h condition reads $s\in I_w=\{z:w+f(z)>0\}$. Every component of this open set has its finite endpoints fixed by $L_w$. At infinite endpoints the limits are the corresponding infinities. The signed sum on a full component is consequently one if it contains the target, zero otherwise, except at endpoints. The remaining selection is exactly $0<t\le\delta,\ w\le g(t)$ on the target. Therefore

$$ \int_{\mathcal D} J\,ds\,dr=\operatorname{area}(C). \tag{6} $$

For T rows the parameters with $h>0$ are $r\in I_w$. Suppose $r_1<r_2$ give the same output $(x,w)$. Put $\Delta r=r_2-r_1$ and let q be the secant of f on this pair. Then $\Delta s=(1+q)\Delta r$ and $\Delta f(s)=(q-1)\Delta r$. Consequently for a secant p on the s pair,

$$ p(1+q)=q-1,\qquad
 \Delta P_1=q\Delta r,\quad\Delta P_2=\Delta r. \tag{7} $$

The value $q=-1$ is impossible. Since $p,q\ge-1$, we obtain $q\ge0$. Thus $P_1$ is nondecreasing, and the input gap is nondecreasing since $dq\le db\le1$, where d is the upper slope bound of g. The restriction $P_1>0$ is automatic on $h>0,\ A\le0$. For $s\le0$ we would have $A=h>0$, and for $s>0$ use $P_1\ge r$ when $r>0$, or $P_1\ge s$ otherwise. The selected roots are therefore a **prefix among the positive-h roots**.

It remains to handle components of $I_w$ that do not contain x. The row $R_w$ fixes every finite endpoint. A component strictly to the right of x starts above the target, so a prefix there contributes at most zero. A component strictly to its left cannot contain a root. Indeed if $r<x$ is a root, $D=x-r>0$, and $w+f(z)=h+f(z)-f(r)$ is positive for all $z\in[r,x]$. For $z<s$ use $f(z)\ge f(r)-(z-r)$. For $z\ge s$ use $f(z)\ge f(s)-(z-s)=f(r)+D-(z-s)$ and $z\le x$. Hence r and x belong to the same component. The component containing x contributes at most one. Altogether the signed count is bounded above by $\mathbf1_C(x,w)$.

The compact image $T(\overline{\mathcal D})$ misses $(\delta,0)$. Reaching it forces $h=0$ by the depth cut, so $s=r=\delta$, which gives second coordinate $-f(\delta)<0$. A neighborhood of the missed point meets C in positive area and has signed count zero. Formula (4) now gives an integral strictly below (6), a contradiction.


## 5. Proof of B

Let $[ -a,b ]$ bound the graph slopes as in B. The constant extension keeps the bounds. For either output $(t,v)$ of P or T,

$$v+f(t)=(1+mn)h$$

for two secant slopes of f. Take m between s and r and n from the corresponding starting depth to t. Here $1+mn\ge1-ab>0$. Thus the side of the graph determines the sign of h, and any point on the graph has a unique diagonal preimage. In particular both maps have singleton fibers over the origin. By properness, all parameters above sufficiently small points are small.

### How the two contacts cross the folded arm

Write the lower arm as $(t,v)$ in label order from E. For fixed small $s>0$, the equation for P to meet this arm, with r eliminated, is

$$ t+f(s-f(s)-v)-s-f(s)=0,\qquad r=s-f(s)-v. $$

For fixed small $r>0$, the equation for T to meet it is

$$ t-f(r+f(r)+v)-r+f(r)=0,\qquad s=r+f(r)+v. $$

Work on a short fixed lower arc including E. Each equation is negative at E and positive at the other end for sufficiently small fixed parameter. In the first case use $f(s-f(s))<s-f(s)$ at E, and in the second use $f(r)<r$. At the far end the limiting values are t and $t-f(v)>0$ by the thin cone. All roots are local as the fixed parameter tends to zero, since these limiting expressions are positive at every positive label.

At either type of contact with positive t we have
$$0<h\le .03t,\qquad .95t<r<s<1.05t. \tag{8}$$
For P, $h=f(s)+v$ and $t\ge s$ if $r\le0$, which would imply $s\le .01s+.01t$ while $t=s+f(s)\le1.01s$, impossible. For $r>0$ use $|D|\le .01s$ and $h\le .01(s+t)$. For T use $h=f(r)+v\le .01(r+t)$ and $t=r+D$, so $.99r\le t\le r+.01s$. These imply (8).

In a neighborhood of each root the two scalar left sides increase strictly with the lower label. The difference in each case is $\Delta t-q\Delta v$ for a secant q within the applicable window, by (8) and continuity. If the two arguments of f coincide, $\Delta v=0$ and the assertion follows directly. This explains the choice of (1). Each scalar function has just one zero, since all zeros are strict negative-to-positive crossings. The roots depend continuously on the fixed parameter by compactness and uniqueness.

Consequently at fixed s, as r increases from 0 to s the point P crosses the lower arm exactly once. It starts outside at $r=0$, and near $r=s$ lies inside just below the upper graph. It cannot meet the upper graph for $r<s$. At fixed r, T starts inside just after $s=r$ and is outside by $s=1.1r$ using the thin cone. It has exactly one lower crossing and cannot return to the interior in the local range. No other part of Γ is present there.

By section 2 some P contact has T interior. This holds for every sufficiently small positive s at its unique P contact, by connectedness and square exclusion. Fix $\sigma$ in the small range. If P is in the local closed domain, $h>0$ and both parameters are small, then $s>0$ and $r>0$. Indeed $s\le0$ implies $P_1=s\le0$, and $r\le0$ with $s>0$ is excluded as in (8), using $P_2\le .01P_1$. Increase s with r fixed until the P point hits the lower boundary. This occurs by σ since $P(\sigma,0)$ is exterior and r is small. Throughout $h>0$, so the upper boundary cannot intervene. At the hit T is interior, and the preceding single-crossing property for T proves that T was interior initially.

### Prefix selection on a folded lower arm

Take a small fixed closed disk around E where only the local arms occur, and intersect it with $\overline\Omega$ and the depth cut $t\le\delta$ to give a compact cap C. It shrinks uniformly to E as $\delta\downarrow0$. Define $\mathcal D=P^{-1}C$. All parameters and T images are small by properness and the singleton fiber. The side formula gives $h\ge0$ and the preceding argument gives $T(\mathcal D)\subseteq C$, including diagonal inputs. Full P rows now give $\int_{\mathcal D}J=\operatorname{area}(C)$ by (4) with P in place of T. This works for a lower boundary of positive area.

Consider two roots in (7) with $r_1<r_2$ and $P_2$ in C. In the rest of this paragraph subscripts label the two placements. Exclude targets on the upper graph, a null set. The side formula gives $h_1,h_2>0$. Now $q\ge(1-a)/(1+a)\ge1/3$, and
$$ \Delta r\le3h_2,\qquad t_2-h_2\le t_1\le t_2, $$
where $t_i$ is the depth of $P_i$. Indeed $h_2-h_1=q\Delta r$. The input estimate (8) holds at $P_2$ as it used only the upper bound on its second coordinate. Hence at every depth t on the segment between the inputs, both $r_1,r_2$ are in $[.8t,1.2t]$. For instance $r_1>.86t_2$ and $t\ge .97t_2$.

Traverse the segment from $P_1$ to $P_2$ in direction $(q,1)$. It stays below the upper graph since $v+f(t)$ starts positive and increases at rate at least $1-ab$ per unit increase in v. At each lower intersection, the orientation-preserving shear $(t,v)\mapsto(t-qv,v)$ makes the segment vertical. By (1) the lower arc is locally a graph directed toward increasing first coordinate. Its interior is on the smaller-v side, since the lower arm is traversed away from the tip with the domain to its right in the displayed coordinate plane. The segment can therefore only leave the domain at such a crossing. It cannot enter from outside or touch from outside. Because $P_2$ is in the closed domain, $P_1$ must be there too. The depth cut holds at $P_1$. The disk restriction causes no loss since all preimages of the near-zero target, and all their inputs, are uniformly small.

Thus a T row keeps only a prefix. Its signed sum is at most one and vanishes off $T(\mathcal D)$. This compact image misses $(\delta,0)$ exactly as in A. A half-disk inside C is missed because the axis point is interior to Ω. The two area evaluations contradict each other.

## 6. Proof of C

Fix one sufficiently small band $[A,B]$ in (2). All occurrences of a graph below refer to this band unless explicitly extended. Continue f linearly to $(0,0)$, constantly by zero on negative arguments and constantly beyond B. This extension is nonnegative, at most $s/100$ for $s>0$, and has Lipschitz constant at most $2/5$. The two row slopes from section 3 have lower bound
$$1-2/5-2/5-(2/5)^2=1/25.$$
Here the row secant formula follows by taking the two relevant secants of f in the difference of the row values. Each row is an increasing bijection, so P and T are proper continuous bijections, hence homeomorphisms. Equation (4) gives an area-preserving homeomorphism $H=T\circ P^{-1}$. The sign of h again agrees with the side of the extended graph. This construction concerns a single band. We must verify where it agrees with the actual boundary.

For each local lower point with depth in $(4A,B/4)$ section 2 supplies a true triangle with Q interior. The marked upper depths s and r obey (8) even before using a graph. Indeed $h=u+v$, $D=u-u_Y$, $0<r<s$ and $|D|\le .01s$ by the thin cone. Thus both marks are on the actual graph interval. By uniqueness of the P inverse, H maps **every** such lower point into Ω. The auxiliary line below A has not been used as a boundary contact.

Use a fixed local closed disk about E, intersected with $\overline\Omega$ and the cut $t\le\delta$, to give a cap C. Keep only the compact part $C_0$ at depths $64A\le t\le\delta$. The omitted part is in a cone of full vertical width $.02t$, giving
$$\operatorname{area}(C_0)\ge\operatorname{area}(C)-.01(64A)^2. \tag{9}$$

### Keeping the image inside the domain

For an input $(t,v)\in C_0$ we have $v\ge-f(t)$ and $|v|\le .01t$. Write $(x,w)=H(t,v)$. Then $h\ge0$, $|D|\le .4h$, $s=t-D$ and $h=f(s)+v$. Consequently
$$ .96t<r\le s<1.04t,\qquad .97t<x=t-h\le t,\qquad w=v+D\le .02x.$$
Thus $32A<x\le B/32$. If the output is exterior, $w>0$ since it is on or below the actual upper graph and the interval from that graph to the axis belongs to the closed domain.

Consider the exterior part of the open window
$$ 8A<x<B/7,\qquad 0<w<.06x. $$
Its H inverse misses Γ. Indeed $h=w+f(r)$, $r=x-D$ and $|D|\le .4h$, so $0<h<.1x$, and the input depth $t=x+h$ lies in $(4A,B/4)$. The input is strictly below the actual upper graph and no lower mark in this range can have exterior image. On the line $w=.05x$ the inverse input is exterior because $v=w-D>.01t$ using $h\le .06x/.996$. All computations take place in the local chart for small B, since the displayed bounds keep both coordinates small.

An alleged exterior output above can be connected to this line within the exterior part of the window. Increase w vertically to $.05x$. If no boundary point is encountered we are done. Otherwise consider the first hit and the lower boundary point with the largest v at that same x. They lie on the same local lower arm. Every boundary label between the two has depth between $x/2$ and $2x$ by the depth ratio assumption applied from each end. Their entire compact subarc is strictly inside the open window. A sufficiently thin exterior collar joins exterior points of approach at the two hits within this window. For precision, use the [Jordan–Schoenflies theorem](https://www.cosy.sbg.ac.at/~held/teaching/geom_mod/gm_slides.pdf) to straighten Γ to a circle. A slightly larger open arc and a sufficiently thin exterior radial strip about that arc map back inside the window by compactness. Both vertical approaches enter that strip. Above the maximum v in the direction of increasing w there is no further hit before $.05x$. This reasoning includes the case when the two hits agree.

The inverse of this connected exterior path misses Γ and ends in the exterior, so it must start in the exterior. This contradicts the choice of input in $C_0$. We have proved $H(C_0)\subseteq C$. In particular no quantitative modulus of the Schoenflies homeomorphism is required.

### Accounting for all smaller folds

The rectangle
$$ [\delta-F/8,\delta]\times[-F/8,0] $$
lies in C. Its depths are in the graph band and $f(x)\ge F-.4(\delta-x)\ge .95F$. To reach any point of the rectangle with H would require
$$ (1+.4^2)h\ge w+f(x)\ge .95F-F/8, $$
using the side factor at T. This forces $t=x+h>\delta$. Thus this entire rectangle is missed by $H(C_0)$. Its area is $F^2/64\ge64A^2$, whereas the loss in (9) is at most $40.96A^2$. Area preservation is impossible. This completes the proof of C and the theorem.


## 7. Checks on the scope of the result

### Three roots and an actual depth reversal

On the depth cell $[1,10]$, linearly join the following points in order on each arm. The second coordinate listed is absolute height.

| Upper arm | Opposite arm |
| --- | --- |
| $(1,.005)$ | $(1,.005)$ |
| $(3.98,.0199)$ | $(1.99,.00995)$ |
| $(4,.0299)$ | $(2,.015)$ |
| $(4.02,.0201)$ | $(1.99999,.005)$ |
| $(10,.05)$ | $(2.01,.01005)$ |
| | $(10,.05)$ |

Repeat toward E by scaling both coordinates by $10^{-n}$. The cell endpoints agree. All heights are positive and strictly under one hundredth of depth. The upper slopes are $.005,.5,-.49,.005$. The pair of slopes from the falling and rising edges gives $J=-47/200$. On the opposite arm the backwards segment has $\Delta t=-.00001$ and $\Delta v=-.01$. In the corresponding window f has slope $.005$, so $\Delta t-.005\Delta v=.00004>0$. The other edges satisfy (1) for every $q\in[-.49,.5]$. The projection $t-.005v$ is strictly increasing on the whole opposite arm, so the backwards segment creates no self-intersection. Thus test B includes actual depth reversals in the presence of negative J at arbitrarily small scales.

As a separate calculation on just the upper cell, extend it constantly to either side. For $x=3.98765$ and $w=.0001$, the equation $R_w(r)=x$ has exactly three roots. Ordered by r they are

| r | J |
| --- | --- |
| $59577/14975$ | $599/400$ |
| $399/100$ | $-47/200$ |
| $20274/5075$ | $203/400$ |

The four possible prefix counts are $0,1,0,1$. The diagnostic uses signs, not the absolute magnitudes of the three derivatives. The bundled script solves all affine pairs over the rational numbers. It also checks that the same f admits the product bounds of A against any graph with secants bounded in magnitude by $3/2$.

### Both arms fold on every initial portion

On a cell $[1,10^7]$ start both absolute heights at $t/200$. Replace the baseline on the upper arm over $[2,3]\cdot10^6$ by the following polyline scaled by $10^6$ in both coordinates. On the other arm use the same replacement scaled instead by $10^3$.

$$ (2,.010),\quad (2.5,.015),\quad (2.4,.017),\quad (3,.015). $$

The middle segment goes backwards and the last segment goes down in height. The first segment stays below the interior of the latter two on common depths, and the last two meet only at their shared endpoint. These arcs are simple, their height ratios are less than $.01$ and their earlier-to-later depth ratios are less than two. The endpoints agree with the baseline. Repeat the cell toward E by scaling by $10^{-7n}$, with integer $n\ge1$.

In each cell take the scaled interval $[1,10^6]$ on the upper arm. No fold from that or an adjacent cell enters it. In unscaled coordinates $\delta=30000$ gives $F=150$. Conditions (2) hold. Neither arm is a graph in any full neighborhood of the tip. There are also repeated heights on each arm. To obtain full Jordan examples for either construction, use sufficiently small scaled copies at both ends of a horizontal segment, rotate one end construction by 180° and join corresponding physical upper and lower terminal points by separate arcs in the middle strip on their respective sides of the axis. Take the terminal cuts at complete cell boundaries. This gives the required two support rays with the center on the open segment. No symmetry of the two joins is required.

## 8. What was checked and what remains

The Lean 4.20.0 check covers 37 public theorems, including 12 carried forward and 25 additions. It includes the positive ratio sweep under the winding hypotheses, the two scalar gap orders, the order of all preimages at a common output, the graph prefix implication, finite signed cancellation, the left-component exclusion, depth and shear estimates for a folded arm, and the area budget and omitted-rectangle inequalities. The audit checks actual theorem dependencies against the three standard Lean axioms listed in the README.

The analytic and topological parts of the theorem are **paper proofs**. These include localization from a Jordan curve, passing to a connected limiting family, applying the area formula, converting row crossings into the signed integral, the geometric crossing direction for the folded arm, and the exterior collar argument. The Python checks concern the displayed examples. Neither the audit nor those computations establish the entire theorem in Lean. No claim of priority or external peer review is made.

**Next objective.** The first unresolved case in the signed calculation is a selection of separated roots in one T row. Two selected positive roots separated by a discarded negative root contribute two. The product or local chord tests rule this out, while a general folded curve supplies neither estimate. A proof would need to exclude those extra contributions or bound their total by less than the forced missing area. The band argument also leaves open tips with no sufficiently wide controlled intervals or with long backtracking excursions in the opposite arm. Independently, arbitrary Jordan curves have not been shown to admit the initial system of support rays. These are gaps in this approach to the general conjecture.
