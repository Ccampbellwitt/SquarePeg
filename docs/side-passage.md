# Following one positive component through arbitrary angular reversals

December 29, 2026

**Result.** For a positive Jordan curve with the prescribed 216° spiral at $P$, including limiting phases, one marked family detected by positive initial degree either reaches the fourth boundary contact at positive size or crosses every sufficiently small side length away from $P$. In the second case there is a point $Z\ne P$ on the boundary such that, along at least one side approaching $Z$, the maximum length of a straight exterior segment tends to zero. In particular a square is forced if at every other point the two one-sided secants have distinct limiting directions. At each other point one can instead use the exterior test in §5, [a single 1-Lipschitz exterior access arc](side-access.md), or the [two-graph test](side-cusps.md), even at a cusp with coincident directions. No estimate on the angular reversal of either arm is used.

This is a paper proof. The unrestricted joining arc and the general Square Peg conjecture remain open. [Explicit examples](side-exits.md) show why simply deleting the reversal hypothesis from the earlier pointwise exclusion fails.

## Setup

Write $D$ for the closed Jordan domain, $\Omega$ for its interior, and $\Gamma$ for its boundary. Use $P=0$, angles in degrees, and the continuous lift $\theta$ on $D\setminus\{P\}$ with $T=\theta+360\log_2 |z|$ tending to 0 on departure and 216 on arrival. In positive parameters for $B,C$ on $\Gamma$ put
$$
 A=((1-i)B+(1+i)C)/2,\quad Q=B+C-A,\quad C-A=i(B-A).
$$
Require $A\in\Gamma$. For the third parameter use $X$ increasing along the positive arc $B\to C$ as in the [marked diagonal argument](angle-passage.md). Its two residuals besides the side equation are the inside-positive signed distance $F$ at $A$ and $H=\det(Q-A,X-A)$. Use the tests in [the seed calculation, §1](angle-seed.md) except for the angular inequalities. Keep the cyclic order, all winding and observer labels, and
$X\in(A,Q)$, $W_X=180$. Keep $Q$ interior until contact. **Drop both
inequalities involving $w,x$.** Set
$$
 s=|B-A|=|B-C|/\sqrt2,\qquad r_A=|A-P|.
$$
A mark at the tip is allowed. The number $s$ is now the slice variable.

## 1. A conical portion of the seed

Take $K=5$. The following properties hold for all sufficiently small sides $0<s\le b$ with a fixed $b>0$.

* In the selected space there are no points with $r_A=Ks$.
* At each fixed side $s_0\in(0,b]$, the zeros with $r_A<Ks_0$ have
  total isolated degree $+1$ for $(F,s-s_0,H)$ in the oriented variables
  $B,C,X$. Their closure has $Q$ interior.
* The only cutoff here is the ratio of two lengths.

Here $F$ and $H$ are the signed distance of $A$ and the determinant
from the marked seed calculation. The [outward interval test](../tests/test_angle_lifts.py) checks that 5 is larger than every
$r_A/s$ among the 164 noncollapsed exact model triangles up to similarity,
including both orders and both sides of the predicted corner.
It compares the upper bound of $|A|^2$ with the lower bound of $25|B-A|^2$ before filtering. It follows that for every fixed $K'\ge5$, the interval $[5,K']$ is free of ratios $r_A/s$ at all sufficiently small sides. In particular $s/r_A\to0$ on the outer portion $r_A>5s$ as $s\downarrow0$.

To see the separation, normalize at the tip by the model similarities
to $s=1$. In any fixed closed cap all four points have bounded radii, and no
two square vertices coalesce. In a limit of vanishing phase errors the
three boundary marks are on the model arms or at zero. The prediction $Q$ belongs to
the closed model domain or is zero. If $Q=0$, then
$B=(1+i)A/2$, $C=(1-i)A/2$, contrary to the two allowed phases at equal
radius. If $A=0$ then $C=iB$, equally impossible. If $B=0$ or $C=0$,
rescale further to $|Q|=1$. The two lost-mark checks in §5 of the
marked seed calculation apply even without a lower bound on $w$ because
$T_A-T_Q\in[-216,216]$ fixes the relevant residue to $90$ or $-90$.
The resulting $T_C$ or $T_B$ is forbidden. Thus the surviving limit is
a noncollapsed model triangle. No model hit has $Q$ on the boundary,
and none has $r_A\ge 5$ in this normalization. This proves the needed
uniform margins. In particular no root at small enough scale can enter
through the cap wall.

Use the sector isotopy in the marked seed calculation with these margins.
For fixed sufficiently small $s_0$ all capped vertices stay within
$(K+2)s_0$ of the tip. Thus the same compactness argument applies
uniformly over the isotopy. At that fixed scale $X$ cannot converge
to $A$ by cyclic order, to $Q$ by interiority or to $B,C$ by square
geometry. The arc parameter remains continuous, and the selected zeros
are isolated from the complementary zeros by the locally constant
labels. No rescaled convergence of individual winding labels is needed.

At the exact end the cyclic and two sets of winding tests already
select the same nine base roots **before** imposing angular cutoffs,
as checked in the loop of test_angle_lifts.py. The observer equation
has degree one along every such short arc. In the original
$(\theta_B,c)$ chart with $c=\theta_C-\theta_B$,
$s$ along a fixed model root is a positive constant times
$2^{-\theta_B/360}$. Its derivative there has the same negative sign
as that of $r_Q$. Thus replacing $r_Q$ by $s$ leaves all nine signs
unchanged. Excision and the same triangular product degree give $+1$.
This proves the assertions.

## 2. One component through all positive truncations

Fix $0<d<b$ and retain the seed at side $d$. For $0<e<d$ take the
closure $K_e$ of the selected triples restricted to
$$
 s\ge e,\qquad s\ge d\ \text{or}\ r_A\ge Ks .
$$
Take the closure in the compact parameter space, as in [the marked proof](angle-passage.md). At positive side the marks $A,B,C,Q$ remain distinct. Among solutions with $Q$ interior, membership is relatively open away from the side faces by the same order, segment and local constancy checks. The only ends besides a fourth contact are the inner seed
$I=\{s=d,\ r_A<Kd\}$ and the outer face
$J_e=\{s=e,\ r_A>Ke\}$. The cap wall is empty for $s\le b$.
All vertices remain distinct on each truncation, with side at least
$e$. If there is a fourth contact on an active component, there is a
positive square on the required connected family. Assume henceforth
that no such contact occurs, in particular under square exclusion.

For a clopen part $U$ of $K_e$ take its initial degree on $I$. If it
misses $J_e$ and contact, that degree is zero. Indeed the slice degree
is locally constant between end levels and zero above the diameter.
It starts at zero below $d$ since the outer low end is absent. On
crossing $d$ only the isolated inner seed contributes a jump. Outer
zeros at $d$ have the same degree on the two sides by compact isolation
and excision. This proves the assertion without any regularity of the
level sets. Consequently every component with positive initial degree
in arbitrarily small clopen pieces meets $J_e$ or contact.

One can keep the same seed while removing the side cutoff. Take
$e_n\downarrow0$, so $K_{e_n}$ increase. Call a component active if
every open neighborhood contains a clopen piece of positive initial
degree. The active locus is closed since a neighborhood witnessing
inactivity contains only inactive components after shrinking to a
clopen neighborhood. Every level has an active component by finite
clopen refinement and total degree one.

Each active component at level $n+1$ contains an active component at
level $n$. Otherwise its compact intersection with $K_{e_n}$ has a
finite clopen cover there with no positive clopen subpieces. The union
also has no positive clopen subpieces by disjoint refinement. Its
complement in $K_{e_n}$ is compact and disjoint from the chosen
component. A positive clopen piece in the larger space avoiding this
complement restricts to a clopen piece of the same positive degree in
that union, a contradiction. The seed $I$ is identical in all spaces. In particular $K_{e_n}\subset K_{e_{n+1}}$ and all inclusions preserve the initial weight by preimage on clopens.

Thus the closed subsets of $I$ belonging to active components at each
of the first $n$ levels have the finite intersection property. Indeed one can work backwards from the last level of any finite prefix, then use that its first selected component meets $I$. Compactness gives a single common seed. Its components increase, and their connected union $S$
contains triangles with arbitrarily small side **outside the cap**.
If one reaches a fourth contact we stop at that finite positive
truncation. Otherwise this union has one continuous marked family in
the sense of connectedness, with no path selection asserted.

For every $0<e<d$ this same union contains a compact connected subset
in $r_A>Ks$, $e\le s\le b$ meeting both $s=e$ and $s=b$. Indeed take a large enough selected component reaching $s<e$ on the outer part. To connect
that part to the inner seed it must leave the closed outer band through
$s=b$, since its lateral cap wall is empty. If no component crossed the
band, separate its two level faces by a clopen partition and attach
the outer lower part to one side and the rest to the other. This would
disconnect the chosen compact component. In particular all sufficiently
small side lengths occur out of the cap on the same family.

For an exact germ, a finite initial slice gives positive signed sum on each selected component by [finite charge](../SquarePeg/AnglePassage.lean). For an infinite slice the assertion is precisely positivity on clopen pieces in every neighborhood at each truncation. Nothing assigns an isolated degree to a non-open component. The construction selects one common starting point across these side truncations. It does not identify a preassigned component of a different, angularly truncated space.

## 3. What an exterior ray would contradict

Write $\Theta_R$ for a lift of the argument about $R$ on $D\setminus\{R\}$ and $V_R=\Theta_R(C)-\Theta_R(Q)$. At the moving apex $A$ the [observer identity](angle-observer.md) gives $U_A=\Theta_A(B)-\Theta_A(Q)=315$. The short chord turn and the zero opposite winding of $B\to C$ give
$$
 V_A=315+90=405.
$$
This also holds at positive-side limits by continuity, since $Q,C$ remain distinct from $A$. Take a fixed parametrization of $D$ by the closed unit disk. The image of the straight segment between the preimages of $Q,C$ misses $A$, with its open part in $\Omega$. It meets every ray from $A$ in its open part, because even the open interval between the endpoint angles has length greater than 360.

Define
$$
 E(a)=\sup\{h\ge0:\exists |u|=1,\quad a+tu\notin\Omega\quad(0<t<h)\}.
$$
Allow $+\infty$ and boundary tangencies. For every $h>0$ the set $E\ge h$ is closed by compactness of directions. Uniform continuity of the disk map and its inverse give the following bound, with $\mu(s)$ the supremum of the diameters of such segment images for pairs in $D$ at distance at most $s$.
$$
 E(A)\le s+\mu(s),\qquad \mu(s)\longrightarrow0 .
$$
Indeed $|C-Q|=|A-C|=s$. The same estimate holds on the closure of the positive-side configurations at fixed side by using the path for the limiting tuple directly. At arbitrary side $E(A)$ is finite. See [the paired cut proof](side-observers.md) for a second test exchanging the two radii at $A,C$.

## 4. A shrinking outer crossing cannot return to the initial tip

At every sufficiently large lifted angle $y$ choose boundary marks of
least and greatest radius on its fiber. These extrema are on the
outgoing and incoming tails, respectively. Indeed the fibers are
compact, both tails meet the angle, and their phases tend to 0 and 216.
Interior points on the fiber cannot be radial extrema of the closed
domain. Neither chosen mark can serve as $A$ in an outer configuration
of sufficiently small side with $|A-P|>5s$.

Suppose otherwise along a sequence $y\to\infty$. Since
$s/|A-P|\to0$ on that part of the family, both $Q$ and $C$ approach
$A$ on the scale $|A-P|$. On a sufficiently small punctured
neighborhood of $P$ in the domain the coordinates $(\theta,T)$ lie
in the open strip
$$
 -\epsilon<T<216+\epsilon,\qquad 216+2\epsilon<360.
$$
The horizontal coordinate is the lifted angle. In these coordinates
the physical point $A$ has no other copy in the strip, because its
copies shift both coordinates by the same integer number of turns.
Slit the strip vertically from $A$ upward for the greatest-radius
choice and downward for the least-radius choice. The slit misses the
lifted domain other than $A$ by the extremal property. The slit strip
is simply connected, so the physical argument about $A$ lifts on it.

The points $Q,C$ can be joined in a punctured neighborhood of $P$
avoiding $A$ whose entire image stays in that strip. Indeed use a
segment between the preimages in the parametrizing closed disk. It
tends uniformly to the tip parameter, and its open part lies inside.
The endpoints have angle differences from $y$ tending to zero:
their physical direction differences tend to zero modulo a turn,
their logarithmic radius differences tend to zero, and the common
phase strip has width strictly less than a turn. Thus both endpoints
are in one small rectangle about the slit origin in lifted coordinates.
That rectangle, with the same vertical slit, is connected and maps
injectively to a polar chart. The physical cut from $A$ along its
radial line in the chosen direction is absent from that chart, so
the argument has a branch of width 360 there. By connectedness it
differs from the slit-strip lift by a single constant. The resulting
increment from $Q$ to $C$ cannot be 405. This contradiction excludes
both extremal choices. To ensure the small rectangle is wholly in
the strip, first use narrower phase bounds at large angles than the
ones used to define the strip.

Choose one such pair of barriers on the two tails at radii less than
$5b$. The arc between them through $P$ can be made to lie entirely
in $|Z-P|<5b$. All outer crossings of $[e,b]$ start at their upper
end away from this arc. They avoid both barriers, so the whole
$A$-projection of each crossing lies in the complementary compact
arc $J$ missing $P$. This gives a uniform positive lower bound
$\operatorname{dist}(P,J)$ for these apex radii. The same conclusion
holds for limits of such crossings.

## 5. An obstruction on a single side of a second point

Suppose none of the selected components in §2 reaches a square. Take compact connected outer crossings $T_n\subset S$ of $[e_n,b]$ for $e_n\downarrow0$. Pick one apex from the low face of each. On a subsequence these converge to $Z\in J$, hence $Z\ne P$.

**Claim.** On at least one of the two open half-arcs approaching $Z$ we have $E(a)\to0$. Here convergence is along the entire side, including points between the selected apices.

Suppose instead that for some $h>0$ there are marks with $E\ge h$ arbitrarily close to $Z$ on each side. Closedness gives $E(Z)\ge h$. Choose a fixed $0<t<b$ with $t+\mu(t)<h$. The apices of solutions at side $t$ in the closure of the selected family form a compact set missing $Z$, by §3. Pick two of the indicated marks cutting out an open arc about $Z$ disjoint from that compact set.

For large $n$, choose the component of $T_n\cap\{s\le t\}$ containing the chosen low point. It must meet $s=t$. Otherwise a clopen neighborhood of the component there missing $s=t$ would be clopen in $T_n$ and miss its upper face. Throughout this connected subset the apex avoids both cutting marks by §3. It starts inside the open arc and must leave it to reach $s=t$, which is impossible. This proves the claim. No collapse point was used to connect the positive-size triangles.

**Sufficient condition.** For each $Z\ne P$ it suffices to have some $h_Z>0$ and a sequence on each side tending to $Z$ with exterior segments of length $h_Z$. The directions can all differ. The constant can depend on $Z$, and no segment is required at other nearby marks. Under this test one finite truncation already contains the desired square on a compact connected component of positive initial degree. Its side and all six vertex distances are at least that truncation's $e_n>0$.

One can localize this test further. Every apex on $S$ has $E(A)<\infty$ by §3. Its connected image stays in one component of this set. In testing a candidate $Z$ one may restrict to the closure of that component. A fixed mark with a clear ray to infinity cannot be crossed by the apex.

## 6. Geometric classes with no bound on polar folds

A [single exterior segment](side-access.md) at the proposed second point gives the two barrier sequences by a crosscut argument. Even an exterior path given locally by a 1-Lipschitz graph works after a shear. The shear is used only to construct the cuts. The 405° comparison is in the original metric. Another [argument by extrema](side-cusps.md) covers two continuous graphs on a common half-interval, regardless of whether the exterior lies between them.

Here is a direct application requiring no choice of an access path in the hypotheses.

Suppose at $Z\ne P$ the directions from $Z$ along the two arms have limits $v_1,v_2$ with $v_1\ne v_2$. The arms need not be graphs or differentiable. Exactly one of the two open angular gaps is locally exterior on every closed subinterval of directions within it. To see this, take disjoint narrow sectors about the limiting rays and a small disk meeting no other boundary. Points on opposite gaps lie on opposite sides. Indeed join them by a short circular test arc crossing one sector. The mod-two intersection with its arm is one, by the change from radius zero to radius larger than the test radius with both angular ends avoided. This parity can be computed by a polygonal approximation relative to the two test points, since the winding difference is stable. The other arm and the distant return miss the test arc. Shrinking the sectors proves the assertion.

Let $u$ bisect the exterior gap. On either arm take points $a\to Z$ and follow $a+tu$ for $0\le t\le h$ with one fixed sufficiently small $h>0$. For all sufficiently late $a$ the segment misses the other arm and $Z$. In fact the angle between $v_j$ and $u$ through the exterior gap is less than 180°. Positive combinations of these two directions have norm bounded below by a positive multiple of the sum of the coefficients, and their directions stay a positive angle from the other limiting ray. These statements persist for the actual starting directions. Choose the disk small enough to exclude the other arm there. The final point is exterior, and the last boundary hit belongs to the starting arm. Its time tends to zero, since the entire limiting segment $Z+tu$ for $0<t\le h$ is exterior. Consequently the last hits supply exterior segments of length at least $h/2$ on both arms. This is precisely §5.

This proves the square conclusion for a limiting 216° tip with distinct one-sided secant limits at every other point. The more general test also covers arbitrary local continuous graphs, using each chart's transverse exterior direction. The original spiral can itself have arbitrarily many folds. The proof does not require a second point to have secant limits in order to state the obstruction.

## 7. Status and review

[SidePassage.lean](../SquarePeg/SidePassage.lean) treats closedness, localization and transfer of positive support, compact selection from finite prefixes, the numerical consequences of the observer lifts and the conditional alternative on one truncation. The degree construction, geometric isolation, crossings and the exterior barriers are paper proofs. The [interval calculation](../tests/test_angle_lifts.py) is a finite computation.

Parallel work covered positive localization and the slit proof, geometry and the two-arm barrier, and counterexamples and observer turns. The lead checked the signs, combined the arguments, gave the one-sided vanishing proof and prepared the formal statements. The topology and geometry derivations were checked independently. A second geometry review checked the graph cusp argument and vertical angle branches. The two-sided access lemma received independent topology and geometry checks, followed by a separate check of the shear bound. The full ten-role rotation did not run.

The remaining obstruction is a second point with vanishing straight exterior reach on an entire approaching side. It has no 1-Lipschitz exterior access in any orthonormal chart and no two-graph cusp chart. One must rule out a transfer there using square exclusion or force a fourth contact before reaching it. The calculation does not show that every Jordan curve admits the starting spiral.
