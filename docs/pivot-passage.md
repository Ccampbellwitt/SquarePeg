# Continuing through the equal-radius pivot

Square Peg research · December 29, 2026

**Main result.** For the prescribed 216° spiral tip, a connected family reaches an actual fourth boundary contact at positive size under either of two phase bounds. The first allows the untwisted angle to vary by 331° on the incoming tail. The second allows 691° measured from the lowest phase anywhere on the curve to the highest phase on the indicated tail. Both include limiting, folded arms. Section 2 gives a separate pair of radial comparisons that imply the same conclusion.

**Why the choice of family matters.** There are two Jordan completions with exactly the same moving triples and the same alternating radial inequalities. On one motion every prediction stays inside. On the other there are infinitely many fourth contacts with sides tending to one in the original coordinates. The [worked example](pivot-example.md) also gives an explicit positive square on the first completion. There is a stronger obstruction. On the first curve, the [entire connected component](pivot-detour.md) containing the alternating triples misses the fourth contact, even if the free marks can cross the pivot. Two opposite starting signs cancel on this component. We can instead select a component carrying a positive sum of starting signs.

## 1. The missing sign at a pivot

Put the marked tip $P$ at the origin. Write $r_X=|X|$. For three boundary marks $A,B,C$ consider
$$
 C-A=i(B-A),\qquad Q=B+C-A .
$$
The four points in order $A,B,Q,C$ are a square whenever $A\ne B$, with one boundary membership left to check. In particular
$$
 C-iB=(1-i)A,\qquad Q-(1+i)B=-iA .
$$
At $A=P$ one has $C=iB$. The predicted corner is $(1+i)B$, the side is $|B|$, and nothing has collapsed.

At a positive quarter turn $C=i s B$ with $s>0$ the exact relations are
$$
 Q=\tfrac{1+s}{2}(1+i)B,\qquad
 r_Q=\frac{r_B+r_C}{\sqrt 2},\qquad
 r_Q-\sqrt2 r_B=\frac{r_C-r_B}{\sqrt2}.
$$
The alternating signs bracket a moving reference radius. To force the contact by a sign argument one needs the signed distance from $Q$ to the **curve**. Indeed if $B\to B_*$ and $(1+i)B_*$ is interior, then
$$
 |Q-(1+i)B_*|\le |A|+\sqrt2|B-B_*|
$$
keeps every sufficiently close prediction interior. This applies even to sequences with exactly the same limiting pair.

## 2. The continuation theorem

Let $\Gamma$ be a positively oriented Jordan curve with bounded interior $\Omega$. Take a continuous lift $\theta$ of the polar angle along the curve from $P$ back to $P$, omitting $P$ itself. Use degrees throughout, converting to radians in exponentials. Assume
$$
 T_X=\theta_X+360\log_2 r_X\longrightarrow
 \begin{cases}0&\text{on departure},\\216&\text{on arrival}.\end{cases}
$$
The hypotheses include exact logarithmic arms near the tip. Angles elsewhere may reverse. Write $m=\min\theta$ on the punctured boundary. Let $W$ run from the **last** minimum to the incoming end, omitting $P$. For each $y\ge m$ let $L(y),R(y)$ be the smallest and largest radii on $W$ at lifted angle $y$. Each fiber is nonempty and compact by continuity and divergence at the tip. The lift records all turns.

**Theorem.** A compact connected set of three-contact triangles from a sufficiently small incoming anchor reaches a fourth contact if
$$
\begin{aligned}
 R(y)&\le\sqrt2 L(y-45)+L(y+90) && (y>m+405),\\
 R(y)&\le\sqrt2 L(y+45)+L(y+270) && (y>m+315).
\end{aligned}\tag{1}
$$
On this set the side has a positive minimum. All six distances are at least that minimum. No perimeter order along $\Gamma$ is required. Without (1) the same continuation reaches a fourth contact or one of the two explicit configurations in §6 with a strict violation of the corresponding inequality.

For example, (1) holds if the ratio of larger to smaller radius is at most $\sqrt2$ on pairs of $W$ with both angles above $m+315$ and lifted difference exactly 45 in magnitude. The tests in §7 allow different information as input.

## 3. Comparing different turns without ordering the folds

As in [the previous lift argument](lifted-rise.md), $\theta$ extends continuously to $D=\overline\Omega\setminus\{P\}$. By Jordan–Schoenflies, $D$ is homeomorphic to a closed disk minus one boundary point, so the argument lifts. For clarity, untwist by rotating each circle by $360\log_2 r$ degrees. This is an orientation-preserving homeomorphism fixing the origin. The two terminal arcs then lie in arbitrarily narrow cones about 0 and 216. In a small punctured disk the sector strictly between these cones counterclockwise from 0 to 216 lies inside, and the other sector lies outside. One way to see this is to compute the winding difference at two test rays by replacing the tails in their cones by radial arcs, preserving the winding about both test points. A short counterclockwise arc between the test points across the outgoing ray enters the positively oriented side exactly once. The winding values of a positive Jordan curve are zero and one. This proves the sector claim, including with folds.

The missing sector gives an argument branch in $(-\epsilon,216+\epsilon)$ on the nearby untwisted domain. A sufficiently small connected relative neighborhood of $P$ still connected after removal of $P$ exists by the closed-disk parametrization. The branch agrees there with $T$ by comparison on the tails. Hence $\theta\to+\infty$ throughout $D$ as $X\to P$. Its minimum is achieved away from $P$ and must be on the boundary since a short circular motion decreases angle at an interior point. Thus $\theta_Q>m$ for $Q\in\Omega$.

We need two comparisons.
$$
 \begin{array}{ll}
 r_Y\le R(\theta_Y) & (Y\in\Gamma\setminus\{P\}),\\
 L(\theta_Y+360j)<r_Y & (Y\in D,\ j\ge1\text{ integral}).
 \end{array}\tag{2}
$$
In the $(\theta,T)$ plane extend the lifted image of $W$ leftwards by the horizontal ray at its starting height for $\theta<m$. The resulting line is proper and simple. Its height is bounded and tends to 216 on the right. The two sides are distinguished by large positive and large negative heights. Indeed, compactifying the line by infinity gives a Jordan curve, and on the left a vertical line crosses the straight part once transversely. At large positive angles a point a fixed amount above or below the limiting height is on the corresponding side, by a vertical ray to infinity.

The rest of the punctured boundary, excluding the initial point of $W$, is connected and disjoint from this line. Its outgoing end tends to height zero, so it lies below. Moving vertically upward from any such point hits $W$, proving the first comparison. For the second comparison translate the extended line by $(-360j,-360j)$. It misses the lifted $D$. Its added ray is left of $m$, and a common point on the remaining part would represent the same physical point with two different values of the single lift on $D$. The lifted $D$ is connected and above the translated line, as seen near the incoming end. A vertical ray downward must hit the translated copy strictly below its start. Undoing the translation preserves radius, which proves (2). This argument requires no continuous selection of a point in any angular fiber.

## 4. Letting two marks cross the pivot

Choose $E$ at the last occurrence of $\theta=m+135$ on $W$. Move the anchor $B$ backward along $W$ from a sufficiently late fixed mark $B_0$ to $E$. Let $C$ move on the **entire boundary circle**, and set
$$
 A=\frac{(1-i)B+(1+i)C}{2},\qquad
 Q=\frac{(1+i)B+(1-i)C}{2}.
$$
The residual is the signed distance of $A$ from $\Gamma$, positive inside and negative outside. Among its zeros select the compact set $K$ specified by
$$
 Q\in D,\qquad 135\le u=\theta_B-\theta_Q\le495,
 \qquad v=\theta_C-\theta_Q\ge225 .\tag{3}
$$
At $C=P$ assign $v=+\infty$. No condition is placed on $\theta_A$ or on the order of the three marks.

At the former equal-radius pivot $A=P,\ C=iB$, the congruence for $u$ gives $u=315$ and at lifted gap $\theta_C-\theta_B=90$ one gets $v=405$. Both inequalities are strict. At $C=P$ one has $A=(1-i)B/2$ and $Q=(1+i)B/2$, again $u=315$. Thus neither pivot is an endpoint imposed by our constraints. There is no claim that a particular branch crosses either pivot.

The compact anchor arc gives a finite upper bound on $\theta_B$ and hence on $\theta_Q$. This keeps $Q$ uniformly away from $P$ by §3. Condition (3) is closed, including at $C=P$ by divergence of the boundary lift. All coincidences of vertices would give $Q=B$, contradicting $u\ge135$. Therefore $K$ is compact and its nonempty subsets inherit the strictly positive minimum of $|B-A|$ on $K$. Define the closed set of exits $J$ inside $K$ by
$$
 Q\in\Gamma\quad\text{or}\quad u\in\{135,495\}\quad\text{or}\quad v=225.
$$
At $E$ an interior prediction is impossible because $\theta_Q>m$.

The scalar degree of the selected zeros at $B_0$, computed in §5 with the positive boundary orientation for $C$, is $+1$, and they miss $J$. Consequently **one connected component of $K$ meets both this initial slice and $J$**. Here are details to cover possible branching. Otherwise the characterization of components by clopen neighborhoods in a compact metric space, followed by finite subcovers of $J$ and the initial slice, gives a clopen subset of $K$ containing all initial zeros in $K$ and missing $J$. This subset is compact and relatively open in the full residual zero set by the strict conditions off $J$, also at the two pivot types. Isolate its slice in an open subset of the parameter circle with zero-free boundary. The same open set isolates the corresponding slices at nearby anchors by compactness of the subset and its complement in the full zero set. Excision and homotopy invariance of the scalar degree make the degree locally constant along the anchor interval. The slice at $E$ is empty, a contradiction.

This argument gives a connected compact family. It neither singles out an initial zero in advance nor requires a continuous choice of one triangle for every anchor.

## 5. The signed count on the small initial slice

As $B_0\to P$ on the incoming arm, (3) forces $\theta_Q\to+\infty$, hence $Q\to P$ by compactness away from $P$. Then $C=(1+i)Q-iB$ and $A=B+C-Q$ tend to $P$. Work first in the exact model. Write, for $C\ne P$,
$$
 c=v-u,\quad w=C/B=s e^{ic},\quad z=A/B=e^{-45i}(1+iw)/\sqrt2,
 \quad q=Q/B=e^{45i}(1-iw)/\sqrt2 .
$$
We have $c\ge-270$. For $-270\le c<-90$, $\alpha=\arg(1-iw)$ lies in $[0,180)$, so $u=315-\alpha\le315$ and $v<225$. At $c=-90$ the two radii ratios $s=2^{90/360}$ or $2^{-126/360}$ give $|q|<1/4$. Hence $T_Q=216-u+360\log_2|q|<0$, impossible. For $c>-90$,
$$
 s=2^{-(c+\delta)/360},\qquad
 \delta=0\ \text{for incoming } C,\quad \delta=216\ \text{for outgoing } C .
$$
Here $1-iw$ avoids the nonpositive real axis, since at $c=270+360j$ for $j\ge0$ one has $s<1$. Use its principal argument $\alpha$ so $u=315-\alpha$. This fixes
$$
 F_Q=T_Q=45+\alpha+360\log_2|q|-144 .
$$
At $C=P$ or $c\to+\infty$ the value is $-279$. Measure angles and phases in radians for differentiation and put $\lambda=\log 2/(2\pi)$. Then
$$
 F'_Q=(\lambda+1/\lambda)\frac{s\cos c}{|1-iw|^2}.
$$
The maxima occur at $90+360j$ with $j\ge0$, decreasing with $j$. The first outgoing maximum is below $-48$ degrees. The second incoming maximum is negative, and the first is between 37 and 38 degrees. Thus the only admissible interval has incoming $C$ and endpoints
$$
 46.902<c_-<46.903,\qquad 133.319<c_+<133.320,
$$
where $F_Q=0$. On this interval $|\alpha|<45$, so both angular restrictions are strict. The inside values are exactly the open interval on this lift.

For $A$ put
$$
 F_A=-45+\arg(1+iw)+360\log_2|z|,\qquad
 F'_A=-(\lambda+1/\lambda)\frac{s\cos c}{|1+iw|^2}
$$
with the same radian convention for the derivative. The argument is single valued since $s<1$. The values at $c_-,90,c_+$ lie respectively in $(-343,-342),(-1180,-1179),(-471,-470)$ degrees. An incoming $A$ needs $F_A\in360\mathbb Z$ and an outgoing $A$ needs $F_A\in-216+360\mathbb Z$. The endpoints give no residual zeros.

| Mark $A$ | Decreasing levels | Increasing levels | Net signed degree |
|---|---|---|---|
| Incoming | $-360,-720,-1080$ | $-1080,-720$ | $3-2=1$ |
| Outgoing | $-576,-936$ | $-936,-576$ | $-2+2=0$ |

A descending crossing at the incoming boundary enters the interior, and one at the outgoing boundary leaves it. This accounts for the signs. The [integer enclosures](../tests/test_pivot_seed.py) use the [earlier phase checks](../tests/test_lifted_seed.py) and certify the brackets and level lists.

For the limiting case, take any sequence of selected initial zeros as the anchor approaches $P$. Passing to subsequences fixes the arm of $C$ when it is nonzero. The equations for $s$ and $T_Q$ then have errors tending to zero in logarithmic and angular coordinates. The lower bound on $T_Q$ and bounded $u$ keep $|q|$ away from zero. Neither $C=P$ nor $c\to\infty$ is possible by the strict limiting value $-279$. Every limiting zero therefore lies at one of the nine crossings above. In particular $z$ is bounded away from zero there. A limit on the boundary for $Q$ is impossible since its phase is strictly inside at every such crossing.

Take nine disjoint small closed intervals of $c$ about the crossings. The strict inside and angular conditions for $Q$ persist on each by the sector argument of §3. To see the lift, the prescribed value $T_B-315+\alpha+360\log_2|q|$ is strictly inside the limiting sector, and the lift on $D$ is unique in its slightly enlarged interval of width less than one turn. At each pair of interval endpoints the signs of the residual for $A$ persist by the same sector argument, now applied modulo a turn. Parametrize $C$ on a fixed short incoming tail from a mark with $c$ below all nine intervals to a mark with $c$ above them, beyond which $c$ stays larger. For late enough $B_0$, all crossings lie on this tail. On the inverse image of each open interval the degree agrees with that of $c$ minus its central level, multiplied by the crossing sign. Indeed the straight-line homotopy after applying that sign never vanishes on the boundary, and excision gives degree one for the level function by its endpoint signs on the tail. This allows arbitrarily many folds. The total degree is still $+1$ even though the actual number of roots can change.

### Selecting a component that cannot cancel

On an exact tip give each of the nine starting points the sign of its crossing. For a component $S$ of $K$ sum the signs of all starting points belonging to $S$. **Every component with a nonzero sum reaches an exit.** Indeed if $S$ missed $J$, separate $S$ by a clopen neighborhood from $J$ and all other starting points, a disjoint compact set. This uses that $S$ is a component, so no point in it has a connected component meeting the other set. The degree argument in §4 gives sum zero, a contradiction. Since the sum over all components is one, some component has positive sum. This is the precise sense in which the fourth contact forced under (1) belongs to the same selected family.

In the [component example](pivot-detour.md), the two incoming $-1080$ roots cancel on one component. They give no contribution to the positive sum. A selection rule requiring the family to be the one with alternating radii could lose the nonzero degree. Even two simple roots of opposite sign can be forced to connect to each other if they are the only roots in a region with no exits.

For a limiting tip even an infinite set of starting zeros admits a related selection. For a clopen subset of $K$ take the scalar degree of its slice at $B_0$, using isolation in the circle. This is finitely additive, and vanishes whenever the subset misses $J$. The compact metric space $K$ has only countably many clopen sets, since each is a finite union of basic open sets from a countable base. Starting with $K$, split successively by the enumerated clopen sets and retain a piece of positive degree at each split. The nested compact sets meet both the initial slice and $J$, so their intersection does too. The intersection is one component because no clopen set separates its points, and it contains the entire component of any of its points. This gives a component with arbitrarily small relative clopen neighborhoods of positive initial degree, even without assigning signs to individual zeros.

## 6. Two ways to miss the fourth contact

Take a point of the connected family in $J$. If $Q$ is on $\Gamma$ we are done. For interior $Q$ there are only two calculations.

**At $u=135$ or $495$.** Write $B=t(-1+i)Q$ with $t>0$. Then
$$
 C=(1+i)Q-iB=(1+t)(1+i)Q,\qquad r_C=\sqrt2 r_Q+r_B.
$$
We have $v=45+360j$ with $j\ge1$, so $y=\theta_C>m+405$. Apply (2) to $C$ and $Q$ to get $R(y)\ge r_C$ and $L(y-45)<r_Q$. The angle $y+90$ is $\theta_B$ plus $j$ or $j-1$ turns. Since $B$ is on $W$, even a zero shift gives $L(y+90)\le r_B$. Consequently
$$
 R(y)>\sqrt2 L(y-45)+L(y+90).
$$

**At $v=225$.** Write $C=-t(1+i)Q$ with $t>0$. Then
$$
 B=(1-i)Q+iC=(1+t)(1-i)Q,\qquad r_B=\sqrt2 r_Q+r_C.
$$
Now $u=315$, so $y=\theta_B>m+315$. Since $y+45=\theta_Q+360$ and $y+270=\theta_C+360$, both comparisons in (2) with a positive shift apply. Hence
$$
 R(y)>\sqrt2 L(y+45)+L(y+270).
$$
Both exits contradict (1), proving the theorem. The strict inequalities persist even if the input comparisons are weak.

## 7. Two phase tests

Let $W_+=\{X\in W:\theta_X>m+315\}$ and set
$$
 H=360\log_2\left(2^{3/8}+2^{-3/4}\right)
   =331.0154589\ldots\ \text{degrees}.
$$
Either of the following alone guarantees a positive fourth contact on the family of §§4–5.

1. $\sup_{W_+}T-\inf_{W_+}T\le H$.
2. $\sup_{W_+}T-\inf_{\Gamma\setminus\{P\}}T\le H+360$.

For the first, each relevant radius ratio satisfies $L(y+d)/R(y)\ge2^{(-d-H)/360}$. In (1) the two sums of coefficients before multiplying by $2^{-H/360}$ are $2^{5/8}+2^{-1/4}$ and $2^{3/8}+2^{-3/4}$. The second is the smaller and gives equality at the threshold.

For the second write $F_X=2^{T_X/360}=r_X2^{\theta_X/360}$. At an interior prediction $F_Q>\inf_{\Gamma\setminus\{P\}}F$. Indeed, move radially inward from $Q$ until first contact. The lifted angle stays fixed, so the contact cannot be $P$ by the divergence in §3. At the first exit of §6,
$$
 F_C=2^{1/2+v/360}F_Q+2^{(v-u)/360}F_B
 \ \ge\ 2^{13/8}F_Q+2^{-1/4}F_B.
$$
There is a mark of $W_+$ at least as high in phase as $C$ by (2). At the second exit
$$
 F_B=2^{11/8}F_Q+2^{1/4}F_C.
$$
The smaller coefficient sum is $2^{1+H/360}$ in the second display. The first sum corresponds to more than 710 degrees. Both exits therefore contradict the second test. This proof uses no radial ordering along a ray.

## 8. What is verified and what remains

[PivotPassage.lean](../SquarePeg/PivotPassage.lean) checks the pivot identities, a local interior criterion, the angular exit algebra, positive separation on compact sets, selection of a component with positive signed sum for a finite slice, reconnection of a cancelling pair, and the connected-family square implication given the clopen degree and comparison inputs. The planar lifting, separation, degree calculation and the construction of those inputs are paper proofs. The interval computations run separately in Python.

A square-free completion of this spiral model would have to realize one of the two exact exits of §6, in addition to the earlier quarter-turn rise. The next question is whether both mechanisms can coexist on such a completion. The proof does not derive (1) for arbitrary returns. There is also no reduction of a general Jordan curve to the prescribed spiral tip. The unrestricted conjecture remains open.
