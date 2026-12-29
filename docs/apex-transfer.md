# What a fixed-apex transfer can and cannot force

December 28, 2026 · Square Peg research · The general conjecture remains open.

**A full winding transfer can occur with four distinct vertices and no inscribed square through the apex.** It can even occur in both orders. The examples below each have an inscribed square elsewhere. This tells us where the proof has to use more of the curve.

**New square criteria.** In a triangle with two acute base vertices, each order of a putative transfer imposes a constraint on the *entire* arc through the apex. We prove two ways of contradicting it. One bounds successive contacts and the other maximizes a tilted height. Either can be used at either end. Neither requires the arcs to be graphs.

There is also a local theorem. Suppose a Jordan curve has two distinct points, at each of which a closed angle of width strictly below $\pi/2$ contains the curve. At each point suppose one incident arm has a limiting secant direction and the other fails to converge to that same direction. **Then the curve inscribes a nondegenerate square.** The arms may backtrack infinitely often. This local extension is a paper proof. The triangle tests are verified in Lean with the external winding implication. Section 7 gives the verification boundary.

## 1. The test and the two orders

Orient the curve positively and use the bounded domain $\Omega$. For distinct curve points $B,U$ put
$$
 P=B+i(U-B),\qquad Q=U+i(U-B).
$$
Use signed distance $\rho$ positive in $\Omega$ and write $(p,q)=(\rho(P),\rho(Q))$. At every placement, $B,U,Q,P$ form a square. Four of the six distances equal $L=|U-B|$ and two equal $\sqrt2 L$. A solution means $p=q=0$ at the **same pair**, with $L>0$.

In triangle coordinates take $A=(0,0)$, $D=(-l,-h)$ and $E=(r,-h)$ with $l,r,h>0$. The Jordan curve lies in the closed triangle and visits all three vertices. Let $T$ be the open arc through $A$ from $E$ to $D$, and $J$ the opposite open arc from $D$ to $E$. The base angles are acute. At either end a positive-size square with all four points in the closed domain is impossible if that end is a vertex, since its two perpendicular neighbors would have to fit inside an acute angle.

The [earlier loop](graph-cap.md#8-a-graph-free-test-using-any-finite-set-of-marks) successively moves one mark at a time. Starting at $(A,D)$ it visits $(A,E),(D,E),(D,A),(E,A),(E,D)$ and returns to $(A,D)$. Each mark makes one positive turn. Under square exclusion [Hugelmeyer’s Lemma 1](https://arxiv.org/pdf/2301.01340) gives odd winding of $(p,q)$ on this loop. A passage across the first quadrant must therefore occur on a motion with $A$ fixed. The closed opposite arc is compact and misses $A$, so the entire motion has a positive side bound.

## 2. Exact counterexamples to forcing the square at the apex

Take $h=1,l=r=2$ and the polygon with vertices
$$
 A,\quad D,\quad M=(-1/4,-3/8),\quad N=(-1/4,-1),\quad E.
$$
Hold $B=A$ and move $U$ along $J$. The first-quadrant passage starts $16/19$ of the way from $D$ to $M$ and ends $1/5$ of the way from $M$ to $N$.

| Stage | $U$ | $P$ | $Q$ |
|---|---|---|---|
| Start | $(-10/19,-9/19)$ | $(9/19,-10/19)$ inside | $(-1/19,-1)$ on the curve |
| Turn at $M$ | $(-1/4,-3/8)$ | $(3/8,-1/4)$ inside | $(1/8,-5/8)$ inside |
| End | $(-1/4,-1/2)$ | $(1/2,-1/4)$ on the curve | $(1/4,-3/4)$ inside |

Both predicted paths lie to the right of $x=-1/4$ throughout these two segments, where the polygon agrees with the triangle. Affinity on each segment verifies the strict interior assertions between the endpoints. Both $|U_x|\ge1/4$ and $-U_y\ge3/8$, with equality together at $M$. Thus **all six distances are at least $\sqrt{13}/8$** over the closed passage.

The winding on the six steps is $+1$. No square uses $A$. An exact square elsewhere, in order $B,U,Q,P$, is
$$
 \tfrac1{28}\big((-7,-19),(11,-28),(20,-10),(2,-1)\big).
$$
Its side is $9\sqrt5/28$.

**Both orders can contribute.** Take these vertices in order, dividing all coordinates by $40$,
$$
 (0,0),(-80,-40),(-10,-15),(-15,-40),(15,-40),
 (10,-15),(18,-23),(11,-18),(16,-40),(80,-40).
$$
This polygon admits full passages with both $B=A$ and $U=A$, with total winding $+1$ and no apex square. Inserting $(-60,-40)/40$ after $D$ preserves these facts. Both polygons have the square
$$
 \tfrac1{16}\big((5,-16),(14,-16),(14,-7),(5,-7)\big).
$$

The [pentagon check](../tests/test_obtuse_apex.py) and [both-order check](../tests/test_obtuse_both_roles.py) use rational arithmetic. For each edge and $B=A$, they intersect both affine predictions with every closed polygon edge, including collinear overlaps. The two sets of parameter intervals overlap only at $U=A$. Every square through $A$ admits this positive ordering. To compute the loop winding they subdivide the motions at all boundary hits, verify the signs on all cells and count signed positive-real crossings. These finite calculations concern the examples alone.

## 3. One order controls the entire arc

Assume there is no square. By [the three-mark theorem](../SquarePeg/ThreeMarks.lean), one fixed connected component of $\{p>0,q>0\}$ has the following property. For any three prescribed distinct marks, a balanced pair in that component uses at least one of them. This uses the external winding input. Take the marks $D,E,V$ for any other $V$. The two supporting angles exclude $D,E$ as either mark in that component. Therefore $V$ must occur.

Each projection of the component is connected and avoids $D,E$, so it lies in one of the open arcs. Together the projections cover both. Consequently one of the following two alternatives holds uniformly.

- For every $B\in T$ there is $U\in J$ with $P,Q\in\Omega$, and every $U\in J$ has such a partner in $T$.
- The same holds with $T,J$ exchanged.

This does not require a continuous choice of partner. It uses a single connected component chosen before $V$. [PartnerCoverage.lean](../SquarePeg/PartnerCoverage.lean) gives the part needed in the triangle, with a single order for every mark of $T$. The same reasoning applies to any two supporting right angles, with arbitrary intervening arcs.

## 4. Returning to the curve after the first placement

Consider the first order. Write $B=(x,-s)$, $U=(u,-t)$ and $d=h-t$, the excursion of $U$ above the base. Then
$$
 P=(x+t-s,-s-x+u),\quad Q=(u+t-s,-t-x+u).
$$
The height of $Q$ above the base is positive, so $x-u<d$. A vertical ray above $P$ meets the original boundary at some $(x',-s')$ with
$$
 x'=x+h-s-d,\qquad s'<s+x-u<s+d,\qquad u+d>x.               \tag{1}
$$
No uniqueness of this hit is required.

Choose numbers $a,b$ with $0\le a<h$, $b\ge0$ and put $H=h-a$. Assume only the following inequalities on $J$.
$$
 u\le0\ \Longrightarrow\ d\le a,\qquad
 u+d>H\ \Longrightarrow\ d\le b.                        \tag{2}
$$
The second bound applies only beyond the indicated slanted line. With $B=A$, the first hit has $0\le s'<-u$, so $u<0$. Hence $x'\ge H$ and $s'<a$.

**Return inequality.** After the apex step and $n$ more steps, for every integer $n\ge0$ with $nb\le H$, there is a boundary mark satisfying
$$
 x_n\ge (n+1)H-\frac{n(n+1)}2 b,\qquad x_n\ge H,
 \qquad s_n<a+nb.                                       \tag{3}
$$
Indeed, if $(n+1)b\le H$ then $h-s_n>b$. This point cannot belong to $J$, since $x_n+h-s_n>H$ would give $h-s_n\le b$. It is above the base, so it belongs to $T$. Its next partner has $u+d>x_n\ge H$, giving $d\le b$. Formula (1) increases $x_n$ by more than $H-(n+1)b\ge0$ and increases depth by less than $b$. This proves (3) by induction.

The side support $hx_n\le rs_n$ gives the strict necessary condition
$$
 \boxed{h\left((n+1)H-\frac{n(n+1)}2 b\right)<r(a+nb).}  \tag{4}
$$
The zero-return inequality is the earlier apex estimate. Equality in the reverse test is enough to contradict (4). A simpler necessary bound is
$$
 H^2<b(2r-H).
$$
Indeed (4) implies that the lower bound on $x_n$ is strictly below $r$. For $b>0$ take $n=\lfloor H/b\rfloor$ and expand $(H-nb)((n+1)b-H)\ge0$. For $b=0$ take arbitrarily large finite $n$.

For the second order reverse the horizontal coordinate and exchange the two base marks. This interchanges the predictions. Use $l$ in place of $r$ and choose fresh bounds in (2). If the two orders both fail, the curve has a nondegenerate square.

**A class including the pentagon.** With $h=1$, $l=r=2$, suppose
$$
 u\le0\Rightarrow d\le5/8,\qquad
 u+d>3/8\Rightarrow d\le1/24,\qquad
 u\ge0\Rightarrow d\le1/3.
$$
The first order would need (4) for $n=6$ with $a=5/8$, $b=1/24$. The two sides are both $7/4$, impossible. The reverse order already fails at $n=0$ with $a=1/3$. In the pentagon the highest fold has $u+d=3/8$ exactly. Everywhere beyond that line the opposite arc is on the base. This explains why the strict cut in (2) matters. The earlier uniform strip of width $1/3$ cannot cover a rise of $5/8$.

In the argument one can choose only finitely many placements for the given test. Their positive side lengths have a positive minimum. The new contacts need not be endpoints of the original passage. No limiting zero-size configuration is used as a square.

## 5. A slope test that does not require a uniform strip

In the same orientation set $g=h-s$ and $z=r-x$. Suppose some boundary point at $x_0<r$ has $g_0\ge m(r-x_0)$ for some $m>0$. Assume that points of $J$ satisfy
$$
 u+d>x_0\quad\Longrightarrow\quad
 (1+m+m^2)d\le m^2(r-u).                                \tag{5}
$$
Then this order is impossible.

At any boundary mark with $x\ge x_0$, $g>0$ and $g\ge m z$, a candidate $U\in J$ with $u+d>x$ would satisfy
$$
 (1+m+m^2)d\le m^2(r-u)<m^2(z+d),
 \qquad (1+m)d<m^2z\le mg.
$$
The mark itself cannot be in $J$, since substituting $u=x,d=g$ is impossible. It is therefore on $T$ and has a partner. Formula (1) gives $x'>x$ and $g'>g-d$. Hence
$$
 g'-m(r-x')>g-m(r-x)+mg-(1+m)d>g-m(r-x).
$$
The first improvement, starting at $x_0$, gives a strictly positive value. Maximize $g-m(r-x)$ on the compact boundary portion $x\ge x_0$. The maximum is positive. The same step would strictly increase it again, a contradiction. This single maximum precludes even returns with arbitrarily small increments.

The [combined Lean implication](../SquarePeg/ReturnSlope.lean) allows (4), its width consequence or (5), independently for each orientation. In the eleven-vertex example in §2 take $x_0=3/2$ and $m=1/2$ in either frame. Both upper witnesses have height $1/4$. Past each slanted cut, (5) requires slope at most $1/7$. The opposite arc there is flat. The two large central excursions do not affect this argument.

## 6. Local theorem at two acute corners

Here the containing triangle and its apex are no longer needed. At each of **two distinct points** assume the entire Jordan curve lies in some closed angle of aperture strictly smaller than $\pi/2$ based at that point. At each one, at least one incident arm has a limiting unit secant from the corner, and the other does not converge to the same unit vector. The arm with the limit may differ at the two corners. In particular two distinct limiting directions at each corner suffice.

**Claim.** These hypotheses force an inscribed square with positive side.

Call the corners $E,D$. At $E$ the positive traversal arrives on $J$ and departs on $T$. We will rule out the assignment $(B,U)\in T\times J$ covering both arcs in §3. The same argument at $D$ rules out the other order, since the incident arms exchange roles there.

If the arm with a limit is outgoing, reflect the whole picture and reverse the traversal so the reflected curve remains positively oriented. Simultaneously exchange $B,U$. Reflection anticommutes with the quarter-turn, interchanging the predicted points after the exchange. Thus the forbidden assignment remains outgoing first, incoming second. Here we use coverage of **both** projections in §3. We may assume the incoming arm has the limiting ray.

### Ordering the two arms even when they backtrack

Place $E$ at zero with the containing angle pointing left, strictly inside $x<0$ away from zero. For a sufficiently small radius truncate both incident arms at their first exits from the open disk, starting at the tip. Together these portions form a simple crosscut from the incoming exit through zero to the outgoing exit. Close it by the counterclockwise circle arc from the outgoing exit to the incoming exit. The resulting Jordan loop is positive, since the unbounded side along its circular portion is on the right.

The original curve and this loop have identical oriented germs at zero. Their indices differ by a constant near zero off the common germ, because cancellation leaves a closed chain away from zero. Each index takes both 0 and 1 arbitrarily near zero. Thus the constant is zero. In particular the ray pointing right is exterior near zero. Its rim point cannot lie on the closing arc, since the open radial segment to such a point would be inside the loop and misses the crosscut. Consequently the outgoing exit is above the incoming exit in the angular order about the leftward axis.

The incoming arm stays in an arbitrarily narrow angular strip about its limiting ray after the disk is made small. In a slightly wider sector containing the original angle and this strip, the initial incoming arc from the tip to the rim is a crosscut. Its complement has an upper and a lower side, distinguished by the two rim intervals. The outgoing exit lies on the upper rim interval. The open outgoing arc up to that exit avoids the crosscut and must be on this upper side. The part of the sector strictly below the strip belongs to the lower side. Thus the outgoing arm also avoids that lower region locally, including any folds before its first exit. Other parts of the curve stay away from zero by compactness and injectivity.

### The local maximum

Use coordinates $(-z,g)$ and tilt the leftward reference ray slightly below the limiting incoming ray. Since the original angle is strictly acute, the tilt and the angular strip can be chosen small enough to retain $z>0$ away from zero. Both arms locally have $g\ge0$. The nearby closed domain lies in the same local sector, since an angular interval outside it connects to the external ray within the small disk. For arbitrarily small $k>0$ we can achieve
$$
 0\le d\le k u\quad\text{on the incoming arm at }(-u,d).
$$
The outgoing arm has directions bounded away from the limiting ray along some sequence tending to zero. By the ordering just proved these departures must be on the upper side. Fix $m>0$ below the slope of such a subsequence, then take the tilt and strip narrow enough that
$$
 k<\frac{m^2}{1+m+m^2},\qquad g>m z
 \quad\text{at arbitrarily near outgoing points}.
$$
For example choose a positive angular separation $\eta$ attained along the subsequence, use $m=\tan(\eta/2)$, and take the tilt and strip width much smaller than $\eta$.

As $B\to E$, every partner $U$ with both predictions inside tends to $E$ uniformly over the choices. Otherwise a subsequence would limit to a nonzero square in the closed domain with one vertex at the strictly acute support. Both predictions therefore approach $E$ too.

In a small closed disk in the chart, intersect the closed domain with $z\le z_0$. For small enough $z_0>0$ the cap misses the disk rim because the original wedge has $z$ bounded below by a positive multiple of radius. All partners and predictions of its outgoing points are then in the chart. Maximize $g-m z$ on this compact cap. The maximum is positive by the subsequence. It cannot be in the interior of the domain, since a small upward move at fixed $z$ would increase it. It cannot be at zero or on the incoming arm, where $k<m$. It is at an outgoing point $B=(-z,g)$.

Take its partner $U=(-u,d)$. The predicted points have coordinates
$$
 P=(-z+g-d,\ g-(u-z)),\qquad Q=(-u+g-d,\ d-(u-z)).
$$
Strict interior gives $u-z<d$. Therefore
$$
 (1+m+m^2)d\le m^2 u<m^2(z+d),\qquad (1+m)d< m^2 z\le m g.
$$
So $g-d>0$. The point $P$ remains in the cap since its depth $z-(g-d)$ is smaller. Its score increases by $m(g-d)-(u-z)>0$, contradicting maximality. This rules out the assignment at $E$. Repeating at $D$ completes the proof by §3. Every placement used in the contradiction has distinct base marks. The limiting argument above is only for localization.

## 7. Verification and what is still missing

| Result | Verification |
|---|---|
| Common order, actual vertical contacts, finite returns, width and slope tests | Lean 4.20.0 with the defining function, embedding and winding input. See [PartnerCoverage](../SquarePeg/PartnerCoverage.lean), [SuccessiveContacts](../SquarePeg/SuccessiveContacts.lean), [ApexTransfer](../SquarePeg/ApexTransfer.lean) and [ReturnSlope](../SquarePeg/ReturnSlope.lean). |
| Three polygons with no apex square | Exact rational checks of these examples, including a square elsewhere in each. |
| Local two-corner theorem | Paper proof. [AcuteReturns](../SquarePeg/AcuteReturns.lean) verifies the strict score improvement in the local coordinates. The ordering, chart, compact localization and limiting-direction arguments are on paper. |
| Three contacts straddling any given point | [The degree proof](acute-triples.md) is on paper. Lean verifies the equal-height step for a supplied connected family. |

The exact three-contact argument in the companion note keeps the same prescribed point between two genuine marks. The point is a vertex at each end of the selected family and need not remain a vertex throughout it. At an intermediate configuration the two contacts have equal height, making an axis-aligned square with three boundary contacts and the last corner strictly inside. This is a separate result from the return tests.

**What remains.** A hypothetical counterexample with two acute supports has a selected end where the outgoing-first assignment persists. If one arm there has a limiting direction, both arms must converge to it. Otherwise neither has a limiting direction. The next local question is whether the bound in §5 at successively smaller scales, together with the strict order in the exact families, prevents both alternatives. A common ordered pair with the two different third contacts would settle the missing fourth contact. A common single mark does not. Arbitrary Jordan curves also need not have two acute supports. These issues leave the unrestricted conjecture open.

**Review record.** With four concurrent workers the lead handled the partner-order proof, the combined Lean implication, the tilted maximum, integration and checks. The other assignments covered successive contacts and their formalization, exact polygon counterexamples and adversarial review, and signed degree with continuation. The latter two independently checked the local orientation. The polygon reviewer also checked the degree signs. The ten planned roles were consolidated into these assignments. The full topology has not been independently formalized.
