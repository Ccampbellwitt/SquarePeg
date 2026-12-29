# Excluding the backward quarter turn with folded arms

This is a paper argument for the [pivot continuation](pivot-passage.md), including the limiting tip. It rules out the entire $v=225$ exit and the $u=495,\ v=405$ exit under a bound on angular reversals. The argument uses no pitch or radial growth bound. A separate comparison excludes the remaining forward exits.

## 1. Hypotheses and conclusions

Orient the Jordan curve $\Gamma$ positively from $P=0$ back to $P$. Use the lifted polar angle $\theta$ in degrees on the closed Jordan domain minus $P$. The phase $T_X=\theta_X+360\log_2 r_X$, where $r_X=|X|$, tends to 0 on departure and 216 on arrival. Split the punctured boundary at the last point $M$ of minimum angle $m$. Write $V$ for the arc from $P$ to $M$ and $W$ for the arc from $M$ to $P$, with $P$ omitted from both.

Assume for each ordered pair $X$ before $Y$ on the indicated arc that
$$
 \theta_Y-\theta_X<45\quad\text{on }V,\qquad
 \theta_X-\theta_Y<45\quad\text{on }W.\tag{1}
$$
Thus either arm may fold repeatedly. The bounds apply to total excursions between any two marks of that arm.

Take the compact family from §§4–5 of the pivot continuation. Its anchor $B$ lies on $W$ and moves from a sufficiently late mark back to the last mark of angle $m+135$. The three boundary marks satisfy
$$
 C=A+i(B-A),\qquad Q=B+C-A,\qquad
 135\le u=\theta_B-\theta_Q\le495,\qquad v=\theta_C-\theta_Q\ge225,
$$
with $v=+\infty$ at $C=P$. On any connected subset meeting that initial slice and keeping $Q$ interior, the lifted gap $\theta_C-\theta_B=-90$ is impossible. In particular the component carrying positive initial degree must reach $Q\in\Gamma$ or an exit with
$$
 u\in\{135,495\},\qquad \theta_C-\theta_B\in\{270,630,990,\ldots\},
 \qquad r_C=\sqrt2 r_Q+r_B.\tag{2}
$$
There is a uniform positive lower bound on the six pair distances on this component, as in the pivot continuation.

## 2. Winding labels

Write $[X,Y]_{\Gamma}$ for the positively directed boundary arc and $\ell_{XY}$ for this arc closed by the straight chord from $Y$ to $X$. At the initial slice the three marks occur in cyclic order $B,C,A$, and
$$
 \operatorname{wind}_Q\ell_{BC}=\operatorname{wind}_Q\ell_{CA}=0,
 \qquad \operatorname{wind}_B\ell_{CA}=0.\tag{3}
$$
Here are details for limiting tips. By the initial slice calculation all possible limits of the relative angles have $45<c=\theta_C-\theta_B<135$ and $a=\theta_A-\theta_B>225$. Indeed on the incoming model one has $a=\arg(A/B)-F_A$, and on the outgoing model $a=\arg(A/B)-F_A-216$, with $\arg(A/B)>-135$ and the levels listed in §5 of the pivot continuation. The mark $C$ is incoming. The model value $s=r_C/r_B=2^{-c/360}>3/4$ gives
$$
 |Q/B|^2=(1+s^2+2s\sin c)/2>2^{1/4}.
$$
For example the left side exceeds $(1+9/16+3\sqrt2/4)/2>5/4>2^{1/4}$. All strict margins persist for late anchors by compactness of the finite list of limits.

Condition (1) puts $C$ after $B$, and any incoming $A$ after $C$. An outgoing $A$ follows $C$ through $P$ in cyclic order. All marks of $[B,C]_{\Gamma}$ have radii at most $(2^{45/360}+o(1))r_B$ by (1) and terminal phase convergence. On $[C,A]_{\Gamma}$ the incoming angles exceed $\theta_C-45$ and any outgoing angles exceed $\theta_A-45$. These portions are uniformly near the relevant ends as $B$ tends to $P$. Since $c-45$ is bounded away from zero and the outgoing limiting phase is smaller, the entire second arc has radius strictly below $r_B$ for late anchors. The same disk bounds apply to the chords, proving (3).

The cyclic order and the integers in (3) persist on the indicated connected set. The marks never coincide, $Q$ is interior and the chords in question miss their test points by the square geometry. Each directed arc varies continuously via the Jordan parametrization, including through $P$. Since the triangle $B,C,A$ excludes $Q$, adding the three loops gives
$$
 \operatorname{wind}_Q\ell_{AB}=1.\tag{4}
$$

## 3. Moving a test point by whole turns

We record a signed intersection argument valid without transverse crossings of the original arcs. Work in the plane with coordinates $(\theta,\log r)$. For a boundary mark $S\ne P$ use the lifted arc from $P$ to $S$. For a fixed positive integer $h$ and $B\in W$, consider the downward ray starting at
$$
 Z_h(B)=(\theta_B-360h,\log r_B).
$$
The starting point misses the entire lifted boundary by uniqueness of the angle at each physical point. Let $N_h(S,B)$ be the signed count of this arc crossing that ray, positive for increasing angle. We use it when the endpoint angle differs from the ray angle. Truncate near departure where all angles exceed the ray angle. For continuous arcs the count is the total change of argument around $Z_h(B)$ minus the endpoint difference on the branch cut along the downward ray, divided by a full turn. This agrees with the signed count for transverse polygonal paths. It is additive on concatenation and unchanged as the ray origin moves while missing the arc and keeping the endpoints off the ray. For any compact motion of $B$ away from $P$ one truncation works throughout.

Put $b=\theta_B$ and $x=b-360h$. Then
$$
 |x-\theta_S|\ge45\quad\Longrightarrow\quad N_h(S,B)=0.\tag{5}
$$
If $x\le\theta_S-45$, move $B$ backward on $W$ to $M$. The moving angle stays strictly below $\theta_S$ by (1), and at the end it is below $m$. If $x\ge\theta_S+45$, move $B$ forward on $W$ toward $P$. The moving angle remains strictly above $\theta_S$. For sufficiently late $B'$ any point $X$ on the fixed arc $[P,S]_{\Gamma}$ with $\theta_X=\theta_{B'}-360h$ must be near departure. Uniformly at those points,
$$
 \frac{r_X}{r_{B'}}=2^{h+(T_X-T_{B'})/360}\longrightarrow 2^{h-216/360}>1 .
$$
Thus the ray misses the arc for a late finite $B'$. This proves (5) without moving the observer through the tip.

## 4. The forbidden gap

Suppose $\theta_C=b-90$. Then $C/B=-is$ for $s>0$, and
$$
 A/B=(1+s)(1-i)/2,\qquad Q/B=(1-s)(1+i)/2 .
$$
Since $Q$ is interior, $s\ne1$. In particular $\theta_A=b-45+360k$ for some integer $k$. If $s<1$ then $u=315$, and if $s>1$ then $u=495$ because $u=135$ would give $v=45$.

Condition (1) excludes $C$ after $B$ on $W$. In the boundary order from $P$ back to $P$ we therefore have $C,A,B$, by the cyclic order. If $A\in W$, (1) gives $k\le0$. If $A$ precedes $M$ then $C,A\in V$ and $\theta_A-\theta_C=45+360k$ gives $k\le-1$.

Suppose first $k\le-1$. Every point of $[C,A]_{\Gamma}$ has angle strictly below $b$. On the $V$ portion its angle is below $\theta_C+45$, and on any $W$ portion it is below $\theta_A+45$. The chord $AC$ lies strictly in the sector between the rays of angles $b-90$ and $b-45$, except for its endpoints. Hence the closed loop $\ell_{CA}$ winds $k$ times about $P$, since the closing chord adds $-45$ degrees. Its winding about $B$ is zero by (3).

But the winding difference must vanish. Indeed the chord misses the segment $PB$, and all possible hits of its open segment by $[C,A]_{\Gamma}$ occur at $x=b-360h$, $h\ge1$. The gaps of $x$ from both endpoint angles are at least 45, so every signed count on this arc is
$$
 N_h(A,B)-N_h(C,B)=0
$$
by (5). Only finitely many rays can meet the compact lifted arc. To see the relationship to the winding difference explicitly, consider $(X-B)/X$ along the closed loop. It lies on the negative real ray precisely for $X$ on the open segment $PB$. Near such a crossing the imaginary part has the sign of $\sin(\theta_X-b)$, so the total signed count gives the winding difference up to an overall sign. Equivalently approximate the compact lifted arc with fixed endpoints by a transverse polygonal path in the lifted plane. A sufficiently close approximation preserves every count and both windings after projection, since the path avoids the finitely many relevant ray origins, the endpoints miss the rays, and the projected loop avoids $P,B$. This contradicts $k\ne0$.

The only remaining case is $k=0$, with $A,B\in W$. By (1) the entire arc from $A$ to $B$ has angles in $(b-90,b+45)$. The chord $BA$ has angles between $b-45$ and $b$. If $u=315$, the ray $PQ$ has angle $b+45$ modulo a turn. If $u=495$, it has angle $b-135$ modulo a turn. Thus in either case $\ell_{AB}$ misses $PQ$ and winds zero times about $P$ by the angular interval. Its winding about $Q$ must also be zero, contradicting (4). This proves the forbidden gap assertion.

By §6 of the pivot continuation, $v=225$ requires $u=315$, now impossible. At $u=135$ or $495$, one has $v=45+360j$ for $j\ge1$, so the only gap below $270$ was precisely $-90$. This proves (2).

## 5. A stronger radial test

For $y\ge m$, write $L(y)$ and $R(y)$ for the least and greatest radii on $W$ at lifted angle $y$. At an exit in (2) put $y=\theta_C$. Then $y>m+405$. The turn comparisons in §3 of the pivot continuation give $R(y)\ge r_C$ and $L(y-45)<r_Q$. Now $y-270$ is $\theta_B$ plus a nonnegative whole number of turns. Therefore $L(y-270)\le r_B$, including the unshifted case because $B\in W$. Consequently
$$
 R(y)>\sqrt2 L(y-45)+L(y-270).\tag{6}
$$
Under (1), the weak reverse of (6) for every $y>m+405$ suffices for a positive fourth contact on the selected family. In particular nonincrease at exactly $+270$ in curve order on $W$ from angles above $m+135$ suffices, because (1) orders every such pair by its angle.

A different sufficient condition is
$$
 \operatorname{osc}_{W,\ \theta>m+135} T
 \le 360\log_2(2^{5/8}+2^{3/4}).
$$
Indeed, for an oscillation bound $H$ on this tail,
$L(y-d)/R(y)\ge 2^{(d-H)/360}$ for $d=45,270$. The two terms on the right side of (6), after division by $R(y)$, sum to at least $2^{-H/360}(2^{5/8}+2^{3/4})$. This excludes strict excess. The threshold is approximately $607.987$ degrees, so a bound of $607$ degrees suffices. A bound of $608$ does not follow from this calculation.

The two-arm excursion restriction is additional to the spiral tip limits. This proof does not rule out larger reversals or the remaining forward exits for arbitrary completions.
