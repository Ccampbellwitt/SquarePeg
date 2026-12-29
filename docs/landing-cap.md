# A cusp with one graph at a selected landing

This is a paper argument. It uses the area map of [the graph cap proof](graph-cap.md), §§4–6, with a change in the contact hypotheses. It requires only a local chart at the selected point. The two Jordan components can exchange roles.

## 1. Local input and conclusion

Put the proposed landing point at zero and rotate the axes. Suppose both arms have the same limiting direction, the positive horizontal axis. Suppose at least one arm is locally a graph over this axis, with Lipschitz constant less than $\sqrt 2-1$. The other arm may turn back in depth arbitrarily often.

Use the traversal for which the three genuine contacts occur in the local order $A,B,C$ and the missing vertex lies in the component on the **left**. Denote this component by $L$ and the other by $R$. In particular, reverse the traversal for the case with original order $C,B,A$ and exterior missing vertex. This changes the name of the component on the left without reflecting the square. The equations in the original oriented plane are
$$
 C=A+i(B-A),\qquad Q=B+C-A,\qquad Q\in L.
$$
The incoming arm contains $A$ and the outgoing arm contains $C$. The point $B$ belongs to one fixed arm, the same for the entire collection of placements. Each role covers a punctured initial segment of its arm. For each role, the placements used to cover marks approaching zero have all vertices tending to zero. We require all three contacts to stay in the punctured local chart, where the two arms are disjoint.

**Claim.** This collection is impossible under square exclusion. Thus a landing with the stated straddling and coverage properties is excluded at this cusp. The proof also works if the common direction hypothesis is replaced, *after* obtaining the stated collection, by the bound $|y|\le m x$ on both local arms for some $0<m<\sqrt 2-1$ at least as large as the graph Lipschitz constant. In the common direction case choose such an $m$ strictly above the graph constant and shrink the chart.

## 2. Which side is thin

Every point on the opposite arm close to the tip lies strictly above the graph or every such point lies strictly below it, by connectedness and disjointness. The part of a small open disk outside the closed cone $|y|\le m x$ is connected and free of boundary, hence belongs to a single Jordan component. Call the other component thin. In that disk its closure lies in the cone. Near the graph away from the tip, its side facing the opposite arm is the thin component. Indeed the other side can escape vertically to the complement of the cone without meeting either arm. Each side in a sufficiently small graph neighborhood belongs to a different component by Jordan separation. Thus if the incoming arm is the upper one and the outgoing arm the lower one, the thin component is $L$. For the reversed arrangement it is $R$. Here upper and lower refer to the comparison with the graph at the same depth, even if the other arm folds.

We first rule out the arrangement with incoming arm lower and outgoing arm upper. Write
$$
 C-A=(d,e),\qquad B-A=(e,-d),\qquad
 m<k<\frac{1-m}{1+m}.
$$
A move from $A$ to $B$ on the incoming arm, or from $C$ to $B$ on the outgoing arm, strictly approaches the tip in **arm order**. Either move can be iterated when the corresponding two roles lie on that arm. Begin sufficiently close to zero and prescribe the new outer mark using coverage. All subsequent marks used as inputs are closer in arm order. They must tend to zero. Otherwise consecutive labels have the same positive limit, so the equations force the remaining contact to have the same limit on the opposite arm, impossible on the fixed local arcs. Consequently a strictly increasing score positive near the tip and tending to zero there excludes either iteration.

If the incoming arm is the graph, then $e>-m|d|$. If $B$ is on it, its order forces $e<0$ and the graph gives $|d|\le m|e|$, impossible. If $B$ is on the other arm, then $-d>-m|e|$. Together these two strict inequalities give $e-d>0$. Indeed if $e$ and $-d$ have opposite signs the negative magnitude is smaller than $m$ times the positive one, and they cannot both be nonpositive. Hence $x_B>x_C$, contradicting iteration on the outgoing arm.

If the outgoing arm is the graph, again $e>-m|d|$. If $B$ lies on this graph then $|e+d|\le m|e-d|$. Thus $d,e$ are nonzero with opposite signs, and
$$
 |e|\ge\frac{1-m}{1+m}|d|>m|d|.
$$
It follows that $e>0$ and $d<0$, contradicting the order $x_B<x_C$. If $B$ lies on the incoming arm then $e+d>-m|e-d|$. These bounds give $e+kd>0$. For $e\le0$ the second bound forces $d>0$, and $e>-m d$ suffices. For $e>0$ and $d<0$ use $-d<(1+m)e/(1-m)$. The remaining case is immediate. Thus $x-ky$ strictly increases from $A$ to $B$, impossible since $x-ky\ge(1-km)x>0$ off the tip.

We have proved that $L$ is thin. This deduction used only the geometry and coverage of the three genuine marks.

## 3. One closed-side contact suffices

Use coordinates $(t,v)$ in which the graph is $v=g(t)$ and the opposite arm has $v>g(t)$. Locally
$$
 \overline L\ \subseteq\ \{(t,v)\mid |v|\le mt,\ v\ge g(t)\}.
$$
Write $T=(t,v)$ for a prescribed mark on the opposite arm and $U=(u,g(u))$ for its graph partner. Put
$$
 h=v-g(u),\qquad s=u-t,\qquad
 P=(t-h,v-s),\qquad D=(u-h,g(u)-s).
$$
The coordinate changes and the roles are as follows.

| Graph | Coordinates | $T$ | $U$ | $P$ | $D$ |
|---|---|---|---|---|---|
| Incoming upper | $(x,-y)$ | $C$ | $A$ | $Q$ | $B$ |
| Outgoing lower | $(x,y)$ | $A$ | $C$ | $B$ | $Q$ |

Indeed $h=-e$ in both rows, while $s=-d$ in the first and $s=d$ in the second. Substitution gives the table. In particular, for every sufficiently near $T$ we have
$$
 P,D\in\overline L,\qquad
 P,D,U\longrightarrow0\quad\text{as }T\to0 .
$$
This permits one prediction on the boundary. Strict positivity of a displacement used below will follow from square exclusion and the area argument.

## 4. The area map

Extend $g$ constantly off its closed chart interval $[0,r_0]$, so $g$ vanishes on negative arguments. For real $u,r$ write $w=u-r$ and $b=g(r)-g(u)$ and define
$$
 X(u,r)=(u+b,w+g(u)),\qquad
 Y(u,r)=(r+b,w+g(r)).
$$
These are the other two vertices of the square on the two graph marks. Its perpendicular edge vectors from $(u,g(u))$ are $(-w,b)$ and $(b,w)$.

We recall why $H=Y\circ X^{-1}$ is a bi-Lipschitz area-preserving homeomorphism. At fixed second coordinate $z$ the $X$ row is parametrized by $u$ with $r=u+g(u)-z$, and the $Y$ row by $r$ with $u=z+r-g(r)$. Both horizontal row functions have secant slopes $1+\alpha-\beta+\alpha\beta$ for secant slopes $\alpha,\beta$ of $g$ at the respective $r,u$ arguments. The uniform lower bound $1-2m-m^2>0$ gives onto increasing rows with uniformly Lipschitz inverses. Their horizontal coordinates vary at most $m|\Delta z|$ for a change of row at fixed row parameter. This gives joint Lipschitz inverses using the displayed substitutions. At almost every $(u,r)$ both Jacobian determinants are
$$
 -(1+g'(r)-g'(u)+g'(r)g'(u)).
$$
The change of variables formula therefore gives equal areas for the two images of every compact set.

The two vertical clearances above the graph differ from $w$ by at most $m|b|\le m^2|w|$. Consequently $H$ fixes the graph, preserves its two sides and strictly decreases depth wherever $v>g(t)$.

For $T$ on the punctured opposite arm sufficiently near zero, $H(T)$ cannot meet the Jordan curve. Indeed write $T=X(u,r)$, with $u,r$ small by continuity of the inverse. Then $w>0$. If $Y(u,r)$ meets the curve and $r\le0$, we have $g(r)=0$, $r+b\le m w$ and
$$
 w\le m(r+b)\le m^2 w,
$$
impossible. Hence $0<r<u<r_0$ and the two graph marks are genuine, giving a square of positive side. Under square exclusion the image of a sufficiently short punctured opposite arm must lie wholly in $L$ or wholly in $R$.

## 5. Excluding the image in the thin component

Suppose this image lies in $L$. Near zero the image of the entire boundary is contained in $\overline L$, since $H$ fixes the graph and $H^{-1}$ is continuous at zero. Take an arbitrarily small open neighborhood of zero whose intersections with the two Jordan components are connected. Such neighborhoods follow by transporting a round disk at a circle point by a Jordan–Schoenflies homeomorphism. The part in $R$ misses the image boundary and contains a fixed point $(-\eta,0)$ for small $\eta>0$. Its inverse image therefore lies entirely in $R$. Thus $H$ maps all sufficiently near points of $\overline L$ into $\overline L$.

Intersect $\overline L$ with a small fixed closed chart disk and $t\le a$ to make the compact cap $K_a$. For small $a>0$ it misses the disk rim and shrinks to zero by the cone bound. Hence $H(K_a)\subseteq K_a$ by continuity and the depth inequality. Take an interior point of $L$ on $t=a$ just above the graph in the $v$ coordinate. It belongs to $K_a$ and has no preimage in $K_a$, since off the graph $H$ strictly decreases depth. The compact image misses an open neighborhood of this point containing a positive area of $K_a$, contradicting area preservation.

## 6. Excluding the other image

The only remaining possibility is $H(T)\in R$ for the entire short punctured opposite arm. Now $H^{-1}(z)\in\overline L$ for all sufficiently near $z\in\overline L$. Indeed the connected $L$ part of a small neighborhood as above misses the image boundary and contains a point whose inverse lies in $L$. To see this, take a punctured graph point there and move slightly into the $v>g(t)$ side, using continuity of $H^{-1}$ and preservation of this side. Pass to the closure by continuity.

For a covered mark $T$ use its genuine partners from §3, now setting $r=u-h$. Define
$$
 \lambda=g(u)-s-g(r)\ge0 .
$$
The inequality follows from $D\in\overline L$. Substitution gives
$$
 X(u,r)=T-(\lambda,0),\qquad
 Y(u,r)=P-(\lambda,\lambda).
$$
If $\lambda=0$ then $H(T)=P\in\overline L$, impossible. Thus $\lambda>0$ even when $D$ is a boundary mark. Solve $Y(u+b',r+a')=P$. With secant slopes $\alpha,\beta$ of $g$ at the respective $r,u$ increments, taking zero for a zero increment,
$$
 (1+\alpha)a'-\beta b'=\lambda,\qquad
 b'-(1-\alpha)a'=\lambda.
$$
It follows that $2a'=(1+\beta)b'$ and $(1+\alpha-\beta+\alpha\beta)b'=2\lambda$. Hence $b'>0$ and
$$
 H^{-1}(P)-T=(b'-a',a')
 =\tfrac12 b'(1-\beta,1+\beta).
$$
This step strictly increases both $t$ and $v-kt$ for the $k$ of §2. It stays in $\overline L$ even when $P$ is a boundary mark.

Fix a sufficiently small cap $K_a$ as above. Choose $0<d_0<a$ so that at every opposite-arm mark of depth below $d_0$ in the cap we can take the step with endpoint in $K_a$. This follows from the stated coverage and convergence at zero. Choose $0<\delta<d_0$ with
$$
 (k+m)\delta<(k-m)d_0.
$$
Maximize $v-kt$ on $K_a\cap\{t\ge\delta\}$. At $(\delta,g(\delta))$ it is at least $-(k+m)\delta$. At all points with $t\ge d_0$ it is at most $-(k-m)d_0$. Thus the maximum has depth strictly below $d_0$. A slight increase of $v$ excludes both interior points and graph points. At a remaining opposite-arm point the step stays in the set and strictly improves the maximum, impossible.

Both images are excluded, proving the claim. The argument uses an actual square on the graph only with $w>0$. No collapsed placement is counted as a fourth contact.
