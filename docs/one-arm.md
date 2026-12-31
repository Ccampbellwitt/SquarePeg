# A single incoming graph suffices

## The two observers and their order

Take the notation of [ordered observers](ordered-observers.md). Use $X$ here for the first endpoint of the 405° turn, distinct from the **additional** diagonal mark in [the side continuation](side-passage.md).

| Label | $M$ | $Y$ | $X$ |
|---|---|---|---|
| $R$ | $A$ | $C$ | $Q$ |
| $T$ | $B$ | $A$ | $C$ |

For both labels,
$$
 M,Y\in\Gamma,\quad X\in D,\quad |Y-M|=s>0,\quad X-Y=-i(Y-M),
$$
$$
 \Theta_M(Y)-\Theta_M(X)=405,\qquad
 \Theta_Y(M)-\Theta_Y(X)=270.
$$
For $R$ the second identity is $W_C=270$, for $T$ it is the negative of the $-270$ turn about $A$. The identities remain valid at positive-side limits. Neither $M$ nor $Y$ can be a supporting mark since the domain directions there lie in a closed semicircle. Thus after cutting the positive parameter circle at a supporting mark, the order $Y<M$ is invariant on each connected family. It is a clopen test at positive side. Use the order in which $Y$ precedes $M$ in what follows.

On an exact 216° seed of $R$, $B,C$ are incoming, $|A|<|B|$, and the cyclic order is $B,C,A$. In the local increasing signed radial parameter, $B$ precedes $C$. Also $A$ follows $B$, whether $A$ is incoming or outgoing. Thus $C$ precedes $A$ and we have $Y<M$. This remains a valid restriction on the [original marked selection](side-passage.md). During the small-scale isotopy in the seed cap all marks are uniformly near the tip, so the order test there uses a fixed local interval and cannot change through equality. At the exact end all counted roots pass the test and the extra diagonal equation still has degree one. At the original end the restricted initial degree remains $+1$. On the continuation one can use a fixed supporting cut away from the tip, as both observers avoid it. Even if there are folded roots with the opposite order, they cannot be on a component containing one of the selected seeds of this order. The same cap reasoning works for the two-color calculation. The [projection test](../tests/test_double_projection.py) verifies the local order for all three openings.

## The local test

At $Z=0$ use positively oriented orthonormal coordinates. Suppose the incoming arc is a continuous graph $y=L(x)$ on $[0,a]$, $L(0)=0$, traversed toward zero. Suppose all sufficiently near points of the outgoing arc other than $Z$ satisfy
$$
 x>0,\qquad y>L(x).
$$
The outgoing arc may reverse in either coordinate arbitrarily often. The chart is local and the remote boundary is excluded by taking a sufficiently small neighborhood. We claim there is no sequence of compact connected families of the selected configurations, with $Y<M$, each joining a low point $s_n\to0$, $M_n\to Z$ to a fixed side $t_0>0$ or larger. In particular the test applies to a candidate return point for the original marked $R$ family with this order.

There is a continuous exterior graph $g$ starting at zero, with $L(x)<g(x)$ for $0<x\le a'$ and the entire vertical interval $(L(x),g(x)]$ exterior. Indeed choose a compact remainder of the boundary consisting of everything outside the relatively open incoming segment from a fixed positive abscissa to zero, including the two endpoints. For small $x>0$ add to $L(x)$ a third of the distance from $(x,L(x))$ to this remainder. This is positive and tends to zero. The vertical interval misses the boundary by construction and is exterior near its lower endpoint, since the upper side of a leftward graph is exterior for positive traversal. This orientation fact follows also by flattening $L$ by an orientation-preserving vertical shear in a neighborhood avoiding all other boundary. The entire interval is consequently exterior. Every near outgoing mark is strictly above $g$ at its own abscissa.

There are outgoing marks $R_j\to Z$ with the whole open vertical segment down to $g$ exterior, including the graph endpoint. Take any outgoing sequence approaching $Z$ and, at each of its abscissas, take the first boundary point reached moving upward from $g$ toward the chosen mark. The interval is compact and its lower endpoint exterior. The first point lies on the outgoing arm because it tends to zero and lies above $L$. This construction permits arbitrarily many returns of that arm to the same vertical.

The order can be read locally. In fact $Z$ is not a supporting point. In a sufficiently small rectangle, take the initial arms up to their first exits. They form a crosscut, with the outgoing exit above the separating graph and the incoming exit below it on the right-hand part of the rectangle boundary. Choose the height larger than the maximum absolute graph height over the right half-width, taking the width sufficiently small. The region of the crosscut containing the open left half-rectangle is locally on the interior side by orientation. This conclusion near $Z$ is unaffected by reentries, which are compactly separated from $Z$ after the first exits. Thus the domain contains a small open left half-disk as well as boundary marks with positive abscissa. The same reasoning applies in the folded version below.

## The argument chart

At an incoming mark, at $Z$, or at one of the chosen outgoing marks, use the vertical exterior interval to $g$ and then the forward graph as a slit. At $Z$ there is only the graph. For observer $R$ among these marks the following values of the argument of $W-R$ give a continuous branch on the nearby domain with $R$ removed.

| Position | Branch in degrees |
|---|---|
| $x_W<x_R$ | $(90,270)$ |
| $x_W>x_R$, above $g$ | $(-90,90)$ |
| $x_W>x_R$, below $g$ | $(270,450)$ |
| $x_W=x_R$, above $R$ | $90$ |
| $x_W=x_R$, below $R$ | $270$ |

At the same abscissa the slit leaves no domain point strictly between $R$ and the graph, and the graph itself is exterior except at $Z$. Continuity on crossing this vertical follows since a domain point above $R$ can only be approached from above $g$ on the right, and one below $R$ only from below $g$. At the pivot the same assertion follows from continuity of $g$ at zero. The branch computes the actual observer increments by using the short disk paths of [the side proof](side-passage.md). These paths can be kept inside the chart uniformly when the observer and endpoints are sufficiently close to $Z$. Restrict the chart so all rightward abscissas in it are in the range of $g$.

## Trapping and the two projections

Cut out a small open boundary arc through $Z$ by two marks with exterior tangent disks, away from the support cut. Choose $0<t<t_0$ so small that $M$ cannot equal either cut for sides at most $t$ by the 405° obstruction. Take the arc small and $t$ small enough that all marks and required disk paths stay in the chart whenever $M$ is in that arc and $s\le t$. For each sufficiently late family, the component of the part $s\le t$ containing its low point reaches $s=t$ by compact clopen separation, as in [the two-graph argument](side-cusps.md). It keeps $M$ inside the arc and $Y$ on the local interval with $Y<M$.

Throughout these connected subsets $Y$ cannot be $Z$. Otherwise $M$ is outgoing, so its angle at $Y$ is upper right in $(-90,90)$, whereas the turn 270° requires this angle to exceed 180°. Thus each subset has $Y$ on just one arm. If $Y$ is outgoing then $M$ is outgoing and later. At $s=t$ the parameter of $M$ is bounded away from $Z$ uniformly for these subsets. Otherwise both marks would tend to zero, contradicting $|Y-M|=t$. The low parameters approach $Z$. If infinitely many such subsets have $Y$ outgoing, connectedness therefore makes their $M$ projections hit a chosen sufficiently near visible outgoing mark $R_j$. At this observer the 405° turn forces the angle of $Y$ to exceed 315°, placing it right below $g$. This contradicts $Y$ outgoing.

Hence for all sufficiently late subsets $Y$ is incoming. In the chart at $Y$ write $\beta$ for the angle of $M$ and $\alpha$ for that of $X$. Then $\beta=\alpha+270>180$. If $M$ is to the right it must be below $g$, impossible for an outgoing mark and impossible for an incoming mark later than $Y$ on the graph. At equal abscissas only an outgoing mark strictly above $Y$ could occur, of angle 90°. Therefore
$$
 x_M<x_Y,\qquad 180<\beta<270,\qquad -90<\alpha<0.
$$
In particular $y_M<y_Y$, $x_X>x_Y$, $y_X<y_Y$ and $X$ lies above $g$. We have obtained
$$
 0\le x_M<x_Y<x_X,\qquad
 L(x_M)\le y_M<L(x_Y),\qquad L(x_X)<y_X<L(x_Y).
$$
At $s=t$, $x_Y$ stays bounded away from zero because otherwise $x_M\to0$ as well, forcing both marks to $Z$ by the local strict positivity of $x$ off $Z$ and compactness. The same bound holds for $x_X$. Both abscissas tend to zero at the low points. The continuous projections thus cover a common initial interval $(0,r]$ across these families. Each $x$ in it has an earlier strictly smaller value of $L$ using $x_Y=x$, and an earlier strictly larger one using $x_X=x$. Both extrema on $[0,r]$ could occur only at zero. This contradicts strictness, as in [the two-graph proof](side-cusps.md).

## Using the test in a finite cover

In [the finite cover](ordered-observers.md), the outgoing arc can contain other model centers. Here is how to avoid deleting any partial blocks. Choose one of the visible outgoing marks $R_j$ so near that the closed arc from $Z$ to it has diameter strictly less than $t$ and lies inside the trapping arc. Delete
$$
 s<t,\qquad Z<Y<M<R_j
$$
in local positive order. This is clopen in each compact truncation. The weak conditions cannot give $s=t$ by the diameter bound. They cannot give $Y=M$ by positive separation, $Y=Z$ by the 270° chart or $M=R_j$ by the 405° chart for an outgoing $Y$. This deletion erases the entire small end-row blocks of any fixed model center in the open interval. Neither endpoint is a model center, since the directions of the two arms at $Z$ stay in a half-plane and $R_j$ has a straight exterior segment.

Choose a smaller open arc about $Z$ with closure inside the trapping arc and ending before $R_j$ on the outgoing side. Shrink it enough that for every sufficiently small end gap, no component meeting an end row with $M$ in this closed arc reaches $s\ge t$. Otherwise a sequence of shrinking arcs and gaps gives the forbidden transfer just proved. At such rows $Y=Z$ is impossible, and if $Y$ is outgoing the first deletion applies. The remaining closed row subsets have incoming $Y$. Their components stay in the trapping arc with $s<t$ and incoming $Y$ by the two cuts and the exclusion at $Y=Z$. By compact clopen separation delete a clopen neighborhood of those closed subsets under exactly these restrictions. This second deletion misses the small end-row blocks of every fixed model center. Indeed $Y$ stays on the local incoming graph, whose closure contains no model center by its vertical exterior segments and the half-plane at $Z$. This proves the all-or-none property for the finitely many designated centers when the common gap is sufficiently small.

## Allowing folds on the incoming arm as well

There is a stronger version of the local test. Suppose both punctured arms have $x>0$. Assume an exterior graph $g$ on $[0,a']$ as before, continuous with $g(0)=0$, with every near incoming mark below it and every near outgoing mark above it. No slope bound is imposed. Write $p(r)$ for the incoming arm parametrized **outward** from zero, reversing positive traversal, and put $H(r)=y_{p(r)}$. Assume only the following order at repeated abscissas on this arm:
$$
 0<r_1<r_2,\quad x_{p(r_1)}=x_{p(r_2)}
 \quad\Longrightarrow\quad H(r_1)>H(r_2).
$$
The graph case is immediate from this version since it has no equal-abscissa pairs and the separating graph was constructed above.

The same argument at $Z$ and the visible outgoing marks leaves $Y$ on the incoming arm throughout each sufficiently late trapped crossing. The parameter $r_Y$ at $s=t$ is bounded away from zero, since otherwise a subsequential limit would have $Y=Z$ at positive side, which the angle chart forbids. This uses $Y<M$ and the arc localization to ensure the limiting $M$ is outgoing when $Y=Z$. Hence the $r_Y$ projections cover a common initial parameter interval across the sequence.

Choose one small positive abscissa $v$ whose **first** outward hit $Y_*$ occurs strictly inside this common parameter interval. Such first hits tend to zero as $v\downarrow0$ by continuity and positivity off zero. At $Y_*$ the open vertical segment up to and including $g(v)$ is exterior. Indeed it tends to zero with $v$ and cannot contain an outgoing or remote mark. Every other incoming mark there would be later outward, hence strictly lower. The segment includes an exterior endpoint and has no boundary points. Apply the 270° chart at this $Y_*$, which is attained on every sufficiently late crossing. If $M$ is incoming it is earlier outward, hence strictly to the left by the first-hit property. If $M$ is outgoing the chart excludes the right upper and equal-abscissa upper possibilities. If $M=Z$ it is to the left as well.

Write
$$
 q=x_Y-x_M,\qquad b=y_Y-y_M,\qquad
 X-Y=(b,-q).
$$
The 270° comparison at $Y_*$ gives $q>0$, $b>0$ and $X$ above $g$. These three conditions are open and closed on the crossing. At a limit $q,b\ge0$ and $x_X=x_Y+b>0$ since $Y$ remains incoming. Thus $X$ stays strictly above $g$ by the exterior condition. If $q=0$, then $b>0$ by positive side. This is impossible when $M$ is incoming by the equal-abscissa order, and when $M$ is outgoing by the separation. If $b=0$ and $q>0$, then $X$ lies below $Y$ at the very same abscissa, impossible since $X$ is above $g$. Hence strictness persists by connectedness.

The projections of $x_X$ also cover a common initial interval by $x_X>x_Y>0$ and compactness at $s=t$. On a sufficiently small fixed initial interval of incoming parameters, every $r>0$ has both a strictly smaller and a strictly larger earlier value of $H$.

* Use a configuration with $Y=p(r)$. If $M$ is incoming or $Z$, take its parameter. If outgoing, take any earlier incoming hit at $x_M<x_Y$. Its height is below $g(x_M)<y_M<y_Y$.
* Use another configuration with $x_X=x_{p(r)}$. Take the first outward hit of $x_Y<x_X$, strictly before $r$. Its height is at least $y_Y$ by the equal-abscissa order. Also $y_Y>y_X>g(x_X)>H(r)$.

This gives the same compact extrema contradiction on the continuous function $H$. The comparison can use the entire local incoming arc for the first-hit witnesses, since all sufficiently near marks of the crossing are within that arc. First hits for abscissas tending to zero occur arbitrarily early.

For the finite cover, the visible outgoing deletion still works. No incoming model center can occur on a local arm with the repeated-abscissa order. Indeed at a model center arbitrarily close on either side the directions of the secants based at that center wind without bound. On the later outward side there would be marks vertically **above** the center, contradicting the required strict decrease. Thus the incoming deletion still avoids all fixed model centers as before.

## A necessary vertical crossing with both arms folded

Here is a further test for the original $R$ transfer. Both arms can fold without restriction. Keep only the local hypotheses $x>0$ off $Z$, the incoming arm strictly below a continuous exterior graph $g$ starting at $Z$, and the outgoing arm strictly above it. Use $M=A$, $Y=C$, $X=Q$ interior. In particular the mark denoted by $X$ in this section is the predicted corner. Write $p(r)=(u(r),H(r))$ for the incoming arm outward from $Z$.

**Claim.** Every sufficiently late trapped crossing from the low points to the fixed level $t$ must include
$$
 x_Q=0,\qquad y_Q<0 .
$$
This gives a sequence of such configurations tending to the tip if one repeats the trapping with $t$ decreasing to zero and arcs shrinking to $Z$. It is a statement about whole crossings. The signs of individual coordinate differences can change along a folded family.

Suppose instead a subsequence of crossings avoids the indicated half-line. As before, $Y$ stays incoming on all sufficiently late crossings, its low parameters tend to zero and its parameters at $s=t$ are bounded away from zero. In particular any fixed sufficiently small positive incoming parameter is covered on all sufficiently late crossings.

**Locating the fourth corner.** There are vertically visible points on both arms arbitrarily close to $Z$. For the incoming arm take the first boundary hit going down from $g$ to any nearby incoming mark. For the outgoing arm go up as before. At such an $M$ the 405° chart puts $Q$ to the right of $M$ and above $g$, since its angle is strictly between $-90$ and $45$. This holds also at $M=Z$. On each sufficiently late crossing some configuration has $Q$ right of $Z$ and above $g$. Otherwise pass to a subsequence of endpoints at $s=t$. If the limiting $M$ differs from $Z$, the projection from the low point to the endpoint covers a fixed visible point of that arm. If it equals $Z$, the chart at $Z$ gives the strict assertion at the limit and hence at nearby endpoints. The observer identity holds at the limit even if $Q$ reaches the boundary, and $Q$ stays distinct from $M$ there.

Since $Q$ is interior it cannot hit $Z$ or the exterior graph. By connectedness and avoidance of the downward vertical it stays in
$$
 \{x<0\}\ \cup\ \{x=0,\ y>0\}\ \cup\ \{x>0,\ y>g(x)\}.
$$
All comparisons take place inside the original chart. In particular one can keep the paths in a smaller rectangle where the separating graph is defined on the entire right half.

**Two angle comparisons.** At an incoming $Y$ choose the branch for $Z-Y$ in $(90,270)$. In this normalization the angle $\beta$ of $Q-Y$ lies in $(-90,270)$. Indeed a short disk path from $Z$ to $Q$ stays in the chart. If $x_Q>0$, replace its prefix through the last hit of $x=0$ by the vertical segment from $Z$ to that hit, which lies in the domain by the left half-disk property. The rest is above $g$, since its endpoint is and it stays in the right half. If $x_Q\le0$, use a straight segment in the closed left half-disk. These paths avoid the downward ray from $Y$, giving the stated branch. The same branch comparison holds for $M$ outgoing, using a short path with endpoint $M$.

The angle $\phi$ of $M-Y$ therefore satisfies $\phi=\beta+270>180$. For outgoing $M$ it is less than 270, so $q=x_Y-x_M>0$ and $b=y_Y-y_M>0$. For $M$ incoming or $Z$ use the path on the earlier outward arm from $Z$ to $M$. This gives two conclusions.

* No negative running minimum of $H$ can occur at a sufficiently small $r>0$. Take $Y=p(r)$ on a late crossing. At a negative minimum all earlier points are at or above $Y$ in height. Their angles along the earlier arm from $Z$ stay in $[0,180]$, contradicting $\phi>180$ when $M$ is earlier. For outgoing $M$, the inequalities just proved give an earlier incoming hit of $x_M$ with height below $g(x_M)<y_M<y_Y$, also impossible. Minimizing on each initial interval shows $H\ge0$ near zero. Consequently $g(x)>0$ at all sufficiently small positive $x$ by the intermediate value theorem on the incoming arm.
* If $Y$ is the first outward hit of a positive abscissa $x$, every earlier point is strictly to its left. For $M$ earlier the angles stay in $(90,270)$. Thus in both cases $180<\phi<270$, giving $q,b>0$ and $-90<\beta<0$. In particular
$$
 x_Q=x+b,\qquad y_Q=y_Y-q,\qquad y_Q>g(x+b).
$$
At sufficiently small first hits $y_M\ge0$. For an earlier $M$ this follows from the preceding minimum argument, and for an outgoing $M$ from $0<x_M<x$ and the graph. Thus $b\le y_Y$.

**Descent on a single compact crossing.** Let $r(x)$ be the first outward parameter with $u(r(x))=x$, and $h(x)=H(r(x))$. The function $r(x)$ increases and tends to zero at zero. It is continuous from the left since the limit from below is a hit of $x$ no later than its first hit. Hence $h$ is left continuous and tends to zero at zero. Take a sufficiently small $c>0$ in the range covered above. We have $h(c)>0$ by $0<b\le h(c)$, so choose $0<\delta<c$ with $h(x)>h(c)/2$ on $[c-\delta,c]$. Take $0<a<c-\delta$ with $h(a)<\min(\delta,h(c)/2)$.

Use one compact crossing whose $Y$ projection contains $[r(a),r(c)]$ in parameter. Its minimum side $e$ is strictly positive. At each first hit with $a\le x\le c$ and $h(x)\le h(a)$, the comparison gives
$$
 0<b\le h(x),\quad 0<q,\quad b+q\ge s\ge e,\quad
 h(x+b)<g(x+b)<h(x)-q .
$$
Indeed $x<c-\delta$ and $b<\delta$, so the next hit remains in range. Starting at $a$, replace $x$ by $x+b$. Each step increases $x-a+h(a)-h(x)$ by at least $e$, but this quantity is bounded by $c-a+h(a)$. This contradiction proves the claim. [Lean](../SquarePeg/DoubleProjection.lean) checks this last descent without assuming continuity of $h$.

### Consequences for the same marked family

At the required vertical event, the equations $B=M+(b,-q)$ and $Q=Y+(b,-q)$ give $x_B=-q\ge0$ and
$$
 y_Y=y_Q+q\le y_Q<0.
$$
There is a further order obstruction at this event. Write $Q=(0,-d)$, $Y=(u,-d-w)$, where $d,u>0$ and $w=x_B\ge0$. At $Y$ use the same lift based at $Z$ as before. The vertical segment from $Z$ down to $Q$ is in the domain. Thus
$$
 \arg_Y Z=180-\arctan((d+w)/u),\qquad
 \arg_Y Q=180-\arctan(w/u)>\arg_Y Z
$$
in degrees. The reading at $M$ is $\arg_Y Q+270>360$. Hence $M$ is neither $Z$ nor outgoing, since the angle of any outgoing point lies in $(-90,270)$ by the upper path argument. It is strictly earlier than $Y$ on the outward incoming arm. That arm from $Z$ to $M$ turns by **more than 270° about the later mark $Y$**. In particular it passes vertically below $Y$ before reaching $M$. Moreover $Y$ is interior to the convex hull of this earlier subarc, since its directions about $Y$ cannot fit in any closed semicircle.

Consequently the transfer is impossible in any one of the following situations, still assuming the separating graph.

1. Incoming heights are eventually nonnegative. This includes vertical approaches from above.
2. Both arms satisfy $|y|\le kx$ for a fixed $0\le k<1$. Indeed
$$
 |x_Q-x_M|=|y_Y-y_B|\le k(x_Y+x_B)=k(x_Q+x_M).
$$
At $x_Q=0$ this forces $x_M=x_Y=x_B=0$, contradicting positive side.
3. Both arms have a common limiting direction with positive horizontal projection. To see this even for steep directions, take a hypothetical sequence of vertical events shrinking to zero. Write $m$ for the largest radius of $M,Y,B$. The components perpendicular to the limiting direction are all $o(m)$. Since the two equal perpendicular sides are quarter-turns, both components of each side are $o(m)$. The four vertices then have the same positive limiting horizontal coordinate after division by $m$, contradicting $x_Q=0$.

4. Every sufficiently near incoming mark of negative height lies outside the interior of the convex hull of its earlier outward subarc. It also suffices to forbid an earlier strictly lower hit of the same abscissa at each such mark.

These are local exclusions for a transfer of the original marked triangles. The proof uses no assumption about the number or separation of the folds. It still needs a graph in the exterior between the arms. Neither its existence in an arbitrary chart nor the impossibility of the downward event in general has been established.
