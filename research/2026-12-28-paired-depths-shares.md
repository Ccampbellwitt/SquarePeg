# Prescribed angular shares and stationary continuation

December 28, 2026 · [Local setup](../docs/paired-depths.md) · [Finite-grid proof](2026-12-28-paired-depths-grid.md) · [Lean audit](../scripts/lean/PairedDepthsChecks.lean)

All assertions below start with the same continuous cone profiles $f,g$, primitives $F,G$ and outer angle lift on $L$. Fix $T>0$ with $12T\le L$. The graph arms have to be realized on the curve for a geometric square conclusion. General localization and fourth contact remain open.

## What can be prescribed simultaneously

[The outer trace theorem](../SquarePeg/PairedDepthsOuterTrace.lean) gives $0<a<T$ and $d>0$. After choosing that band one may choose any continuous $\theta:\mathbb R^2\to[0,1]$, any $0\le c\le d$ and any continuous $R(s,t,h)\ge c$ equal to $c$ whenever $\min(s,t)\le T\le\max(s,t)$.

There is a compact connected set of placements satisfying
$$
a\le\max(s,t)\le2T,\quad 0<h<\min(s,t),\quad q=0,\quad p>0,
$$
$$
A=\theta(s,t)p,\qquad B=(1-\theta(s,t))p,\qquad W\ge R.
$$
One placement has $W=R$. One has the outer marks on opposite sides of $T$, with equality allowed. The two can coincide. The choice of set can depend on all three requests. A constant zero request gives an exact zero-action hit at the full retreat. Taking $\theta=1/2$ gives equal positive changes there. Only the action request has access to $h$.

For a continuous rule depending just on $D=t-s$, the [shift chart](../SquarePeg/PairedDepthsChartLevels.lean) also retains the cutoff $y=t-\int_0^D\theta(z)\,dz$. In particular, a constant share $\alpha$ gives $y=\alpha s+(1-\alpha)t$. One point has $y=T$. Here the request need only take the prescribed value on that particular top cut.

## The flow argument

1. [Approximate the angular rule](../SquarePeg/PairedDepthsVelocity.lean) uniformly on $[0,2T]^2$ by Lipschitz functions with values in $[0,1]$. Use an infimum of cones with large slope. For $|D|\le T$, use the approximation at $(t-D,t)$ as the velocity $v(D,t)$. Taper it to $1$ at $D\le-2T$ and to $0$ at $D\ge 2T$.
2. [Solve](../SquarePeg/PairedDepthsFlowODE.lean) $\partial_D t=v(D,t)$ with $t(y,0)=y$. Bounded speed and a Lipschitz bound in the dependent variable give global solutions. Grönwall's inequality gives continuous dependence and uniqueness in both directions. For fixed $D$, the function $y\mapsto t(y,D)$ is continuous and strictly increasing.
3. Each fixed $y$ gives a [shift chart](../SquarePeg/PairedDepthsChartBase.lean) with offset $u_y(D)=t(y,D)-y$. On the unit cube, take $y=Tx_0$, $h=2Tx_1$ and $D=12T(x_2-1/2)$. The tangential partial derivatives of $W$ before rescaling are $-q$ and $-(1-v)A+vB$. At selected tangencies, $|D|<\min(s,t)\le y$ so tapering has no effect.
4. [Compare normal edges](../SquarePeg/PairedDepthsFlowEdge.lean) by freezing the initial shift chart. At fixed $D,h$ change the edge length by a positive factor so the other end has the correct physical marks. Apply the mean value theorem in the frozen chart. The intermediate value theorem recovers the intermediate physical marks on the moving edge. Thus the normal comparison uses $T(A+B)$ times a strictly positive factor. The factor can vary from edge to edge. This avoids differentiating a flow in its initial condition.
5. The [grid estimates](../SquarePeg/PairedDepthsEdgeSlope.lean) use the sign of this comparison. All face and critical point conditions pass from the frozen charts. The [short positive rail](../SquarePeg/PairedDepthsChartRail.lean) is uniform over the charts. Apply the connected component result, then [take a closed limit](../SquarePeg/PairedDepthsFlowTrace.lean) in physical coordinates. The error $|A-\theta p|\le\varepsilon p$ passes to equality and the outer lift excludes $p=0$.

A continuous velocity alone may fail uniqueness. For example, the rule $\min(1,\sqrt{\max(0,t-c)})$ has stationary trajectories below $c$ and trajectories increasing away from the threshold above $c$. A family of solutions continuous in the initial value can fail to exist. The compactness argument only takes limits of the physical placements.

## What happens at equality

Fix $R$ and let $E$ contain **all** the placements in the band with $q=0$, $A,B\ge0$, $0<h<\min(s,t)$ and $W=R$. On this compact set $p>0$. Write $\phi=A/p$ and let $m$ be projection onto $(s,t)$. [Every continuous outer rule](../SquarePeg/PairedDepthsExactContacts.lean) agrees with $\phi$ somewhere on $E$.

[The alternative](../SquarePeg/PairedDepthsSharePair.lean) follows.

- One compact connected subset of $E$ meets both $A=0$ and $B=0$.
- Or a clopen subset $V$ of $E$ contains every $A=0$ point and no $B=0$ point. There are placements $z\in V$ and $z'\notin V$ with $m(z)=m(z')$ and $\phi(z')\le\phi(z)$. The two retreats differ. For $R=0$ they have exactly the same zero action.

To see why, separate the endpoint sets by a clopen partition if no connected set meets both. In the absence of a pair as above, the minimum of $\max(\operatorname{dist}(m(z),m(z')),\phi(z')-\phi(z))$ over opposite classes is strictly positive. For a positive lower bound $\delta\le1$, maximize
$$
\phi(z)+\delta/2-(2/\delta)\operatorname{dist}(m(z),x)
$$
over $z\in V$ and clamp the answer to $[0,1]$. The resulting [continuous function of $x$](../SquarePeg/PairedDepthsShareSeparation.lean) strictly exceeds the share on $V$ and lies strictly below it on the complement. This contradicts the universal test property. The proof uses no chosen inverse for $m$.

The first case keeps $p>0$ throughout, even at equal shares. In the second case the two clopen classes need not be opposite sheets of the inner argument. A deduction of opposite sheets from a clopen partition would require a new argument.

## Earlier stationary families

At a zero-action hit let $r=s-h$, $x=t-h$, $\mu(z)=f(r+z)+g(x+z)$ and $H=\mu(0)$. The [earlier segment construction](../SquarePeg/PairedDepthsEarlierSegments.lean) gives a shorter $u$ such that
$$
r,x>0,\quad \mu(H)>H,\quad |x-r|<u<H,\quad\mu(u)\le u .
$$
The larger of the two shorter outer-gap roots is an allowed $u$. These inequalities define a [stationary window](../SquarePeg/PairedDepthsStationaryProjection.lean).

For $0\le y\le\min(r,x)$ put $k=\mu(-y)$ and $\ell=k-y$. The function
$$
J(y)=\min\{\mu(\ell)-k,\ \ell-u\}
$$
starts positive and ends negative. At a zero one must have $\ell>u$, since $y>0$ and $\ell=u$ imply $\mu(\ell)-k\le-y$. Each zero therefore gives $p=q=0$ at $(r+\ell,x+\ell,k)$. The inner marks are strictly earlier and the outer marks are strictly beyond $r+u,x+u$. Normalizing the interval to $[0,1]$ and using [root projection](../SquarePeg/RootProjection.lean) gives a compact connected set over every compact connected metric parameter family of windows.

[Local continuation](../SquarePeg/PairedDepthsStationaryInterval.lean) also works at a single window with $\mu(u)=u$. The strict endpoint signs and the strict bounds at all roots persist by compactness when the shift is varied a little. The resulting stationary set projects onto a nontrivial closed interval containing the original shift in its interior. At every point the two nonzero changes are opposite. [The left change has a single strict sign](../SquarePeg/PairedDepthsStationary.lean) under the lift and the stated size bound.

A sufficient additional condition would be a connected family of windows with $3\max(r,x)\le L$, one parameter where $g(y)\le x-r$ for all $0<y<x$, and another where $f(y)\le r-x$ for all $0<y<r$. These endpoint inequalities force opposite signs of the left change on the projected zeros. The existence of the required family remains open.

## Tests on each arm

The zero share fixes $t=T$ on the top cut. It gives [an outgoing failure](../SquarePeg/PairedDepthsOutgoing.lean) in exactly the coordinates of the all-shifts bounds. A lower support of $g$ at a sufficiently small $T$ now yields an earlier low point of $f$ on the same failed segment. The shift bound $|T-s|<T$ keeps this result local.

[Constant extensions and reflection](../SquarePeg/PairedDepthsProfileClamp.lean) permit the local tests in either order. Under the lift, [both profiles](../SquarePeg/PairedDepthsOscillation.lean) violate each of the following bounds on every $[0,S]$, $S>0$.

1. All absolute secant slopes are at most one.
2. All rising secant slopes are at most $2/3$.
3. For $0<y<s\le S$, either $f(s)-f(y)\le 23(s-y)/100$ or $f(y)>251 f(s)/500$.
4. For all positive $u,v\le S$, $f(u)/u\ge 27 f(v)/(50v)$.

The witnesses can differ across tests and arms. [For actual graph arms](../SquarePeg/PairedDepthsLocalSquare.lean), the alternatives are a square, a zero-index lift, or a positive-index lift with all these oscillations. The local tests alone cannot remove the zero-index alternative.

## Review record

The team worked in batches on the branch for PR #267. Turn implemented shift charts and globally ordered solutions. Gauss supplied the Lipschitz approximation. Degree implemented the clipped stationary projection and local continuation. Erdős formalized reflection and constant extensions and audited the chart, stationary and test deductions. The Lead integrated the edge comparison, the arbitrary outer test and compact limit, the consequences for the two arms, and the clopen alternative. The proof uses the existing one-variable projection theorem. [The main review record](2026-12-28-paired-depths-grid.md) covers the remaining roles. Further signed counts, alternative probes and multiplicity arguments on paper are outside these Lean claims.
