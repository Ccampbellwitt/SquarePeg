# Four actual contacts with a horizontal base

December 28, 2026. This is a paper argument using Brouwer degree. The normalized geometry at the end is checked in Lean. The selection of the four contacts is not formalized.

## Statement

Use the support gap and jump in [the horizontal record argument](horizontal-record.md). Assume the curve contains no square. On one fixed pair of disjoint compact arcs there is a compact connected family of **four actual points of the curve** whose horizontal base has length at least a fixed $\eta>0$. Translate the left label $B$ to zero and, if necessary, rotate by a half-turn so that $U=L>0$. The normalized points in geometric order are
$$
 B=0,\quad U=L,\quad Q'=(L+b,L+a),\quad P'=(-a,L+b).
$$
Here $a,b\ge0$, $r=a+b>0$, and the family realizes **every** split $a/r\in[0,1/2]$. The angle used to normalize the family is constant. The domain consists of labeled points, with no assumption on their cyclic order along the original curve.

The argument also works on $[0,1-\varepsilon]$ for each fixed $0<\varepsilon<1$. In the bottom endpoint case the selected arcs and their separation may depend on $\varepsilon$. We give the proof for $1/2$.

## Parameters and map

Use the compact parameter rectangle $R$ of sections 2–3 of the horizontal record argument. The two coordinates move the anchor $B$ in $K_0$ and the mark $U$ in $J_*$. Denote the common separation bound by $\eta=\operatorname{dist}(K_0,J_*)$. We choose the truncation, if needed, sufficiently close to the endpoint for the extra estimate below. Write $s=U_x-B_x$, $\delta=B_y-U_y$ and $P=B+i(U-B)$, $Q=U+i(U-B)$. On $\delta=0$ we have $|s|\ge\eta$.

Let $e(s)$ be continuous, equal to $\operatorname{sign}(s)$ for $|s|\ge\eta$, with linear interpolation in between. Set $T>D$ where $D$ is the width of the original strip. At a fixed split $0<\lambda\le1/2$ put $a=\lambda r$, $b=(1-\lambda)r$. On $R\times[0,T]$ use the map
$$
 H_\lambda=\left(\rho(P+e(s)(-a+ib)),\
                  \rho(Q+e(s)(b+ia)),\ \delta\right).
$$
Write $P',Q'$ for the two perturbed points in this formula. All assertions about their geometry below are made on $\delta=0$.

## Boundary check

For $r>0$ the boundary faces coming from $\partial R$ miss the entire closed ray $\{(t,t,0):t\ge0\}$.

* At $B=B_0$ one has $s>0$ and $P'_x=-a<0$.
* At either original endpoint of $J$ one has $s>0$, since both base marks have the same height and are distinct, with $U_x=D$. Thus $Q'_x=D+b>D$.
* At the terminal anchor, equality of heights requires a global minimum on $J_*$. Such a mark must be an original endpoint, already handled.
* At a shortened endpoint $U_t$, use the depth and height coordinates $u,v_t,d_t$ and the cutoff $e_0$ of the record proof. Here $B$ is at relative height $d_t$, so $B$ tends uniformly to the unique minimum as $t\downarrow0$. The ray from $B$ to the support line meets $J$ at smaller depth than $u$. The tie rule for $U_t$ therefore gives $u>v_t$ and $s=u-v_t>0$. If $Q'$ belongs to the closed Jordan domain, its depth $v_t-b$ is nonnegative, so $0\le r\le 2v_t$. Its relative height is $d_t+s+a$, strictly above the record and uniformly below $e_0$ for $t$ small enough. A segment from $Q'$ to the support line gives a point of $J$ at this greater height with depth at most $v_t$. This contradicts the record. The same argument with $r\le v_t/\varepsilon$ gives the stated general interval.

At $r=T$, the two perturbed points differ in horizontal coordinate by $|s|+T>D$ in absolute value. At $r=0$, a simultaneous zero on any face would already give a genuine square. On the rim $\partial R\times\{0\}$ at least one prediction is outside the open domain, by the same supporting-line tests and record estimate. Thus the origin is avoided on the entire boundary and only the relative interior of $r=0$ can contribute to the positive ray.

## Why the degree is nonzero

At $r=0$ the nonzero vector $F=(\rho(P),\rho(Q))$ has a continuous real argument $\alpha$ on $R$. For each integer $m$ set $h_m=\alpha-\pi/4-2\pi m$. On the initial edge all zeros of $h_m$ have $\delta>0$ because $P$ is strictly inside and $P_x=\delta$. On the other three edges all its zeros have $\delta<0$, by the endpoint, record and terminal tests. There are no such zeros at the initial corners.

The Brouwer degree of $(h_m,\delta)$ on $R$ at zero is therefore, up to a common orientation sign, the signed crossing count of $h_m=0$ along the initial edge. It is the difference of the indicators that $h_m>0$ at its two ends. The boundary winding argument in section 4 of the record note works for each $m$, including when this difference vanishes. It uses a close polygonal approximation of the two real boundary readings with the strict signs retained on each pertinent edge.

Only finitely many levels meet the compact range of $\alpha$. Summing these differences gives, up to sign, the nonzero jump across the cut at $\pi/4$. Both initial endpoints avoid the entire closed quadrant, so this is the original jump. To identify the sum with the boundary degree of $H_\lambda/\|H_\lambda\|$, use a chart near $(1,1,0)/\sqrt2$ on the unit sphere. Its coordinates can be taken as the change in angle of the first two entries and the third entry divided by the norm of the first two. The preimage lies in the interior of the bottom face. Isolate the finitely many disjoint compact level sets there. The chart readings are $h_m$ and $\delta/|F|$ locally. Removing the positive divisor does not change the local degree. By excision and additivity all contributions have the same chart and face orientation factor. The boundary degree, hence the degree of $H_\lambda$ on the solid box, is nonzero. No smoothness of a contact set is required.

## A single connected family and its limitation

Take the joint zero set over $\lambda\in[c,1/2]$ for $0<c<1/2$. It is compact and misses all spatial boundary faces. The localized degree of a clopen portion of this zero set is constant in $\lambda$. Indeed, at each parameter, isolate its fiber by an open set with closure in the interior of the box disjoint from the other fiber. Compactness preserves isolation for nearby parameters. Homotopy invariance gives local constancy, also when the fiber is empty.

If no component covered the interval then each would miss a compact fiber. In a compact metric space each component is the intersection of its clopen neighborhoods, so it admits a clopen neighborhood missing that fiber. A finite subcover and disjoint refinement partition the zero set into clopen pieces of zero degree, a contradiction. Choose one spanning component for each $c\downarrow0$. In the compact hyperspace of nonempty compact subsets of the full parameter box, a Hausdorff convergent subsequence has a connected limit. Continuity retains the equations and the limit projects onto $[0,1/2]$. A boundary contact at $\lambda=0$ is harmless in this limit. If no shortened edge was needed, applying the same argument to $[c,1-c]$ gives the entire closed interval $[0,1]$.

Throughout the limit, $|s|\ge\eta$, and hence the sign of $s$ is fixed. After normalization the formulas give
$$
 P'-U=i(Q'-B),\qquad
 \frac{U+P'-B-Q'}{2}=\frac12\big(-(a+b),\,b-a\big).
$$
Every one of the six distances is at least $L$ by a coordinate difference. These identities and the coincidence criterion are in [HorizontalExpansion](../../SquarePeg/HorizontalExpansion.lean).

The family contains the symmetric trapezoid at $a=b$ and a right angle at $B$ at $a=0$. It answers every continuous request for the split in its covered interval by the intermediate value theorem. Under square exclusion, $r=0$ is impossible on this compact family and hence $r$ has a positive minimum. A new argument is needed to contradict that minimum. The degree computation uses the fact that the undeformed face has no square. It cannot be repeated with an arbitrarily small outer radius unless that new face is controlled.
