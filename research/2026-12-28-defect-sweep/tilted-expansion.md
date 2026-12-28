# The entire split interval and a common interval of base tilts

Paper argument, December 28, 2026. Assume the jump and square exclusion of the [horizontal expansion argument](horizontal-expansion.md). Keep its axes, its continuous signed residual $\rho$, and its notation $B,U,s,\delta,P,Q$. In this note $a=\lambda r$, $b=(1-\lambda)r$, and $b$ does not denote the first coordinate of $B$.

## The terminal corner in the shortened case

In the case of a unique bottom point $A_-$ one can use **one fixed truncation for the entire closed split interval**. At $U=U_t$ and $\delta=0$ the record argument still gives $s>0$ and $B\to A_-$ uniformly as $t\downarrow0$. Suppose there were a sequence on which both predicted points
$$
 P'=P-a+ib,\qquad Q'=Q+b+ia
$$
belong to the closed Jordan domain, with arbitrary $a,b\ge0$. The horizontal strip gives $0\le b\le v_t$. Therefore the height of $P'$ tends to the global minimum since its relative height is $d_t+s+b$. The closed Jordan domain has the same unique height minimizer as the curve, by openness of its interior. Thus $P'\to A_-$, forcing $a\to0$ by its horizontal coordinate. Now the relative height of $Q'$ is $d_t+s+a$, strictly greater than $d_t$ and eventually below the record cutoff, while its depth is $v_t-b\le v_t$. The horizontal segment to the missing support edge contradicts the record as before. This rules out both points belonging to the closed domain without any upper bound on $a/b$. Fix such a truncation, retaining the jump. Write $R$ for the resulting rectangle and $\eta>0$ for the separation of its two arc images.

## A two-parameter family of true contacts

Let $C$ denote the terminal anchor of minimum height and set $d(U)=U_y-C_y$. Define
$$
 w(U)=
 \begin{cases}
 |U-U_t| &\text{in the shortened case},\\
 D &\text{otherwise}.
 \end{cases}
\qquad
 M=\tfrac12\min\{a,b,|s|,d(U),w(U)\}.
$$
Use the map on $R\times[0,T]$, $T>D$,
$$
 (\rho(P'),\rho(Q'),\ \delta-\tau M),\qquad
 P'=P+e(s)(-a+ib),\qquad Q'=Q+e(s)(b+ia)
$$
for $0<\lambda<1$ and $-1\le\tau\le1$. Take $e(s)$ continuous, equal to $\operatorname{sign}(s)$ for $|s|\ge\eta/2$ with linear interpolation between. Wherever the last reading is zero, $|\delta|\le |s|/2$, hence $|s|\ge2\eta/\sqrt5$.

On all spatial boundary faces except $r=0$ the closed positive ray $(t,t,0)$ is avoided for $r>0$.

* On the initial edge $s>0$, and the first horizontal coordinate is $\delta-a\le-a/2<0$.
* At each original endpoint of $J$, $s\ge0$ and hence $s>0$. The other horizontal coordinate is $D+\delta+b\ge D+b/2>D$.
* At $B=C$ one has $\delta=-d(U)$. The bound $|\delta|\le d(U)/2$ would force a height minimum on $J_*$, necessarily an original endpoint.
* At the shortened edge $w=0$ forces $\delta=0$, so the preceding uniform argument applies.
* At $r=T$ the horizontal coordinate difference has magnitude $|s|+T>D$.

On $r=0$ the last reading is exactly $\delta$, and the other two are the original square predictions. Thus the boundary-ray computation has exactly the same contributing face as before. In particular the degree is the **signed** sum over the lifts of $\pi/4$ with a common orientation factor. Each contribution is the difference of the two initial endpoint indicators of being above that lift, up to that common orientation. Levels with equal indicators contribute zero. The sum is the nonzero jump. No derivative of the minimum in $M$ is used.

Apply clopen degree localization to the joint root space over $[c,1-c]\times[-1,1]$ for $0<c<1/2$. A single connected component projects onto this entire parameter rectangle. Indeed a clopen part has constant localized degree, and otherwise a finite clopen partition by parts missing fibers would force total degree zero. Pass to a Hausdorff convergent subsequence as $c\downarrow0$. The limit is compact connected and projects onto $[0,1]\times[-1,1]$. It keeps the same spatial rectangle, and $r>0$ on the whole limit by square exclusion.

To check distinctness, rotate by the fixed sign of $s$ after translating $B$ to zero. Put $L=|s|$ and $q=\operatorname{sign}(s)\delta$. The normalized vertices are
$$
 B=0,\quad U=(L,-q),\quad P'=(q-a,L+b),\quad Q'=(L+q+b,L+a-q).
$$
Here $|q|\le\min(a,b)/2$. The horizontal coordinate differences for $BU,BQ',UP',P'Q'$ are at least $L$ in magnitude. The vertical coordinate differences for $BP',UQ'$ are at least $L$. The diagonals satisfy $P'-U=i(Q'-B)$ and their midpoint difference is
$$
                   \tfrac12(-r,b-a).
$$
Thus every pair of the four actual marks stays uniformly separated and their cyclic order on the Jordan curve is fixed throughout the family. For $0<\lambda<1$ there is no boundary root, so $M>0$ at every root. The two extreme values of $\tau$ therefore give genuinely opposite tilts at **each** interior split. This uses no extra support condition at either end.

## Prescribing the actual slope

For each $0<\epsilon<1/2$ one can also prescribe the ordinary signed ratio $\delta/|s|$ over a nontrivial two-sided interval jointly with the split. In the preceding construction replace $\tau M$ by
$$
       \tau\min\{M,\kappa|s|\}.
$$
All the boundary and degree arguments hold for every $\kappa>0$. On the compact set of all configurations in the fixed box satisfying both contact equations and $|\delta|\le M$, with $\lambda\in[\epsilon,1-\epsilon]$, the same boundary exclusions show that $M$ has a strictly positive lower bound. Choose $\kappa D$ smaller than this bound. Now every solution in that split interval has $\delta/|s|=\tau\kappa$ exactly. The full closed split family for this choice of cap contains realizations for this entire product of prescribed slopes and splits. Running the localization directly on the smaller parameter rectangle also gives a compact connected family lying over that rectangle alone.

These sweeps retain positive actual size and allow arbitrary signed small tilt on every compact interior split interval. They do not force the two diagonal midpoints to agree. In fact the same family has a positive minimum $r$ under square exclusion.

## A continuous range of exact trapezoids

In particular there is a compact connected family of genuine isosceles trapezoids whose base direction covers a neighborhood of the horizontal direction. This claim needs a diagonal slice of the **degree argument**, since just taking a slice of a connected covering set need not preserve connectedness.

Take $\epsilon=1/4$ above, and decrease $\kappa$ if needed so $\kappa<1/2$. Use the one-parameter interval $|\lambda-1/2|\le\kappa/2$ and the test
$$
 \delta-\frac{1-2\lambda}{\kappa}e(s)\min\{M,\kappa |s|\}.
$$
It obeys all the same boundary estimates and has the same nonzero degree. At every joint root $\delta=(1-2\lambda)s$. Obtain a compact connected family over the entire interval by clopen localization. In the original coordinates the midpoint displacement is now
$$
 \frac{U+P'-B-Q'}{2}=-\frac{r}{2|s|}(U-B).
$$
Write $w=U-B$ and $z=r/(2|s|)>0$. The diagonal equation and this midpoint identity give
$$
 P'=B-z w+(1+z)iw,\qquad Q'=U+z w+(1+z)iw.
$$
These have genuine parallel bases $BU$ and $P'Q'$ with lengths $|w|$ and $(1+2z)|w|$. Their separation is $(1+z)|w|$, exactly the arithmetic mean of those lengths. The signed slope of the original base is $2\lambda-1$ and traverses $[-\kappa,\kappa]$. The direction variation, common order and uniform size hold on this one family without any support uniqueness hypothesis.
