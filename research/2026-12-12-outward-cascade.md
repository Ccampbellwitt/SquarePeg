# A logarithmic outward continuation forces a macroscopic contradiction

This paper-level C4 argument iterates the [collar trap](2026-12-12-collar-trap.md)
and uses the [nearby-band transfer](2026-12-11-phase-rank-global-winding.md)
and [two-band recurrence, §3](2026-12-11-winding-turnaround-consolidation.md).
It concerns a genuine continuation from a nearly affine arm. The continuation
may backtrack, subject to one lower radial bound. Neither the existence of
the arm nor the lower bound follows here from general paired winding.

## Local propagation

Translate, rotate and rescale so the squared radius is $s=|z|^2$ and use
a continuous angle lift with $P=k(s-1)-\arg z$. Assume $0<h\le .01$,
$kh\ge1000$. A genuine arm runs from $s=1$ to $s=1+h$ in this band with
$|P|\le h^2/1000$. Put
$$
 J=\lfloor\log(1/h)\rfloor,\qquad H_j=(1+j/5)h,\qquad E_j=4^jh^2.
$$
Use natural logs. Suppose a genuine continuation from the outer endpoint
stays at $s\ge1+.8h$ through its first hit of $1+H_J$. Match the lift
at the junction. If there is no square then, through the first hit of
$1+H_j$, the entire concatenation satisfies $|P|\le E_j$ for $0\le j\le J$.

Indeed $H_J\le .01(1+\log(100)/5)<.02$ by monotonicity, and
$E_J\le h^{2-\log 4}<.07$. The assertion at zero is immediate. Given
the assertion at $j<J$, use the concatenation through the first hit of
$1+H_j$ as the reference. If the next estimate fails, use the continuation
from the **original outer endpoint** to the first $|P|=E_{j+1}$ as
anchor path. It stays in $1+.8h\le s\le1+H_{j+1}$, even if it backtracks.

Rotate each anchor to $A=r>0$, writing $\phi=P(A)$ in the original
frame. Use $v=x-iy$, $B=r+v$, $D=r+iv$, $C=r+(1+i)v$.
For positive terminal phase put $x=-hX$, $y=-hY$ with
$X\in[.19,.21]$, $Y\in[.14,.16]$. Interchange the intervals for
negative phase. Set $z=X^2+Y^2\le.07$. The decrements in squared radius
at $B,D,C$ are
$$
 u=h(2rX-hz),\qquad w=h(2rY-hz),\qquad u+w.
$$
Here $1\le r\le1.01$. The smaller decrement exceeds $.27h$, and
the sum is below $.76h$. All targets are strictly between $1$ and
$1+H_j$ since $H_{j+1}-H_j=.2h$. At the initial anchor all targets
are below $1+.73h$.

Let $b,d,c$ be the three small arguments in the rotated frame and
$\Psi=b+d-c$. By the [collar identities](../SquarePeg/CollarTrap.lean),
$$
 \Im(BD\overline C)=h^2(X-Y)(r(X+Y)-hz).
$$
Its absolute value lies between $.009h^2$ and $.04h^2$. Since
$BD=rC+iv^2$ and $1<|C|<1.01$, the real part lies between $.9$ and
$1.1$. All arguments have magnitude below $.01$, so $\Psi$ has the
terminal sign with $.004h^2<|\Psi|<.05h^2$.

Use three independent parameters on the reference to match squared radii
to $B,D,C$. The endpoint signs are strict. Write $p_B,p_D,p_C$ for
their actual phases. For the two offset variables use
$$
 F=\phi-ku-b-p_B-2\pi m,\qquad G=\phi-kw-d-p_D-2\pi n.
$$
For each interval midpoint $t$ take the lattice point nearest $-2kht$.
On the low and high faces, $2r(t-.01)-hz\le2t-.015$ and
$2r(t+.01)-hz\ge2t+.015$ respectively. Thus the margin $.015kh\ge15$
beats rounding by $\pi$ and the remaining errors below $.15$.

For the final residual choose a continuous bound $D_j(s)$ equal to
$h^2/1000$ below and including $1+.73h$, equal to $E_j$ above and
including $1+.8h$, and linear in between. This bounds the absolute
reference phase at every reference point since the continuation never
enters the lower region or the interpolation interval. Clip each $p_i$
to $[-D_j(|i|^2),D_j(|i|^2)]$ using the **target** squared radius
of $i=B,D,C$, and denote the result by $q_i$. This continuous clipping
does nothing when the three radial equations hold. Use
$$
 \Psi-\phi+q_B+q_D-q_C.
$$
Initially the four errors total at most $.004h^2$ on the entire face.
At the terminal face $3E_j+.05h^2<E_{j+1}$. The signs are opposite.
Poincaré–Miranda gives all six zeros together. The sum of the last
three phase equations matches C modulo $2\pi$ by radial balance.
The side is at least $.19h$, so the four genuine contacts contradict
square-freeness. This proves the induction.

## Cost on one fixed Jordan curve

Now let the physical squared radius be $R^2s$ about any center, with
$R\to0$ on one fixed hypothetical square-free Jordan curve $\Gamma$.
Write $L=1+\log(1/R)$ and $H=H_J$. Under the local hypotheses,
$$
 kh=O_\Gamma(L^2)
$$
uniformly in $h$, even when $\log(1/h)$ grows faster than any power of $L$.

In detail, set $S=\operatorname{diam}(\Gamma)^2/16$,
$M=\lceil\log_{4/3}(S/R^2)\rceil$ and take $T$ the least power of two
at least $16(M+1)$. For small $R$, $M,T=O_\Gamma(L)$. Take two physical
squared-radius bands with
$$
 b=R^2(1+H/4),\quad a=R^2(1+3H/4),\quad g=a-b=R^2H/2,
 \quad e=f=g/(6300T).
$$
Both lie strictly inside the concatenation's radial span. In each take
the last lower hit before the first upper hit. By the phase estimate,
the endpoint angle difference is at least
$2ke/R^2-2E_J=kH/(6300T)-2E_J$.

Here $g<b/2$. The nearby-band step takes
$N=\lceil\log_2(b/(2g))\rceil=O(1+J)$ doublings since $H\ge h$.
The resulting ratio lies in $(1/2,2/3]$ with both relative half-widths
at most $1/(2100T)$. The two-band recurrence then takes at most $M$
steps to reach $S$. Every required radial crossing exists by continuity:
the initial lower endpoint is available, targets advance outwards and
their upper edges stay below $4S$, while some point has squared radius
at least $4S$ by the diameter bound. The last passage has squared radii
at least $S/2$. Its lifted angular range is bounded by a constant
$B_\Gamma$ independent of center, by partitioning a fixed Jordan
parametrization into finitely many pieces of diameter less than
$\sqrt{S/2}/2$. Each piece meeting the passage lies in an angular
half-plane. The transfer loss is at most $4\pi(N+M)$, giving
$$
 kh\le\frac{6300T}{1+J/5}
 \bigl(B_\Gamma+2E_J+4\pi(N+M)\bigr)=O_\Gamma(L^2).
$$
The factor $1+J/5$ from outward continuation pays for the possibly
unbounded preliminary doubling count.

In particular, for the [PR206 shared-tip return](https://github.com/Ccampbellwitt/SquarePeg/blob/257751772c9847dacc6f3db96ceac8660f07be84/research/2026-12-12-connected-return.md)
with $h=\eta\le.01$, $kh=2\pi\lceil R^{-2}\rceil$, apply the result
separately to each arm with its own phase slope. For sufficiently small
$R$, **each** external continuation must dip below $1+.8h$ before
reaching $1+H_J$ on a square-free fixed curve. This leaves open the
case of such returns and the extraction of comparable geometry from
arbitrary winding. The global bound concerns one fixed curve, not a
sequence of unrelated Jordan completions.

## How far the shared-tip return must backtrack

For these exact arms the retreat is nearly complete. Write $k_*$ for
the chosen arm's slope, either $k$ or $k+\delta$. Let $d$ be the positive
part of the minimum of $s-1$ on its external continuation through the
first hit of $1+H_J$. Then
$$
 k_*d=O_\Gamma(L^2).
$$
Indeed $d\le h$ by the starting point. When $d>0$ truncate the original
arm to $h'=d/2$ and count the remaining arm as part of the continuation.
With $J'=\lfloor\log(1/h')\rfloor$, its required reach satisfies
$$
 h'(1+J'/5)\le (h/2)(1+\log(2/h)/5)\le H_J
$$
by monotonicity and $\log(1/h)<J+1$. The new continuation never goes
below $1+.8h'$ before that reach. If $k_*h'<1000$ the bound is immediate,
and otherwise the global estimate applies to the exact prefix.

This forces a genuine reverse angular passage. Set
$u=d+1/k_*$, which is less than $h$ for all sufficiently small $R$.
Take the last hit of $1+h$ before the first hit of $1+u$ on the
external continuation. The intervening open arc avoids the chosen
original arm by Jordan injectivity, since the continuation stops before
it could traverse the arm again (the outer reach lies beyond both
arms). Its continuous phase therefore misses $2\pi\mathbb Z$ throughout
the interior by exact arm membership. Its phase change has magnitude
at most $2\pi$, including endpoints by continuity. Its signed angular
change is consequently $-k_* h+O_\Gamma(L^2)$. This is a further
necessary condition on both genuine external paths. The resulting
phase control is only on a full-turn scale and does not supply another
arm with the quadratic phase accuracy required in the induction.
