# What collapse forces on the heights of two graphs

Passes 66–69 continue the [nested families argument](c4-nested-sweeps.md).
The conclusions in §§1–3 and §5 are Lean theorems. The examples in
§4 are paper applications. The unrestricted conjecture remains open.

## 1. A test at arbitrarily small scales

Use coordinates centered at a tip. Write the two arms as graphs of
$u(x)$ and $-v(x)$, both heights positive for $x>0$ and zero at the tip.
We take $x$ increasing away from the tip on both arms. The formal
[graph hypothesis](../SquarePeg/SectorTip.lean) uses strict horizontal
monotonicity in the curve parameters. It does not require differentiability.

Let $P,Q$ be the respective maximum heights on $[0,X]$. At a stationary
site of a hypothetical square-free curve, **every sufficiently small**
$X>0$ must satisfy

$$
P^2+PQ<2XQ,\qquad Q^2+PQ<2XP.
$$

There is also a test that takes the location of the drops into account.
Set $T=X+P$. A cost is a nondecreasing function $G$ on $[0,T]$ with
$G(0)\ge0$ and, for every drop $v(d)>v(c)$ and $0<d\le x\le c\le T$,

$$
G(c)-G(x)\ge (v(d)-v(c))(c-x).
$$

Then $P^2<2G(T)$. If $G(X+m)\le G(X)+Jm$ for $0\le m\le P$, also
$P^2\le 2G(X)+J^2$. Interchange the arms for the opposite tests.
All statements concern a patch on which the graphs are defined. It
suffices to take $X$ small enough that both graphs extend through $T$.

[PeakSquare.square_circle](../SquarePeg/PeakSquare.lean) proves the
following sufficient condition for a nondegenerate inscribed square.
At each point use any of the earlier local alternatives in
[SectorSquare](../SquarePeg/SectorSquare.lean), or use a graph tip
as above in either traversal order with violations at arbitrarily
small scales. Each scale may use a different arm and inequality.
The formal tests also allow nonmaximal sample heights, the discrete
bound below, and a test on the first attainment of a height.

## 2. Why both inner vertices are on the intended arms

The first step is topological. A signed test of side length minus any
continuous request for side length separates the two faces of a closed
positive size band. Its zero set contains a family that meets every
direction request, by the result of pass 62–64. That family contains
a shifted match. Applying compact component selection *again*, this time
inside the closed locus of shifted matches, gives a connected set of
such matches spanning the band. See [ShiftCrossing.span](../SquarePeg/ShiftCrossing.lean).

In a smaller patch both heights are strictly below $x$ by the
previous radial estimates. Neither inner vertex of a shifted match
can equal the tip there. Choose a first attainment of a small height
on each arm. Lower the bottom of the band enough that the connected
set can realize both prescriptions on its outer vertices. The two
matches need not coincide. The shift has opposite signs at them,
forcing one inner vertex on each open arm throughout the connected
set. This is [ShiftCrossing.paired](../SquarePeg/ShiftCrossing.lean).

Now write $a,b,d,c$ for **abscissae** of vertices in curve order,
with $a,b$ on the upper arm. For every sufficiently small $a>0$ there
is a step with $b,d>0$ satisfying

$$
p=a-b=c-d>u(a)+v(c),\qquad
m=c-a=d-b=u(a)-u(b)=v(d)-v(c).
$$

There is an analogous step with the arms switched. The key point is
that $b,d<a$ even if $c>a$. The proof in
[ProfileSteps.leads](../SquarePeg/ProfileSteps.lean) takes compact
images of the parameter intervals, keeping the horizontal and
vertical coordinates together.

## 3. Iteration, records and the extra interval

Following the step from $a$ to $b$ uses more horizontal length than
$u(a)$ and loses less height than $Q$ when $a\le X$. Induction on
$n$ gives, for all integers $n\ge0$,

$$
n u(a)-n(n-1)Q/2<a.
$$

Taking $n=\lfloor u(a)/Q\rfloor+1$ gives $u(a)^2+Qu(a)<2Qa$.
Apply this at a maximum of $u$ and then switch arms.
See [ProfilePeaks](../SquarePeg/ProfilePeaks.lean).

A record is a positive height strictly above all earlier values.
At a record $a$, the step has $0<m<u(a)$. Let $z$ be the first
attainment of the maximum through $b$. Then $z\le b<a-u(a)$
and $u(b)\le u(z)<u(a)$. Suppose

$$
u(z)^2+s^2\le 2G(z+s)+\varepsilon,
\qquad 0\le s\le u(z).
$$

Set $y=\max(d,z+s)$. The cost between $y$ and $c$ is at least
$m(c-y)$. The intervals may overlap, but $y-d\le\max(0,s-m)$
gives $2m(y-d)\le s^2$. Substitution yields

$$
u(a)^2+m^2+2m(p-u(a))\le 2G(a+m)+\varepsilon .
$$

The correction $2m(p-u(a))$ is strictly positive. For any $\delta>0$,
start at heights at most $\delta$ with $s=0$ and error $\delta^2$.
Induct on an integer bound for the abscissa divided by $\delta$.
Each time the height exceeds $\delta$ the inward move reduces the
abscissa by more than $\delta$. Taking the first step at $a$ before
choosing $\delta$ fixes the same $m$ for arbitrarily small errors.
This proves

$$
\exists m\in(0,u(a)),\qquad u(a)^2+m^2\le 2G(a+m).
$$

Use the first attainment of $P$ for the strict cost test. Completing
the square in $2mJ-m^2$ gives the truncated test. The Lean proof
[DropCost](../SquarePeg/DropCost.lean) needs no variation bound or
continuity of $G$.

## 4. Two paper applications when both height ratios vanish

For positive $x$ take $u(x)=x^2(2+\sin(x^{-4}))$ and
$v(x)=x^4(2+\sin(x^{-6}))$, extended by zero. Then $P\ge X^2$
and $Q\le 3X^4$. For $X<1/6$ we already have $P^2>2XQ$.
The ratios $u(x)/x$ and $v(x)/x$ both tend to zero.

For a second example keep $u$ and start the other height at $v(x)=x^2$.
Add triangular tents centered at $r=2^{-n}$ for integers $n\ge4$,
with half-width $r^5$ and height $10r^3$. The supports are disjoint.
Now both peaks are of order $X^2$. Use

$$
E(t)=\max_{[0,t]}v-\min_{[t,T]}v,\qquad
G(x)=\int_0^x E(t)\,dt.
$$

Both extrema are nondecreasing in $t$, hence integrable on $[0,T]$.
Their difference is nonnegative and is at least $v(d)-v(c)$ on
$[d,c]$, giving the cost condition. Pass 70 formalizes this step in
[DropIntegral](../SquarePeg/DropIntegral.lean) for compact height sets.
The estimates specific to these tents remain on paper. If $E(t)>0$, some tent contains
a point of maximum on $[0,t]$, since the minimum on $[t,T]$ is at
least $t^2$. Then
$r-r^5\le t$ and $t^2\le(r+r^5)^2+10r^3$.
Thus $r\le 2T$, $t\le r+r^5+5r^2$, and
$E(t)\le 4r^6+10r^3$. The contribution per tent is $O(r^5)$.
The geometric series and $T\le X+3X^2$ give $G(T)=O(X^5)$,
contradicting $P^2\ge X^4$ for small $X$.

The same estimates permit infinite variation. Partition each tent
interval successively into lengths $2r^5\,2^{-k}$ for $k\ge1$ and
place a triangular tooth of height $10r^3/k$ on each piece.
The teeth extend continuously by zero at the accumulation endpoint.
The sum of their descending increments diverges, even after subtracting
the bounded increase of the baseline $x^2$. These examples test the
local inequalities. They do not assert novelty for the resulting
classes of curves.

## 5. A separate implication for integral differences

[NegativeAction](../SquarePeg/NegativeAction.lean) takes continuous
nondecreasing real functions $U,V$. For example these can be primitives
of nonnegative heights. For $b,d\ge0$ and $p>0$ write

$$
A=U(b+p)-U(b)+V(d+p)-V(d)-\tfrac12(p^2-(d-b)^2).
$$

Let $t=\min(b,d)$, $y=\max(b,d)$ and $x=t+p$. Negativity of $A$
implies $y<x$. Write
$D_k(x)=U(x)-U(0)+V(x)-V(0)-(1-k)x^2/2$.
Monotonicity on the common interval $[y,x]$ gives

$$
D_0(x)+(x-y)t\le D_0(y)+A.
$$

Consequently if $k\ge0$, $t\ge kx$ and $A<0$, then $D_k(x)<D_k(y)$.
If such a witness exists for **every** $x\in(0,X]$, the maximum of
$D_k$ on $[0,X]$ can occur only at zero, so $D_k(X)<0$.
A connected negative family approaching zero supplies the samples
through each of its endpoints when the same bound on $t$ holds.
For $k=0$ this gives negative triples $(0,0,x)$ all the way to the tip.

Neither membership of these triples in the original component nor
existence of the required negative samples on a general square-free
curve follows. Passing from local crossings to a family with the
required sign is still an open step.
