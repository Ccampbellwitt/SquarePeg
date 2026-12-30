# A fixed observer for the two sides of the reverse triangles

December 30, 2026

**Conditional paper theorem.** Keep the positive limiting 216° model
at $P$, the collar and degree hypotheses of the
[exterior probe comparison](exterior-probe.md), a common supported
carrier with no upper shrinking sequence, and the distinguished
exterior probe. Take the comparison radii and the two initial
cutoffs sufficiently small in the order below. Under square exclusion,
**no lower shrinking limit of this probe can have a positive gap of
limiting directions**.

The proof uses the [signed reverse class](return-classes.md). The
two earlier-$Q$ families there can have different bases at a shared
observer. Instead, use the two sides of each reverse triangle and
keep its connection all the way back to $P$. The two projections
must approach the **same ordered side at a fixed positive size**.
This argument does not identify particular earlier-$Q$ witnesses
or place the resulting square on the originally marked component.

## 1. A compact connection for each comparison

Use parameters modulo one starting at the supporting cut. Write
$I,E$ for the original carrier and probe unions, and use lower-case
letters for boundary parameters. The class $R$ here is the *reverse*
row of the [table](return-classes.md#1-which-indices-are-compared).
Its actual marks satisfy
$$
 C-A=i(B-A),\qquad Q=B+C-A\text{ interior},\qquad s=|B-A|>0.
$$
The apex $A$ is in the forward arc $BC$. Its two triples of readings are
$$
 N=(270,-45,-45),\qquad H=(-45,-270,-90)
$$
in degrees. In particular $A$ and $B$ avoid the supporting cut by
$\Theta_A(B)-\Theta_A(C)=270$ and
$\Theta_B(A)-\Theta_B(Q)=-270$. At a supporting point the entire
domain lies in a half-plane and either difference has modulus at
most 180.

Fix the comparison path from $I$ to $E$ near $P$ of
[§§2–3 of the table proof](return-classes.md#2-one-comparison-path-near-the-starting-tip).
Its signed mass for $R$ is $-1$. This is the only row needed.
Consider any second comparison between the same two unions in the
lifted strip $0<c-b<1$. On $I$ lift $c$ by the supporting cut,
on $E$ lift $b$ by that cut. Recover the other coordinate by the
forward gap. These lifts agree with local order on the starting
row and at nearby lower returns away from the cut.

There is a **compact connected set of actual reverse triangles**
meeting both paths. Indeed take one compact connected truncation
on each seed containing its two endpoints, and a compact rectangle
in strip coordinates $(c,c-b)$ containing both paths and both
truncation images. If no component of the compact $R$ set met
both paths, clopen separation would give a clopen part containing
all its starting hits and missing the second path. This is clopen
among all apex hits. Its scalar jump potential on the rectangle
is constant on each connecting truncation and on the second path
by [the strip argument](return-classes.md#4-why-the-very-same-indices-reach-the-return).
Its increment on the starting path would therefore be zero,
contradicting $-1$. Both truncations miss the selected class.
No root paths or individual component multiplicities are required.

On each such connected set $K$ use the unique lift $b<a<c$.
The cut avoidances and the starting row give
$$
                 0<b<a<1,\qquad a<c<b+1 .
$$
One must allow $c>1$ away from the starting and return charts.
Use the closed half-plane $u\le v$ with projections
$$
             L(K)=\{(b,a)\},\qquad D(K)=\{(a,c)\}.
$$
Any coincidence between the two types, even from different sets,
gives the two missing boundary contacts. For $U=\gamma(u)$ and
$V=\gamma(v)$ the $L$ triangle contributes $V+i(U-V)$ and
the $D$ triangle contributes $U+i(U-V)$. Since $0<v-u<1$,
these complete the square on $V,U$.

Let $Z$ be the proposed positive-gap lower end. It is a lower
limit of both unions away from the starting and cut neighborhoods.
Use [the two actual axis passages](side-attachments.md) at
arbitrarily small scales. If $p<z$, compare at $b=z$ by varying $c$
between the two actual hits. If $z<p$, compare at $c=z$ by varying
$b$. In either case §1 gives compact sets $K_j$ meeting the fixed
starting row and those shrinking rows. At the latter visits all
three marks tend to $z$. For $p<z$ we have $a>z$ there, and for
$z<p$ we have $a<z$. Just one such strict visit will suffice.

## 2. Keeping small interfering hits in the model cap

The needed starting estimates are uniform over these compact
connections. The previous deletion for a 405° turn cannot simply
be applied at a 270° observer. Here is a separate disk argument.

Translate $P$ to zero and use the phase
$T=\theta+\psi(\log_2 r)$ of the
[model collar](ordered-observers.md#4-transfer-of-a-whole-block-through-folds).
Take phase tolerance less than one degree, with twist slope between
359 and 361 degrees per doubling. In a small punctured disk the
closed Jordan domain lies in $-1<T<217$ modulo 360, with the two
boundary arms near phases 0 and 216.

At sufficiently small radius $r$ take exterior centers $O$ with
phase $-30$ and $246$, respectively. A nearest mark $M$ satisfies
$$
           .03r<\delta=|O-M|<.07r
$$
and lies on the corresponding arm. Indeed within $.03r$ of $O$
the polar direction changes by less than 2° and the twist by less
than 17°. For the upper bound use the corresponding arm at radius
$r 2^{1/12}$ or $r 2^{-1/12}$ respectively, taking $r$ late
enough and the phase tolerance sufficiently small. At zero error
these have the same polar direction as $O$ and the radial
difference is less than $.06r$. The strict upper bound persists
as the errors tend to zero. In the $.07r$ ball the polar direction
changes by less than 5° and the twist by less than 39°, excluding
the other arm. The open disk centered at $O$ of radius $\delta$
misses the closed domain.

If $A=M$ and $200s\le |A|$, then $s\le .00535r$. Join $B,C$ by
the usual short path in the closed domain with interior open part.
By uniform continuity in a disk chart it stays in the small tip
neighborhood for late choices of $r$, and avoids $P$.
Compare it with the arc on the circle of radius $s$ about $A$
joining the same endpoints in the complement of the open disk
about $O$. The whole allowed arc has width
$180+2\arcsin(s/(2\delta))<192$ degrees. This circle stays in
$-8<T<224$ since the relative radial change is at most $1/200$,
the twist change less than 3° and the direction change less than 1°.
The closed loop formed by the two paths lies in that widened
punctured sector, simply connected by untwisting, and misses $O$
with winding zero. It avoids $[A,O]$ by the open disk and avoidance
of $A$. Its winding at $A$ is therefore also zero. The interior
reading between $B,C$ would have modulus below 192°, impossible.

Choose a fixed small collar top $\tau$ with the cap wall
$|A|=200s$ empty for $s\le\tau$ by the model enumeration.
Choose these two cuts so late that the whole intervening boundary
neighborhood of $P$ lies in $|A|<200\tau$. Within the class,
$A$ in this neighborhood and $|A|>200s$ is clopen by the cut
exclusion and empty wall. It misses every $K_j$ because each
contains a capped starting hit. Indeed the comparison row has
$|B|=r'$ and $-.93\le w\le2.05$ in the notation of the table
proof. For incoming $C$ use $|B-C|\ge .07r'$, and for outgoing
$C$ use the uniform normalized model separation near equal radius
(or the selected starting cluster). Thus the starting reverse
hits lie well inside the cap. The same reasoning applies to any
compact connection meeting the starting row and reaching $\tau$.

## 3. Two disjoint starting attachments

The return hits are outside the starting cap for large $j$, so
each $K_j$ reaches $\tau$ by the empty wall. Choose the starting
window disjoint from the fixed remote region in the
[original cutoff construction](exterior-probe.md#2-the-two-compact-truncations).
At every sufficiently small hit in a smaller starting window,
§2 puts the apex inside the cap. The component through the hit
within the closed cap up to $\tau$ reaches $\tau$ by compact
clopen separation. It stays in one normalized cluster. Consequently
[cluster persistence](double-projection.md#4-what-a-persistent-small-end-looks-like)
applies uniformly. Failure at arbitrarily small sides would give
connected crossings to this fixed top with an incorrect label
or order. This reasoning uses the boundary observers $A,B,C$
and the interior target $Q$.

The [integer interval test](../tests/test_return_classes.py)
checks all 164 model triples before retaining the $N,H$ labels
and interior prediction. There are four. All have outgoing $A,C$
and $|C|/|A|<1.17$. Exactly one has incoming $B$ and then
$|C|/|A|<1.15$. For the other three $|A|/|B|>1.21$.
Keep the strict margins in the small cluster neighborhoods.

On the starting row $B$ is incoming, so its $L$ pair attaches
to the diagonal by decreasing the second parameter to $b$ at
fixed $b$. This misses every $D$ pair since the latter would
require incoming $A$. For a $D$ attachment take the first
outward parameters $u_0,v_0$ on the outgoing arm at radii
$\rho,1.19\rho$. Take $\rho$ small enough that all possible
interfering hits in the rectangle are below the preceding
threshold and the fixed top is outside the rectangle. Choose
the starting comparison radius much smaller, so all starting
$D$ pairs are inside. On the compact passage from such a hit
to $\tau$ in the starting cluster the outgoing parameters satisfy
$p<a<c$. It meets $a=u_0$ or $c=v_0$ in the closed rectangle.
The latter is impossible by $|C|/|A|<1.17$. At $a=u_0$ decrease
$c$ to $u_0$. This misses every $L$ pair since its outgoing ratio
would have to exceed 1.21 and the ratio on this segment is at
most 1.19. Only first hits, not monotonicity of radius, were used.

These two added segments are mutually disjoint. Each misses the
entire opposite union, since a pair on a segment forces a small
side by uniform continuity, with the third point near the tip.
Their landings satisfy $\ell<p<d$ for $L,D$ respectively.
Choose the top, cuts, thresholds and first-hit rectangle before
the small starting row, then take the initial seeds low enough
for [both starting comparisons](return-classes.md#3-transport-through-folds-at-the-starting-tip).
The uniform thresholds refer to all components reaching the
fixed top. They do not depend on $j$ or on a side floor at $Z$.

## 4. Two alternating comparisons

For $p<z$ work with $L,D$ as given. For $z<p$ transform the
ordered pair by $(u,v)\mapsto(-v,-u)$, interchange $L,D$ and
negate the parameters of the tips. In these new coordinates each
triple again has the form $b<a<c$ with the two sides $(b,a)$
and $(a,c)$. The starting attachments are again ordered
$\ell<p<d<z$, and a return has $a>z$. The transformation acts
only on the parameter plane. Use the original pair order for
reconstructing physical corners.

Choose **one** reference visit with $a>z$ and one exterior
tangent-disk mark $x$ strictly between $z$ and this $a$.
Such marks are dense by taking nearest boundary points to
exterior points approaching any prescribed mark. The connected
apex projection from the starting row reaches $x$.
Keep $x$ fixed. The following two assertions apply to the
actual unions, with the attachments used only in the proof.

1. **From $(b,x)$ in $L(K_j)$ to $(a',x)$ in $D(K_j)$,
   with $b<a'<x$.** Take a triple maximizing $a$ on this same
   compact $K_j$, say $a=m$, $c=c_*$. Complete its $D$ side to
   the diagonal at $c_*$ by increasing the first coordinate.
   The second coordinate $c_*>m\ge x$ misses all of $L(K_j)$,
   its starting segment and the test segment from $(b,x)$ to
   $(x,x)$. With the two starting attachments the boundary order is
   $\ell,d,x,c_*$. Thus the test segment must meet $D(K_j)$.
   Its endpoints and the added segments are excluded, giving
   the strict inequalities.
2. **From $(a',x)$ in $D(K_j)$ to $(b',x)$ in $L(K_k)$,
   with $a'<b'<x$.** Fix this compact $D(K_j)$ and its starting
   attachment. They miss $(z,z)$. Choose a sufficiently late return
   on $K_k$ and attach its $L$ pair to the diagonal by increasing
   the first coordinate at fixed second coordinate $a_k$.
   This whole segment tends to $(z,z)$, misses the fixed compact
   set and has $d<a_k<x$. The order is now $\ell,d,a_k,x$.
   The test segment from $(a',x)$ to $(x,x)$ must meet $L(K_k)$
   strictly in between. The starting segments and the new segment
   are excluded by their positions.

The crossing fact here is for arbitrary compact connected sets.
In coordinates $(m,h)=(v,v-u)$ use
$R_b(m,h)=(m-b)^2+h$. If sets $X,Y$ in $h\ge0$ join edge points
$a,c$ and $b,d$ with $a<b<c<d$ and are disjoint, then
$R_b(Y)R_d(X)-R_d(Y)R_b(X)$ has opposite strict signs at the
two indicated $Y$ endpoints for every $X$. The
[connected scalar lift](../SquarePeg/RootProjection.lean) gives
a connected family of zeros over all of $X$. At $X=(u,0)$
on this family,
$$
 (d-u)(R_b(Y)-R_b(X))=(u-b)R_u(Y).
$$
The difference on the left inside parentheses has opposite weak
signs at $u=a,c$. Its zero forces equality of both levels and
therefore of both coordinates. This proves intersection without
assuming paths of triangles.

## 5. The limiting side is positive

Take the two sets of gaps $x-u$ from the actual $L,D$ hits
at second coordinate $x$. Both are nonempty subsets of $(0,1)$.
The two strict comparisons imply **equal infima**. At least one
set is bounded away from zero. Indeed on $L$ in the comparison
coordinates the apex is exactly the fixed mark $x$. If gaps tend
to zero then $s\to0$ and both other marks tend to that apex.
The exterior tangent disk puts the local closed domain, punctured
at the mark, in a sector of width strictly less than 270°.
A small relative disk neighborhood remains connected after removing
the mark. Its lifted angles agree with that sector branch up to
one constant. This contradicts the prescribed 270° turn.
Here no uniform bound on the disk radii at different marks is needed.

The common infimum lies in $(0,1)$ and is in both closures.
Undo any reflection of the parameter plane. In the original order
the limiting side has distinct endpoints $U,V$ by injectivity.
Both $V+i(U-V)$ and $U+i(U-V)$ belong to the closed curve by
continuity. This is a square of side $|U-V|>0$. In particular
a shrinking sequence of entire return rows cannot serve as the
final size argument. The fixed observer and the two **different**
ways of closing the projections supply that argument.
