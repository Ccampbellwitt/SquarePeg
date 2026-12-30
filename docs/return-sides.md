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

## 6. What survives without a gap of directions

The argument also gives a one-sided restriction using just a
common **lower** shrinking limit. Keep the other starting, degree,
cutoff and no-upper-carrier hypotheses. In this section all letters
are again in the original supporting cut. Under square exclusion:

* There is at most one lower shrinking limit of the distinguished
  probe. If it exists then $z<p$ and it has all limiting directions.
* At this limit all sufficiently near **lower** configurations have
  $z<b_i<c_i<a_i$ on the carrier and $z<a_e<b_e<c_e$ on the probe.
  There is no assertion here that an upper sequence is absent on
  the probe.

Here are the details, including the equality cases. The starting
row calculation uses the two seed passages at $P$ only. Choose
arbitrarily low pairs on $I$ and $E$ approaching the same $z$,
which exists on $I$ whenever it does on $E$ by
[the common-end result](exterior-probe.md). Join their lifted
coordinates by a **straight segment** in the strip. It need not
be an axis segment or preserve any contact. The compact connections
of §1 now have visits tending to $(z,z)$, without a prescribed
side of approach. Each still reaches the fixed collar top.
Include also every other compact reverse connection meeting the
starting row and reaching that top. The uniform starting arguments
and the two comparisons apply to this entire collection.

Suppose first that $p<z$. Then **every such reverse connection
has $c<z$ everywhere**. In fact if one has $c>z$ then the connected
$c$ projection from the starting row reaches a tangent-disk mark
$x>z$. Start §4 at the second step with a $D$ hit. The late
attachments only need to converge to $(z,z)$, and §5 gives the
contradiction. Thus $c\le z$ on the collection. Even $c=z$ is
impossible. At that $D$ hit use a late $L$ attachment at
$a_k<c_k\le z$ to obtain an $L$ hit with $a=z$, contradicting
$a<c\le z$. Reversing coordinates as in §4 proves **$b>z$**
on the collection when $z<p$.

It follows that for $p<z$ there cannot be one point of each of
$I,E$ with both lifted $c$ coordinates at least $z$. For $z<p$
there cannot be one of each with both lifted $b$ coordinates
at most $z$. Otherwise the straight segment between those points
stays in this same coordinate half-plane, and §1 supplies a
forbidden connection. It reaches the required top because a
connected set staying below that top from the starting row would
remain capped with small gap and coordinates in the starting
window. For this observation choose the top small relative to
the fixed excluded neighborhood of $P$. At small side the cap
forces the physical marks near $P$, and continuity from the
starting row keeps their lifts in that window.

For clarity, use the [diagonal attachments](alternating-ends.md#2-the-starting-order-on-the-diagonal-cylinder)
in order $I_P,E_P$ and the [side attachments](side-attachments.md#1-attaching-the-side-pairs-at-the-starting-tip)
in order $E_P,I_P$. Their construction uses only the starting
collars. To compare a fixed actual pair far from $P$ with the
opposite family, attach a sufficiently low opposite pair near
$z$ by closing its short parameter gap. This misses the fixed
compact truncation and its starting segment. When the landings
alternate, the segment closing the fixed pair must meet the
actual opposite projection. All uses below concern local pairs
in increasing order. On the diagonal these are lower pairs.
On the side cylinder an $E$ hit gives $a_e<b_e$ even if its
diagonal order is upper. The other projection has $c_i<a_i$.
These comparisons use only disk separation as in
[the side proof](side-attachments.md#2-connected-comparisons-near-the-return).
Equivalently lift the two compact attached sets to ordered
pairs using the cuts of §1 on the diagonal, and the displayed
linear orders on the side. The low attachments have the ordinary
local lifts, so the same half-plane intersection lemma applies.

**If $p<z$.** A near lower carrier with $c_i\ge z$ has $a_i>z$.
A low probe side attachment near $z$ forces a probe with
$c_i<a_e<b_e=a_i$ by the order $E_P,I_P,E_{\rm low},a_i$.
Its lifted $c_e=b_e+h_e$ exceeds $z$, which is forbidden together
with $c_i\ge z$. Hence all sufficiently near lower carriers have
$c_i<z$. A near lower probe with $c_e\ge z$ now forces a carrier
with $c_i=c_e$ by closing its diagonal at the second coordinate.
Indeed a sufficiently low carrier segment lies strictly in $c<z$,
and the order is $I_P,E_P,I_{\rm low},c_e$. The resulting
pair is local since its two parameters lie between the test
endpoints. This is again impossible.

Thus near lower probes have $a_e<b_e<c_e<z$. Trap connected
crossings from arbitrarily low such points to a fixed small top
by the [two tangent-disk cuts at the 405° observer](exterior-probe.md#2-the-two-compact-truncations)
$B_e$. Choose the working interval and top so that all three
marks stay in the chart and the lifted order stays lower.
This uses connectedness and the separation of the two gap ends
at small side. The order just proved holds throughout these
crossings. At the top $a_e$ is bounded away from $z$, since
the whole triangle is on the parameter arc from $a_e$ to $z$.
Consequently the apex sweeps the first outward hit of a fixed
small radius about $Z$ on the incoming arm. At this hit the
arc from the apex towards $Z$ is inside the closed disk of
that radius, so the readings at the apex of $B_e,C_e$ along
this arc differ by at most 180°. This contradicts the probe
reading 270°. It excludes $p<z$ without an angular gap.

**If $z<p$.** A near lower probe with $b_e\le z$ has $a_e<z$.
A low carrier side attachment forces $c_i=a_e<a_i<b_e$ by
the order $a_e,I_{\rm low},E_P,I_P$. Then $b_i=c_i-h_i<z$,
forbidden together with $b_e\le z$. Thus $b_e>z$. A near lower
carrier with $b_i\le z$ would force $b_e=b_i$ by the order
$b_i,E_{\rm low},I_P,E_P$ on the diagonal, using a low probe
segment strictly in $b>z$. Hence $b_i>z$. Finally if $a_e\le z$
use the same side comparison as before with a low carrier
segment strictly beyond $z$. It gives $c_i=a_e\le z$, impossible
for the resulting local lower carrier. This proves both stated
orders. Two different such ends are impossible by the restriction
on the lifted first coordinates at the larger end applied to low
pairs near the smaller one.

The first-radius proof does not reverse for free. At a last carrier
apex the two earlier actual marks have a 90° difference. The 405°
difference uses the interior prediction. Its joining path need
not stay in the first-hit disk. This one-sided full-direction case
and upper escape are open here.

## Verification and scope

[ReturnSides.lean](../SquarePeg/ReturnSides.lean) treats the
half-plane intersection, the smaller-gap step with a disjoint
barrier and alternating endpoints, the common infimum and the
square conclusion given the two physical side tests. The
[interval calculation](../tests/test_return_classes.py) checks
the model labels and ratio margins. The actual clopen transport,
choice of passages, attachments and disk barriers remain paper
arguments. The original joint degree still needs a full formal
geometric identification. There is no unrestricted square theorem
here.

The topology reviewer proposed the extremal-apex comparison and
the one-sided extension. The fixed-observer reviewer independently
checked the cut lifts, both orders and the strict descent. The
geometry reviewer verified the four model roots and independently
identified the need to replace the 405° deletion. The lead checked
the bounds, used finite closing segments at the extremal apices,
derived the two-level intersection proof and implemented the
certificates. The alternative approach of matching one base mark
on the two earlier-$Q$ families did not give simultaneous matching.
The ten research roles were combined in four assignments. The
earlier geometric degree inputs have not been independently
reconstructed in full.
