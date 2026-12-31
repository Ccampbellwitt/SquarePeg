# Two diagonal comparisons exclude an upper probe on the left

December 30, 2026

**Conditional paper theorem.** Take a positively oriented Jordan
curve, parametrized with period one, with the positive limiting 216°
tip of [the side argument](side-passage.md). Translate $P=\gamma(p)$
to zero. On the closed Jordan disk punctured at $P$ use a lifted
argument in degrees with
$$
  \theta+360\log_2|z|\longrightarrow
  \begin{cases}0&\text{on departure},\\216&\text{on arrival}.\end{cases}
$$
Cut the parameter circle at a supporting point, with $0<p<1$.
Assume square exclusion. Use the empty cap, connected persistence and
angle tests recalled below, including the integer interval inputs.
No hypothesis on the rest of the curve's radial returns is needed.

Use the distinguished exterior probe $E$ from
[the starting comparison](upper-carrier.md#1-extract-the-exterior-probe-using-only-the-side).
We specify the part of that input used here. On $E$,
$$
  C=A+i(B-A),\quad Q=B+C-A,\quad A,B,C\in\Gamma,\quad Q\text{ exterior},
  \qquad 0<a<b<1,\quad b<c<a+1.
$$
Capital letters are physical points, lower case their lifts. Write
$h=c-b$. We use connected compact pieces from a common sufficiently
low seed with an initial passage to a fixed collar top. The
distinguished starting cluster has $A,B$ incoming and $C$ outgoing.
Small interfering hits of $E$ near $P$ obey the cap deletion at $B$
and persistence with
$N=(270,-405,-45)$ in the notation of
[the angle table](return-classes.md#1-which-indices-are-compared).
Shrinking visits stay out of a fixed neighborhood of the tip. Suppose
there is **no** sequence with $h\to0$ and $b$ tending to a point
strictly before $p$, including zero.

Then there is **no** sequence with $h\to1$ and $b\to z<p$.
In particular [upper carrier clearance](upper-carrier.md) and
[the return iteration](return-iteration.md) would leave precisely
this impossible case under the earlier marked starting hypotheses.
This gives a square under those hypotheses. The formal results below
take the comparison data as inputs. There is no conclusion here for
an arbitrary Jordan curve without such data.

## 1. What a signed window can transport

Work in a compact rectangle of an open gap strip, with a continuous
inside-positive signed distance $f$ at a predicted corner. Each use
has its own positive gap and complementary gap floors. Consider a
compact connected starting test $K$ and a continuous coordinate $w$
which goes from below $d$ to above $e>d$ on the two designated ends
of $K$. Suppose $f<0$ on the first wall $w=d$ and $f>0$ on the
second $w=e$ within $K$. Reverse the sign of $f$ for the opposite
case. Select **all** zeros on $K$ with $d<w<e$.

If no connected component of zeros through this selection contains an
unselected zero of $K$, then some such component meets any compact
connected comparison $T$ containing the two ends. Indeed otherwise
separate the selection from the other starting hits and the hits of
$T$ by a relatively clopen part of the compact zero set. The sets
to be separated are closed by the strict wall signs. The integer jump
potential of this part has equal values at the two ends along $T$.
On $K$ the potential has index one, a contradiction. To check this
last assertion, take its negative-side reading to be
$\mathbf1_{w<e}$ and its positive-side reading $\mathbf1_{w<d}$
on their respective closed sign sets. Each is continuous there. The
jump on the zeros is precisely the selected indicator, and its
index equals the original index by uniqueness on the connected test.
This allows arbitrary backtracking, tangencies and disconnected
subsets of the window. A potential with the desired jumps exists by
[the lift on the rectangle](../SquarePeg/JumpExtension.lean).

The following order of argument is important when identifying a
component. Use the unfiltered equations at first.

1. In a closed cap $|M|\le200s$ about the chosen mark $M$, $s$ the
   physical side, small triples lie in disjoint neighborhoods of the
   exact normalized triples. No hit is on the cap wall for
   $0<s\le\tau$ with $\tau$ small and fixed. This is the
   [compact model calculation](double-projection.md#4-what-a-persistent-small-end-looks-like).
   A model right vertex at zero would give two equal radii at a
   quarter turn. A zero acute vertex would give two nonzero marks
   with phase difference $180\pm45$ degrees, unavailable on these
   arms. The complete calculation includes both hypotenuse orders.
2. A connected compact set of zeros through one of our small boxed
   hits either stays in its cluster below the top or has a connected
   passage from that hit to $s=\tau$ in the closed cap. Indeed in
   the latter case the component through that hit in the truncated
   cap must meet the top. Otherwise compact clopen separation from
   the top, and the empty lateral wall, disconnect the original set.
   Within a single test rectangle positive sides have a positive
   minimum. Thus no additional boundary at zero enters this argument.
3. On passages from sufficiently small hits up to the fixed top the
   order, sign and needed readings are those of the model, by
   [connected persistence](double-projection.md#4-what-a-persistent-small-end-looks-like).
   In applying it use positive cyclic order, the side of the missing
   corner and the angular differences at actual marks. These are
   constant on the whole connected set by distinctness, square
   exclusion, continuity and their fixed residues modulo 360°.
   In particular the readings apply to all other hits on this set.
   We make no assumption about labels of tiny components confined
   to the starting cluster.
4. Only now use the large reading at $M$ to exclude smaller
   configurations outside the cap in a fixed neighborhood of $P$.
   Every other small interfering hit there then has its own
   connected passage to the top and obeys the persistent list.
   The thresholds are uniform by the same compactness argument
   with fixed top. This proves isolation if all candidates on $K$
   belong to the selected window.

For step 4 at a 270° observer use
[the exterior disks](return-sides.md#2-keeping-small-interfering-hits-in-the-model-cap).
At a 315° observer the two distances are $s,\sqrt2s$. At either
cut mark $M$ of that argument extend the shorter spoke radially
to $\sqrt2s$ before using the allowed circle arc. If $O$ is the
exterior disk center, the avoidance inequality for direction $u$ at
distance $t$ is $2u\cdot(O-M)\le t$, which persists on extension.
With the radius estimates there, if $200s\le |M|$ the allowed arc
has width at most
$$
 180^\circ+2\arcsin\big(\sqrt2\cdot.00535/.06\big)<195^\circ .
$$
The radial extension and arc stay inside the widened phase sector
$-8^\circ<T<224^\circ$ since the relative radius error is at most
$\sqrt2/200$, the twist change below 4° and the direction change
below 1°. Close this comparison by the short disk path between
the two actual targets, with open part interior. It stays in the
small tip neighborhood and avoids $P,M$. Winding is zero at $O$
by the simply connected widened sector, hence also at $M$ by
avoidance of $[M,O]$. The large reading is impossible. The two
cuts and the empty cap wall make the deleted part clopen, so a
connected set through a capped hit misses it.

## 2. Two windows at one diagonal

Assume upper visits as above. Use $B,C$ as vertices of a diagonal
with $c=b+h$, $0<h<1$. Test the signed distance at
$$
 J=B+\tfrac{1-i}{2}(C-B),\qquad D=B+C-J .
$$
On a zero $B-J=i(C-J)$. Select two types $Y_-,Y_+$ with $J$
outside the forward open arc $BC$,
$\Theta_B(J)-\Theta_B(C)=315^\circ$, and $D$ exterior or interior,
respectively. Here $\Theta_M$ is the continuous interior argument
about the boundary point $M$. Every probe projection misses the
whole zero set, since $D$ there is the actual $A$.

Choose a small fixed radius $r_0$ at the first outward incoming hit
$b_0$ of $B$. The initial $E$ passage gives a member with this
precise $b_0$ and $1.950<|C|/r_0<1.960$. Use the rectangle cut at
the first incoming radius $r_0$ and the first outgoing $2.05r_0$,
as in [the starting row](return-classes.md#2-one-comparison-path-near-the-starting-tip).
Its passage cannot leave on the outgoing edge by the ratio. The
opposite end of the test can use the carrier there, or simply take
$c_0$ at the first outward incoming radius $.50r_0$. Then
$b_0<c_0<p$. Increase $c$ from $c_0$ to the probe endpoint,
holding $b=b_0$. The signed radius $w$ of $C$ divided by $r_0$,
negative on arrival, stays in $[-.93,2.05]$ by the first cuts and
starts negative. This path has no small-side problem at $C=P$.

The [integer checks](../tests/test_probe_end.py) give the following
windows. The wall signs are for inside-positive distance in order
of increasing $w$.

| Window | Range of $w$ | Wall signs | $\lvert J\rvert/\lvert B\rvert$ |
|---|---|---|---|
| $Y_-$ | $(1.90,1.95)$ | $+,-$ | $(1.656,1.658)$ |
| $Y_+$ | $(1.35,1.37)$ | $-,+$ | $(1.035,1.038)$ |

Each window contains just one unfiltered model root. Among the
lower-gap candidates with $B$ incoming, $J$ outside the forward
arc and reading 315°, five survive. They all have $C$ outgoing.
Three have $w>2.05$, and one of each sign remains in the table.
The enumeration checks both positions of an outside $J$. In its
slots $(C,J,B)$ the signed model coordinates are
$(-\mathrm{start},-\mathrm{hit},-\mathrm{start}-1)$ for this
order. Thus an incoming $B$ has the **third** reading.
These strict comparisons transfer for sufficiently small starting
rows. For example divide by the complex displacement of $B$.
For $w>0$ the model $C$ becomes
$w\exp(-i6\pi/5-ik\log w)$ with $k=2\pi/\log2$.
Near the incoming arm the untwisted imaginary part relative to that
arm is negative inside. The tests take this sign reversal into account.

For each late upper probe visit $(b_e,h_e)$ with $b_e\to z$, take a
compact probe piece containing it and the starting endpoint. In
$(b,h)$ go from $(b_0,c_0-b_0)$ to that visit in four legs.

1. Keep $c=c_0$ and increase $b$ to $c_0-\lambda$.
2. Keep $h=\lambda$ and move left to $b=0$.
3. At $b=0$ change $h$ to $h_e$.
4. Keep $h=h_e$ and move right to $b=b_e$.

Here $\lambda>0$ tends to zero. Together with the compact probe
piece these legs form a connected comparison in a compact rectangle
of the open strip. Apply §1 separately to the two boxes, with
$M=B$ and $s=|B-J|$. On a confined component the same normalized
cluster forces the same box on the starting row. A component
reaching the top obeys the five-root list there, so isolation
holds. The first leg is excluded on either kind of component.
Indeed both marks are incoming in the small window, and a
top-reaching component has the cap deletion and persistence at
every such hit. The third leg is remote from a confined cluster
and is excluded on a top-reaching one since 315° forbids support.

The second leg cannot meet a confined cluster since $c\le c_0<p$,
and the last leg is on the wrong gap end. For the latter point,
in the starting cluster the two parameters are in fixed small
neighborhoods of $p$ modulo one, and continuity of the lifts on the
component keeps them in the original local chart. Equivalently on
either horizontal leg $s\to0$ uniformly by periodicity, whereas
$b$ stays in $[0,m]$ with
$$
                 m=\max(c_0,(p+z)/2)<p .
$$
The cap inequality $|B|\le200s$ is then impossible.

Consequently each window gives a connected compact set of actual
$J$ hits from that window to a short diagonal on one of the two
horizontal legs. Both sets reach the fixed top and have the stated
labels throughout. They may vary with the comparison, land at
different abscissas and use different gap ends.

## 3. A third window on a side

On each of these compact sets use $0<b<1$ and the unique lift
$c-1<j<b$. In coordinates $(a,g)=(b,b-j)$ its image is compact
connected. Indeed in the closed gap interval the graph
$\gamma(b-g)=J$ has a single point in each fiber, avoiding both
ends since $J\ne B$. Its projection to the compact domain is a
homeomorphism. For a general pair $(a,g)$ write
$$
 u=a-g,\qquad A=\gamma(a),\quad U=\gamma(u),\qquad
 V=A+i(U-A),\qquad P'=U+V-A .
$$
Test the signed distance at $V$. At the lifted $Y$ hits one has
**exactly** $V=D$ and $P'=C$. Hence the two compact images miss
the entire zero set. Keep the following label $L$ on actual zeros
of this last test,
$$
 u<a<v<u+1,\quad V=\gamma(v),\qquad P'\text{ interior},\qquad
 \Theta_A(U)-\Theta_A(V)=270^\circ,\qquad
 \Theta_V(A)-\Theta_V(P')=270^\circ .
$$

On the capped passage of each $Y$ choose the first incoming radius
$r_1$ at $B$, using the first incoming radius $1.70r_1$ at $J$
as the other cut. Here $r_1$ is fixed **before** $r_0$, much
larger than $r_0$ and small compared with the collar tops.
Both passages must exit at the $B$ edge by the table in §2.
At this common $a=b$ join the two actual $u=j$ parameters,
from $Y_-$ to $Y_+$. All intermediate $u$ are incoming before $a$,
and $w=|U|/r_1\le1.70$. The endpoint ratios straddle the window
$$
                      1.615<w<1.625 .
$$
No monotonicity of $w$ or choice of order for the two $u$ values
is required.

Divide by the complex displacement of $A$. In the model
$$
 A=1,\qquad U=w\exp(-ik\log w),\qquad V=1-i+iU .
$$
The untwisted phase relative to the outgoing arm is
$6\pi/5+\arg V+k\log |V|$ in radians. Its derivative in $\log w$
is $(1+k^2)\operatorname{Re}(U/V)$. The integer checks enclose the
untwisted vector in the right half-plane, verify a negative derivative
and give negative signed distance at 1.625 and positive at 1.615.
Thus the localized jump from $Y_-$ to $Y_+$ is $+1$ (use $-w$ in
§1). The full row can have other hits, including ratios near 1.127
and 1.491 with a different last reading. The jump used here counts
only the indicated window.

For the model positions in slots $(U,A,V)$ use
$(-\mathrm{start}-j_0,-\mathrm{hit},-\mathrm{start}-(1-j_0))$
for **both** enumeration bits $j_0$. There is one unfiltered
root inside this box with the specified input arms. The $L$ tests
give fourteen model roots, all with $U$ incoming and $V$ outgoing.
Seven have $A$ incoming. Just one of those has $|U|/|A|\le1.70$,
and it lies strictly inside the box. Apply §1 with $M=A$ and
$s=|U-A|$. At a boxed hit $s>.615|A|$ so the cap contains it.
These comparisons give isolation, including on rows that visit
other clusters at very small physical side.

Let $x_\pm=(b_\pm,g_\pm)$ be the images of the two short-diagonal
visits. Join them by going on each of their horizontal levels to
$a=0$ and joining the levels there. The two lifted compact sets
and this route are connected together, and along with the starting
row are in a compact rectangle of $0<g<1$ for each comparison.
Negative $u$ is allowed. By §1 there is a compact connection of
$V$ zeros from the box to this route.

On both horizontal legs one has $0\le a\le m$ and
$$
               |\gamma(a-g)-\gamma(a)|\longrightarrow0
               \quad\text{uniformly}.
$$
Indeed the chord at each $x_\pm$ has length $|B-C|/\sqrt2$.
Every accumulation value of the corresponding gap is 0 or 1 by
injectivity modulo one. Periodicity and uniform continuity give
the assertion for arbitrary horizontal travel in $[0,1]$.

A confined component is impossible on the vertical leg at the
support and on the horizontal legs by $m<p$ and the cap inequality.
Thus the connection reaches its top, has the $L$ labels and cannot
hit the vertical leg. At the actual horizontal hit,
$s\to0$ and $a\le m$. Both $A,V$ are protected against support by
the two 270° readings. Starting near $p$, they remain in $(0,1)$
and on the same side of any fixed second supporting cut outside
the starting neighborhood. Hence
$$
                         0<v-a\le\kappa<1
$$
with a fixed $\kappa$. It follows that $v-a\to0$, including if
$a\to0$. This is where protection of the last mark is essential.

## 4. Only one end needs clearance

Use $(a,v)$ with $v=c_e$ on $E$, and coordinates $(a,v-a)$
for the strip. The projections of $E,L$ are disjoint. The ordered
pair determines $B$ or $U$ uniquely by rotation. The same remaining
point would then be both exterior and interior.

Attach the starts to the lower edge using the first incoming
radius $\rho$ at $A$ and the first outgoing radius $1.59\rho$
at the other mark. Among the five $E$ candidates the three with
incoming $A$ all have outgoing $C$ and $|C|/|A|<1.557$. Every
incoming-$A$ candidate of $L$ has outgoing $V$ with
$|V|/|A|>1.627$. Thus $E$ exits at the $A$ cut $e<p$.
At fixed $a=e$ decrease $c_e$ to $e$. The $L$ starting passage
exits instead at the outgoing cut. Move $a$ to $p$ holding $v$
fixed and then move $v$ down to $p$ at $a=p$.

The attachments miss each other and every opposite projection.
Indeed any interfering pair has small side by the triangle
equation. The corresponding observer is near $P$ by the same
equation. Deletion and persistence apply on these connections
reaching their tops. When the first mark is incoming, the second
must be outgoing and the two ratio bounds separate the legs, by
the upper radius bounds inside the first cuts. No persistent
model mark can be at $P$. This also deals with an entire leg
at $a=p$. Equality at a corner of the first rectangle is
excluded by the strict margins.

Fix the tops, deletion neighborhoods and small-hit thresholds
first. Choose $\rho$ small enough for the interference tests and
strictly inside the neighborhoods. Next choose $r_1$ sufficiently
small for the last window to start inside this rectangle, then
$r_0$ sufficiently small for the first two windows to start inside
the $r_1$ cuts. Finally take the seed deep enough for all these
comparisons. Choose the remote visits and $\lambda$ last. These
choices allow all statements about small hits on escaping
components to be uniform. No rate of approach to a remote point is
used.

Take a convergent subsequence of the horizontal $L$ hits with
$a\to x\in[0,m]$. Then $x<e$. In fact the compact interval
$[e,m]$, when nonempty, lies strictly inside the deletion
neighborhood and excludes $p$. There and a little to its left,
$|A|\le200s$ for small sides on these connections, impossible
as $s\to0$. This excludes equality at $e$.

No $E$ approaches $(x,0)$, since $0<c_e-b_e<c_e-a_e$ would
give a lower probe end there. Close a sufficiently late $L$ to
$(x,0)$ first, off the whole $E$ closure. Freeze that compact
connection. Some still later $E$ can close to $(z,1)$ clear of it,
since $h_e\to1$ implies $b_e-a_e\to0$ and $c_e-a_e\to1$.
The bottom order is $x<e<p$ and the last endpoint is on top.
These endpoints alternate, contradicting
[strip separation](../SquarePeg/StripEnds.lean). The upper
endpoint does not need to miss the closure of the entire $L$
family.

## 5. Verification and scope

* [SelectedJump](../SquarePeg/SelectedJump.lean) proves the
  localized index, extraction of a single connected set of zeros
  and transport with two connected attachments.
* [ProbeEnd](../SquarePeg/ProbeEnd.lean) proves a uniform positive
  floor for the final reverse visits from the attached projections,
  lower clearance and cap data. It proves that the detour misses all
  permitted visits and contradicts the last window.
* [ProbePassage](../SquarePeg/ProbePassage.lean) proves existence
  and continuity of the backward gap, compact connected projection,
  the identity of the omitted vertices, and extraction of the two
  short visits. Its theorem `square_of_tests` concludes
  `Exchange.HasCenteredSquare (range γ)` from two diagonal tests
  and compatible last tests, using the same actual configurations.
  `DiagonalTest` requires isolation and the first-leg and
  supporting-cut exclusions on connected hits. `SideTest` requires
  the last window, its isolation and persistence to actual reverse
  hits on the comparison. `Diagram` includes the attached projections,
  clearance, cap parameters and an upper approach. These data are
  geometric inputs.
* The [integer tests](../tests/test_probe_end.py) check the
  164-root list, both orders, strict separation and wall signs.
  Their coverage uses the existing
  [model enumeration](../tests/test_spiral_degrees.py). The
  derivation of the geometric inputs above is on paper.

Euclid developed the second reverse comparison. The lead replaced
a common limiting point by the detour through the cut and used a
localized jump before filtering. Degree and Erdős independently
checked the changes and the integer bounds. Euclid confirmed the
reduced labels and the need to isolate the last window. Connector
checked which earlier clearances were used. In particular separate
radial extrema or an arbitrary common observer would not have
given the side identity in §3. C4 and ROOT remain open.
