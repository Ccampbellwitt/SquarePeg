# The two side projections force all three boundary incidences

December 30, 2026

**Conditional paper theorem.** Use the hypotheses and the order of choices
of [the exterior probe comparison](exterior-probe.md) and
[the diagonal attachments](alternating-ends.md). The starting tip $P$ has
the positive limiting 216° model. Assume square exclusion, fix a common
positively supported marked carrier seed without an upper shrinking
sequence, and use the distinguished exterior probe seed. Denote the
increasing unions of the two seeds' compact connected truncations by
$I$ and $E$, respectively. Let $Z$ be a lower shrinking limit of $E$
with a positive gap of limiting directions. It is also a lower limit of
$I$. In the frame of the gap $(0,L)$ the incoming and outgoing limiting
intervals are $[L,\alpha]$ and $[\beta,360]$ in degrees.

No further bound on $\alpha$ is needed for the following conclusions.

* Both $I$ and $E$ have arbitrarily small configurations with all three
  actual corners strictly incoming at $Z$, and also with all three
  strictly outgoing.
* On **each** family every one of $A=Z$, $B=Z$ and $C=Z$ occurs at
  arbitrarily small positive sides. These are separate hits.
* The two passages through the fixed observer in
  [§6 of the diagonal argument](alternating-ends.md#6-what-happens-between-the-two-incidences)
  therefore apply also when $\alpha\ge L+315$.

The new step is to reverse the order of attachment at $P$ on changing
from diagonal pairs to side pairs. The attachment paths lie in parameter
space. They never enlarge a family of physical solutions.

## 1. Attaching the side pairs at the starting tip

Use lower-case letters for parameters in the supporting cut, and $z$
for the parameter of $Z$. The complex equations on both families are
$$
 C-A=i(B-A),\qquad Q=B+C-A,\qquad s=|B-A|>0.
$$
On the annulus of ordered parameter pairs $(u,v)$ take coordinates
$(v,h)$ with $h=(v-u)\bmod 1$ in $(0,1)$. Adjoin the two boundary
circles. The side pairs are
$$
              I:(c_i,a_i),\qquad E:(a_e,b_e).
$$
Each determines the corresponding unmarked triangle continuously.
The projections are disjoint. At a coincidence the probe corner
$C_e=C_i+i(A_i-C_i)$ would be the actual carrier prediction $Q_i$,
contrary to square exclusion.

We construct disjoint paths to $h=0$ ending in order $E_P,I_P$
in the small window of $P$. Each path misses the entire opposite
union. These are the reverse of the starting attachments $I_P,E_P$
for the diagonal projections in
[§2 of the diagonal argument](alternating-ends.md#2-the-starting-order-on-the-diagonal-cylinder).

**The probe path.** Parametrize the incoming arm *outwards* from $P$,
reversing boundary order. Let $f(t)$ be distance to $P$ at outward
parameter $t$, with $f(0)=0$. For two incoming marks ordered along
the positive boundary, let $x$ be the outward parameter of the second
and $y$ that of the first, so $0<x<y$.

In the distinguished starting cluster $A_e,B_e$ are both incoming
and the ratio $f(y)/f(x)$ for their side pair is strictly below
$1.3$. Indeed its [model side position](exterior-probe.md#1-the-distinguished-cluster)
is $-k$ with $4.588<k<4.589$, giving ratio $k/(k-1)$.
For a persistent carrier side pair with both marks incoming, the
same ratio is strictly above $1.8$, since
$|A_i-P|<0.54|C_i-P|$ on the
[exact roots](diagonal-fibers.md#1-three-readings-transported-from-the-initial-tip).
These looser strict bounds hold throughout sufficiently small
cluster neighborhoods. For the carrier this includes every possible
interfering hit at sufficiently small side in the starting window.
The [cap deletion and persistence argument](double-projection.md#4-what-a-persistent-small-end-looks-like)
applies because such a hit lies on a compact component reaching a
fixed larger collar top. Restricting that component to the closed
collar gives a crossing from the hit to the top by compact clopen
separation and the empty cap wall. Thus the small-side threshold
can be imposed before choosing the initial side $d$.

Use a fixed small probe comparison top in the distinguished cluster.
Choose a small radius $r>0$ and take the first outward parameters
$x_r,y_r$ at radii $r,3r/2$, respectively. Then $0<x_r<y_r$.
The entire arc up to $y_r$ can be made as short as needed to stay
in the starting window and to put any carrier hit there below the
preceding threshold by uniform continuity. Choose $r$ also so that
the probe at its comparison top lies outside the rectangle
$x\le x_r$, $y\le y_r$. This follows, for example, by taking $3r$
smaller than the top side. Next take the capped probe side $\sigma$
sufficiently small that the starting probe lies strictly inside.
These choices fit the [original order of cutoffs](exterior-probe.md#2-the-two-compact-truncations).

A compact connected passage from the chosen probe seed to the comparison
top in that cluster exists by [the seed construction](exterior-probe.md#4-one-probe-seed-at-all-cutoffs).
On this passage $0<x<y$ throughout. By connectedness a point reaches
$x=x_r$ or $y=y_r$ in the closed rectangle. The latter would have
$f(y)/f(x)\ge 3/2$, impossible. At the former keep $x=x_r$ and move
$y$ down to $x_r$. The radius at $y$ is at most $3r/2$ throughout
by the first-hit choice. This segment misses every carrier pair
since $f(x_r)=r$. It lands at the parameter $E_P$ of the incoming
mark $x_r$. No monotonicity of $f$ is used. Keep this point of
attachment and its compact probe passage in all subsequent probe
truncations by enlarging them within the increasing union if needed.

**The carrier path.** In a smaller window at $P$ the retained probes
have a fixed positive lower bound on their side gaps after the
$\sigma$ cutoff. A sequence violating it would have side tending
to zero in the deletion neighborhood, and would be excluded either
by the micro deletion or by the capped cutoff. Now take $d$ as in
[the cutoff construction](double-projection.md#7-choosing-the-cutoffs-without-extending-a-selected-piece),
small enough that the carrier seed and the short segment increasing
$c_i$ to $a_i$ at fixed $a_i$ are in that window below this gap bound.
Both coordinates are strictly after $E_P$ since they approach $P$.
This segment misses the probe union and the first segment. It lands
at $I_P$ as required. All starting choices precede selection of the
remote limit $Z$.

## 2. Connected comparisons near the return

Take a local parameter interval at $Z$ disjoint from the starting
window. The positive gap excludes upper shrinking sequences there.
For sufficiently near pairs the orders on the actual families are
$B_i<X_i<C_i<A_i$ and $A_e<B_e<C_e$. The missing actual corner
is local by the triangle equation and inverse continuity of the
Jordan parametrization. Shrink the working interval, if necessary,
so that this applies also to side pairs with coordinates between
the given coordinates.

For a compact connected set $K$ of actual configurations in one
compact seed truncation in this neighborhood, we have the following
comparisons.

* If $K$ is in $I$ and $a_i>z$ on $K$, there is a compact connected
  set over all of $K$ with
  $c_i<a_e<b_e=a_i$.
* If $K$ is in $E$ and $a_e<z$ on $K$, there is a compact connected
  set over all of $K$ with
  $c_i=a_e<a_i<b_e$.

Each comparison pairs the given configurations with actual projected
side pairs in one compact truncation of the other seed. An unmarked
triangle on that other family is determined by the projected pair.
The comparison requires no continuous selection of a marked carrier
fiber. Singletons $K$ are allowed.

For the first claim fix the compact carrier truncation containing
$K$, with its starting segment. Attach a low probe pair arbitrarily
near $(z,0)$ in $(v,h)$ coordinates to the bottom at its second
parameter by increasing the first to the second. This short segment
can miss the entire fixed compact carrier set, which avoids $(z,0)$.
Its landing parameter can be taken strictly before every $a_i$ in
$K$, since $\min_K a_i>z$. Take a compact connected probe truncation
containing both that pair and the starting passage of §1. Its
projection with the two probe segments attached is a compact
connected set $F$ disjoint from the fixed carrier set.

Fill the $h=1$ circle by a disk. The fixed carrier set lies in one
component of the complement of $F$. The point $(a_i,0)$ for any
configuration of $K$ lies in a different component, by the cyclic order
$$
                 E_P,\quad I_P,\quad E_{\rm low},\quad a_i.
$$
Indeed a path from $I_P$ to that endpoint in the complement would
join alternating boundary points disjointly from $F$, excluded by
[the disk separation argument](alternating-ends.md#3-comparing-the-two-actual-continua-at-the-return).
Use distance to $F$ with negative sign on the component containing
the carrier set and positive sign on every other complementary
component. The signed distance is continuous and has opposite
strict signs at the endpoints of each interpolation from
$(c_i,a_i)$ to $(a_i,a_i)$ at fixed second parameter. The
[connected scalar lift](diagonal-fibers.md#2-a-connected-second-mark)
gives a compact connected set of zeros projecting onto $K$.
The separated second parameters exclude both added segments, so
all hits are on the actual projected probe and satisfy the strict
order in the first claim.

For the second claim fix the probe truncation with its starting
passage and segment. Attach a sufficiently low carrier pair at its
first parameter by decreasing the second to the first. Keep this
segment clear of the fixed compact set and strictly after every
$a_e$ in $K$. Use the carrier projection with both segments as $F$.
The order is now $E_P,I_P,a_e,I_{\rm low}$. Interpolate from
$(a_e,b_e)$ to $(a_e,a_e)$ at fixed first parameter. The same
signed distance and connected lift apply, with the added segments
excluded by the first parameters. This proves the second claim.

## 3. Actual configurations on both sides of the return

Use only the $C=Z$ conclusions of
[§5 of the diagonal argument](alternating-ends.md#5-forced-hits-of-the-shrinking-point)
at first. Those conclusions did not require $\alpha<L+315$.
All inequalities here are in local parameter order.

* Start with arbitrarily small $C_e=Z$ hits. Then $a_e<b_e<z$,
  so the second comparison of §2 gives
  $b_i<c_i=a_e<a_i<b_e<z$. These are entirely incoming carriers.
* Start with arbitrarily small $C_i=Z$ hits. Then $z=c_i<a_i$,
  so the first comparison of §2 gives
  $z=c_i<a_e<b_e=a_i<c_e$. These are entirely outgoing probes.
* For each such outgoing probe apply the first
  [diagonal comparison](alternating-ends.md#3-comparing-the-two-actual-continua-at-the-return).
  It gives $z<b_e<b_i<c_i=c_e<a_i$, an entirely outgoing carrier.
  For each incoming carrier the second diagonal comparison gives
  $a_e<b_e=b_i<c_e<c_i<z$, an entirely incoming probe.

In every step both coordinates of the compared pair converge to
$z$ by order, and its remaining corner tends to $Z$ by the triangle
equation. All hits have positive side since they are on actual
compact truncations. The truncations need not be the same at
different scales.

## 4. Removing the extra angular hypothesis for the passages

Fix a sufficiently small working chart and top side $t>0$ as in
[the individual arm barriers](alternating-ends.md#4-two-barriers-from-individual-arms).
From each of the four sequences of §3 trap compact connected crossings
through its low point up to $t$ on its own family. We recall why the
$C$ projection hits $Z$ on sufficiently late crossings of **each**
sequence.

If $C$ stays incoming, $B<C<Z$ throughout. At the top $B$ stays
a fixed parameter distance before $z$ because $|B-C|=\sqrt2t$.
Sweeping $B$ from the low point to the top therefore hits the
incoming barrier, which requires $C>Z$ on either family. If
$C_i$ stays outgoing, $Z<C_i<A_i$ and the fixed top side force
an outgoing apex sweep, excluded by the outgoing barrier. If
$C_e$ stays outgoing, the first diagonal comparison gives
$b_e<b_i<c_i=c_e$ over the crossing. The low carrier pairs shrink,
and the $C_e$ projection has a fixed outgoing reach along a
subsequence by the
[first-radius argument](alternating-ends.md#5-forced-hits-of-the-shrinking-point).
This would give the same prohibited outgoing apex sweep since
$a_i>c_e$. These contradictions exclude any subsequence avoiding
$C=Z$.

On an initially incoming carrier crossing, $A_i$ starts before $Z$
and is after $Z$ at $C_i=Z$. It therefore hits $Z$. On an initially
outgoing carrier crossing, $B_i$ starts after $Z$ and is before $Z$
at $C_i=Z$. It too hits $Z$. On an initially outgoing probe crossing
both $A_e$ and $B_e$ start after $Z$ and are before it at $C_e=Z$.
Thus all three marks hit $Z$ separately in each family. Repeating
with shrinking charts and tops gives arbitrarily small positive
sides.

In particular, on each initially outgoing crossing the function
$(z-b)/(c-b)$ starts negative and reaches 1 at $C=Z$. The compact
connected restriction covering $[0,1]$ from
[the fixed-observer passage](alternating-ends.md#6-what-happens-between-the-two-incidences)
now applies without the old restriction on $\alpha$. Choose the
probe subsequence with the three nearest witnesses of that proof
at each fixed top to calibrate the exterior readings. The remainder
of the angle argument is unchanged. The same observer $Z$ lies
strictly inside a carrier diagonal and on the extension of a probe
diagonal on separate compact passages.

At the $B_e=Z$ hits of these calibrated probe passages we also retain
the earlier quarter turn from
[the exterior reading argument](alternating-ends.md#1-when-the-first-diagonal-mark-of-the-probe-must-be-outgoing).
In coordinates based at $Z$, $Q_e=-iA_e$. The exterior difference
of the readings of $B_e,Q_e$ is 315° at $A_e$ and close to zero
at a fixed earlier observer for sufficiently small crossings.
At level 180° the observer is a mark $R_e<A_e$ on the open
segment $B_eQ_e$, so $R_e=-iuA_e$ with $0<u<1$.

This argument supplies no uniform side bound across decreasing tops.
Even on a fixed compact connected crossing, equality of the two
radii with the side can occur at $A=Z$. Indeed $|B-Z|=|C-Z|=s$
there by the triangle equations, while $Q\ne Z$ under square
exclusion. The $A=Z$ hits above must therefore be distinguished
from fourth contact. The comparisons and their geometric
application are paper deductions.
