# Strict-interior odd cells and protected-order sector charges

**Conditional paper refinement of the arbitrary-order all-gap
dichotomy.** Use the same genuine selected order, integer vector,
ordinary cap degree and square exclusion. No spiral model, new
fixed-side pair equality, or full Lean instantiation is asserted.

Write A=Y (right angle), B=Z, C=X (acute), so
$C=A+i(B-A)$, and use the g-parameter in which the cyclic
order is A,B,C. The low gap has local middle B; the two
high-gap middle roles are A and C. Keep the signed
unmarked low charge $d_0^I$ and high role charges
$d_{1,A}^I,d_{1,C}^I$ on a protected cell J. As before,
$d_0^I$ is odd for a chosen odd cell and the exterior
charges are their negatives by the local cancellation
for each end and role.

## 1. Nested odd cells can strictly contain their limit

Use a dense periodic set D of allowable cuts. Stable
mod-two inside low-gap charges of intervals between cuts
are additive and the full period charge is one. Fix a
reference cut and let $L:D\to\mathbb Z_2$ be cumulative
charge in real lifts, so

$$
L(b)-L(a)=\mathrm{charge}((a,b)),\qquad
L(t+1)=L(t)+1.
$$

There exists a real p such that every neighborhood of p
contains cuts $a<p<b$ with $L(a)\ne L(b)$. Indeed, if
not, for every p choose a neighborhood in which all cuts
$a<p<b$ have equal L. By comparing across p, every cut
in this punctured neighborhood has one common value
$h(p)$ (its value at p itself, if a cut, is irrelevant).
For nearby q the two punctured neighborhoods overlap and
contain a common cut other than p and q, so $h(q)=h(p)$.
Thus h is locally constant on the real line, hence
constant, contrary to $h(p+1)=h(p)+1$. This proves the
claim.

Recursively choose odd cells with closures inside the
preceding cells, diameter tending to zero, and p strictly
between their endpoints. The intersection is p, and
**p belongs to the interior of every chosen cell**.
No finite variation, countable additivity or assumption
that p is not itself a permissible cut is used. In
particular this avoids a one-sided chain whose limit is
an endpoint of every later cell.

## 2. Globally protected marks have a preserved linear order

Let W be the set of true observer labels T with $n_T\ne0$.
For all genuine roots of this selected order/vector their
true turns at these observers have magnitude greater than
pi. A support mark of the Jordan curve cannot be such an
observer: all vectors from that support point to other
points of the closed Jordan disk lie in a half-plane,
so the unique true argument lift has increments of
magnitude at most pi. Reversing the orientation does not
change this magnitude bound.

Choose one supporting cut t0 physically distinct from p
and outside the closure of the small selected cell J.
For example choose a supporting point in a direction
whose support face excludes p, then shrink J if necessary.
Each protected observer T in W has a unique continuous
real parameter lift in $(t_0,t_0+1)$ throughout the
positive genuine selected root space. All true vertices
are distinct, so the relative strict order pi of these
finitely many lifts is locally constant. This implies it
is constant on every compact connected actual continuation,
even during a large-size excursion. No assumption of a
parameter-monotone or path-connected carrier is needed.

For sufficiently small side in the cell J, the three
true parameters are confined to a slightly larger short
arc still avoiding t0. By the unique-largest-gap lemma,
their local order is one of

| local middle | linear order in this common cut interval |
|---|---|
| B (low) | A,B,C |
| A (high) | C,A,B |
| C (high) | B,C,A |

Restrict each order to W. Thus the clopen sectors pi
partition the three local roles. In particular high C
reverses A vs the remaining marks; high A reverses C vs
the remaining marks. If the moved mark and at least one
other mark are protected, that order change is impossible
on any connected actual root continuum whose two small
ends collapse at the same physical point away from t0.

## 3. Split the actual all-gap charge by protected order

The sharper use of this invariant is at the degree level,
before selecting a component. Retain the original all-gap
cap condition $U=\{T_0\in\operatorname{int}J\}$ for one
fixed protected observer $T_0\in W$. There is no new
role wall. Split the actual selected root space $F=c$
into its clopen protected-order sectors pi. The original
physical-side scalar homotopy fixes this genuine triangle
equation, so this additional clopen restriction transfers
unchanged; on compact positive bands it is compactly
isolated exactly as the other discrete labels. We do NOT
transport pi along the moving F deformation used for
unmarked local cancellation. Instead use that deformation's
already established cancellation separately for each
end and small middle role.

For a sector pi let $G_\pi$ be the subset of the three
local roles inducing that relative order. Take the
near-end collars small enough that the actual vertices
stay in the short arc avoiding t0 on all relevant roots
of the scalar size homotopy. Its signed inner
physical-side degree is

$$
D_{J,\pi}^{I}
=\mathbf1_{B\in G_\pi}d_0^I
-\mathbf1_{A\in G_\pi}d_{1,A}^I
-\mathbf1_{C\in G_\pi}d_{1,C}^I.
$$

By rolewise unmarked cancellation,
$D_{J,\pi}^{E}=-D_{J,\pi}^{I}$.
This formula is simply the two-collar difference on the
SAME clopen actual geometric selection. It has not used
a new degree convention for marker fibers.

If any sector charge is nonzero, the original guarded
all-gap cap argument applies to that sector for both
signs. Its seed is at positive size, the small-side wall
is empty by the original fixed-wide cuts, and the
additional relative-order label cannot change at positive
size. Therefore each sign has an actual fixed-seed
connected continuation crossing the positive large-side
threshold and reaching arbitrarily small side outside U.
Their shrinking physical limits lie outside int J,
hence distinct from the strict-interior nested p of
section 1. Even without the latter refinement this gives
the original remote-outside-cell conclusion relative to
the positive inner seed. It does NOT assert that the
two remote signs' limits are distinct from each other.

If the original total all-gap degree is balanced, it may
still have these nonzero sector charges. If ALL sector
charges vanish, the following additional signed
constraints hold (write $d_0=d_0^I$ odd).

| protected labels W | role groups | consequence of all sector balances |
|---|---|---|
| includes A,C, i.e. Y,X | B is a separate group (A,C both reverse their order; with all three protected the groups are singletons) | impossible: low B group has odd $d_0$ and no high contribution |
| exactly A,B, i.e. Y,Z | {B,A}, {C} | $d_{1,C}^I=0$, $d_{1,A}^I=d_0$ |
| exactly B,C, i.e. Z,X | {B,C}, {A} | $d_{1,A}^I=0$, $d_{1,C}^I=d_0$ |
| zero or one protected label | only one order sector | no refinement from this argument |

In particular if both X and Y are wide, the original
all-gap mismatch branch follows by restricting to the
low-role order sector, even when the unmarked total
balance is zero. If exactly one high role is blocked,
only the high role moving the unprotected mark can
carry the compensated odd charge. This is stronger
than inspecting a single role-restricted cap: all
allowed same-order roles are included automatically, and
no return through an allowed role was incorrectly
excluded.

## 4. Two leg generators: bookkeeping and a geometric
remaining question

In the above g-lifts $y=t-a,\ z=t,\ x=t+r-a$,
the oriented side AC=(Y,X) has gap r, and the
other oriented side BA=(Z,Y) has gap $1-a$ (use the
endpoint y+1). They have equal physical length. Their
gap ends are:

| middle role | AC gap end | BA gap end |
|---|---|---|
| B | low | high |
| A | high | high |
| C | high | low |

For the very same actual physical-side residual and
clopen selection, its three local-role contributions
are $\Delta_B=d_0,\ \Delta_A=-d_{1,A},\
\Delta_C=-d_{1,C}$. Using the other leg to parametrize
the same zeros reindexes the end contributions (with
the common coordinate/orientation sign checked in the
corresponding residual). Merely writing the zero
total physical-side degree in both generators does
not give two independent linear constraints. In the
same label, if the compensated odd high role is C,
both leg generators have an odd low-role charge in
the original small neighborhood; if high A, the BA
low role has even signed charge by parity. A
diagonal generator would classify middle A instead.

There is a geometric connection between the generators.
On the oriented-pair strip let U,V be the physical
side and let

$$P=U-i(V-U),\quad R=V-i(V-U),\quad
(f,g)=(\rho(P),\rho(R))$$

with signed distance positive inside. Square exclusion
means $(f,g)\ne(0,0)$ for every distinct pair. AC
projections of I,E are respectively the north and
south phase roots $f=0,g>0$ or $g<0$. BA projections
of I,E are respectively the east and west phase
roots $g=0,f>0$ or $f<0$. All four phase collections
are mutually disjoint at positive size (complementary
crossing would complete a square, even for equal
prediction signs).

For example with canonical A,B,C lifts at a common
physical p, a B-to-C role switch projects in AC from
lower foot p to upper foot p-1 and in BA from upper
foot p to lower foot p. The latter reversed as a
bottom-to-top connection has a different deck
displacement. If actual compact connectors for all
four phases can be clipped to a common positive
truncated strip with all these feet localized near p,
their disjointness forces AC bottom feet earlier
than BA bottom feet and AC top feet shifted by one
later than BA top feet. One may compare disjoint
north/south spanning connectors using the continuous
phase lift on the simply connected strip: between
them an intermediate east or west phase must have
a spanning zero separator. For simple crosscuts this
is the rectangle level-separation theorem, and
compact connected crossing sets can be approximated
inside disjoint neighborhoods by polygonal crosscuts
and then a Hausdorff limit taken.

This last observation is only a possible geometric
route. It requires the indicated original connected
role-switch connectors and control of their clipped
endpoints; small-size band quadruples alone do not
give them. Moreover such a new complementary
phase separator need not have the originally
selected order and integer vector. Extra local
labels, or an unprotected moved observer, may
accommodate the endpoint order without intersecting
the selected sets. No additional same-label
intersection or nonzero-side equality is inferred.

These results are paper refinements of the existing
degree/cap setup. Independent review and full
geometric Lean verification remain required. The
unrestricted conjecture remains open.