# The original family sweeps a sector by chords

December 30, 2026

**Paper theorem.** Keep the [clipped crossings](interior-excursion.md#3-two-barriers-at-different-radii)
at the 45° gap $(0,45)$ around $Z=0$, with both extension marks
retained. Write $s=|A-C|=|B-A|$ and let $s_0$ be the side at
**any** encounter with a nearest barrier $C=D^\pm$ on the clipping.
For every fixed $0<e<22.5$ in degrees and $0<k<1$, on all sufficiently
late pieces one compact connected family of pairs $(T,\text{configuration})$
satisfies $T\in[A,B]$ and covers the whole sector
$$
 T=0\quad\text{or}\quad
 e\le\arg T\le45-e,\qquad 0<\operatorname{Re}T\le k s_0 .
$$
All pairs lie over the original clipped component. At $T=0$ in particular,
$$
 Z\in[A,B],\qquad |C-Z|,\ |Q-Z|\in[s,\sqrt2s],
$$
so both distances are controlled by that same side. This rules out a continuation
with all its middle marks strictly closer to $Z$ than the corresponding
side. The contact is on a chord. It gives no assertion that $Q$ belongs
to the curve.

## 1. Forcing an opposite direction on the same piece

In the gap frame take $h(x,y)=x\sin(22.5°)-y\cos(22.5°)$.
The encounter satisfies $p_+=o(s_0)$ and
$$
 A_0/s_0\to1,\qquad B_0/s_0\to1+i
$$
by [nearest equality](turning-sectors.md#3-how-far-into-the-45-gap-the-curve-must-go)
on either arm, with the endpoints assigned by the oriented square.
In particular $h(A_0)>p_+$.

There is another configuration on the **same clipping** with
$$
 h(B-A)>0.                                                       \tag{1}
$$
Suppose instead $h(B-A)\le0$ throughout. Since $Q-C=B-A$ this
would give $h(Q)\le h(C)$ everywhere. Let $H$ be the maximum of $h$
on the three compact projections of $A,C,S$, where $C\in(A,S)$ and
$V_S>180$ on the retained lift. Then $H>p_+$. Choose among all points of the
three projections at height $H$ one of maximum squared radius.
This $R$ cannot be a $C$ anywhere, since the corresponding $A,S$
would have height $H$ and at least one would have larger squared
radius by strict convexity. At the chosen occurrence $V_R>180$
since $V_A=405$ and $V_S>180$. At the low configuration $|V_R|<10$
because $|R|\ge H>p_+$. Therefore $R\in(C',Q')$ at some configuration.
Under the supposition, $h(Q')\le h(C')\le H$, so both endpoint
heights equal $H$.

But $C'\in(A',S')$ now forces $h(A')=H$ as well. This puts
the three distinct points $A',C',Q'$ on one straight line, whereas
$C'A'$ and $C'Q'$ are perpendicular and have the same positive
length. This contradiction proves (1).

## 2. One sign change for all targets

Fix the sector in the statement and omit its tip for now. For every
such $T$ and each configuration, neither $A-T$ nor $B-T$ is zero.
Their directions avoid the sector $[e/2,45-e/2]$. Indeed adding
a vector in this convex sector to $T$ would put a genuine local
boundary mark in a fixed closed subsector of the free gap. Use the
continuous angle representatives
$$
 -315-e/2\le a=\arg(A-T)\le e/2,\qquad
 45-e/2\le b=\arg(B-T)\le360+e/2 .
$$
The two branches differ by a full turn for the same direction.
Put $f=b-a-180$.

At the nearest encounter the real parts of $A_0-T,B_0-T$ are both
positive, bounded below by $(1-k-o(1))s_0$. The first vector has
negative imaginary part or angle at most $e/2$ and the second
has positive imaginary part. More explicitly, the slope of $T$
is below one, so $B_0-T$ has positive height. Also
$\operatorname{Im}(A_0-T)\le o(s_0)$ and
$$
 \operatorname{Im}(B_0-T)-\operatorname{Re}(B_0-T)
 =\operatorname{Re}T-\operatorname{Im}T+o(s_0)\ge-o(s_0).
$$
Thus the ordinary angle of $B_0-T$ is at least $45-o(1)$, so
$a,b$ are the ordinary right-half-plane representatives and $f<0$.

At the configuration of (1) we have $f>0$ for every such $T$.
Indeed $f\le0$ would give
$$
 -135-e/2\le a\le e/2,\qquad 45-e/2\le b\le180+e/2.
$$
On the first interval $h$ is strictly positive on unit vectors,
and on the second it is strictly negative. Then
$h(B-A)=h(B-T)-h(A-T)<0$, impossible. At a zero of $f$ the
vectors are opposite, so $T$ lies in the open chord.

## 3. Covering every target, including the tip

Intersect the sector with $\operatorname{Re}T\ge k s_0/n$ for $n\ge2$.
This is a compact convex trapezoid. Take a finite $1/n$-net and a
polygonal path in the trapezoid visiting all its points. Pull the
continuous test back to the product of the clipped piece and this
path's parameter interval. The two witnesses of §2 work for every
parameter. The [crossing lemma](interior-excursion.md#4-a-return-with-a-connected-family-of-near-contacts)
gives a compact connected set of zeros covering the interval.
Its image in the product with the target sector covers the net.

Keep the clipping fixed. In the compact product take a subsequential
Hausdorff limit of these nonempty compact connected sets. It is
connected, since a separation into two disjoint compact sets would
separate nearby approximants by disjoint neighborhoods. The target
projections converge to the full sector, and the incidence $T\in[A,B]$
is closed by compactness of the chord parameter. This proves the
claim without making any continuity assumption on the angles at
$T=Z$. We allow $Z=A$ or $Z=B$.

At $T=0$ write $A=t s u$, $B=-(1-t)s u$ with $0\le t\le1$ and
$|u|=1$. Then
$$
 C=(t-i)s u,\qquad Q=(-(1-t)-i)s u .
$$
The length bounds follow. At positive $T$ the same formulas hold
after subtracting $T$ everywhere. In particular
$s\ge 2\operatorname{dist}(T,\Gamma)$ since the endpoints are on
the boundary. This is a lower bound on each fixed nonzero target,
which can shrink with the chosen clipping.

## 4. A strict angular excursion beyond the chord hit

The support test has a stronger consequence. In this section use
interior probes $T$ on the ray 22.5°, so that the branches in §2
are defined even when an endpoint equals $Z$. Write $m=\max |C|$.
There are constants $c,\delta>0$ such that for every sufficiently
late clipping and **every** such probe with $0<|T|\le c m$,
$$
 \max_{\text{clipping}}\big(\arg(B-T)-\arg(A-T)\big)>247.5+\delta,      \tag{3}
$$
with angles taken on those specified branches. Thus for probes
also small compared with $s_0$ the original connected family must
pass through 180 and continue at least another 67.5°. No monotone
parametrization of this passage is claimed.

### Passing the supports to one limit

If (3) fails, take successively later clippings with $|T|/m\to0$
and upper bound $247.5+o(1)$. Divide by $m$ and take a Hausdorff
limit of the compact sets of tuples $(A,B,C,Q,x,y)$, where $x,y$
are the two slit angles in §2. All positions are bounded because
the maximum side is $O(m)$. Every limit tuple satisfies
$$
 -315\le x\le0,\qquad 45\le y\le360,\qquad y-x\le247.5 .
$$
Indeed every fixed closed subsector of the gap is clear eventually,
and translating the slit origin to $T$ preserves avoidance of each
such subsector containing direction 22.5°. The angles describe the
nonzero limiting marks and are kept as coordinates at zero marks.

Let $K$ be the convex hull of zero and all limiting $Q$. It contains
all limiting $A,C$. For any unit linear functional, apply the
maximizer and tie argument of §1 before taking limits. If the maximum
on $A,C,S$ exceeds $p_+$, some $Q$ has strictly higher value. Otherwise
the maximum after normalization is at most $p_+/m=o(1)$. Passing to
the limit gives the support inequality in every direction, hence the
inclusion by convex separation. In particular $K$ contains a point
of modulus one from the middle projection.

Put $p=x+180$ and $v=B-A$. We have
$$
 -22.5\le p\le180,\quad45\le y\le247.5,\quad -135\le y-p\le67.5 .
$$
Since $v=(-A)+B$, a nonzero tuple has $v\ne0$ with direction between
$p$ and $y$ on this real interval. At a nonzero supporting $Q$ with
outward normal angle $\phi$ both $Q-C=v$ and $Q-A=(1+i)v$ have
nonnegative projection. Therefore
$$
 \arg v\in[\phi-90,\phi+45]\pmod {360}.                          \tag{4}
$$
Here a supporting point means one maximizing the given linear
functional, with no smoothness of the convex hull assumed.

### Two support directions

First take $\phi=-22.5$. Equation (4) permits only the interval
$[-22.5,22.5]$ or the direction $247.5$. In the interval case
$p\le22.5$ and $y\le90$. The summands of $Q=-iA+(1+i)B$ when nonzero
have directions in $[67.5,112.5]$ and $[90,135]$, respectively.
Both projections are nonpositive. Equality at nonzero $Q$ requires
$B=0$, $p=-22.5$ and $Q$ on the ray 67.5°.

The exceptional direction $247.5$ requires $A=0$ and $y=247.5$.
Then $C=iB$ has direction $337.5$ and $Q=(1+i)B$ has direction
$292.5$, with equal positive projection. If the support value
were positive, every maximizing $Q$ would be on this same ray.
The exposed face of the compact convex hull would consist of
one point. Yet its associated $C$ must belong to that face and
has a different direction. This is impossible. Thus the support
value is zero, and equality at nonzero points is possible only on
the 67.5° ray. The directions of nonzero points of $K$ lie in
$[67.5,247.5)$.

A nonzero $A$ must now have direction in $[157.5,247.5)$, so
$p<67.5$ and $y<135$. If $A=0$ and $B\ne0$, then $C=iB\in K$
implies $y<157.5$. Thus every nonzero $v$ has direction in
$[-22.5,157.5)$. For the second normal $\phi=247.5$, (4) would
require $[157.5,292.5]$, disjoint even modulo 360. No nonzero
$Q$ can maximize this functional. Consequently the support is
zero and only zero attains it. Intersecting the two half-planes
confines all nonzero directions of $K$ to $[67.5,157.5)$.

This forces $A=0$ on every limiting tuple. Let $M$ be the convex
hull of zero and all limiting $C$. Then $Q=(1-i)C$ and
$M\subset K=(1-i)M$. Multiplication by $(1-i)^{-1}$ sends $M$
into itself and rotates each nonzero vector by 45°. Iterating is
impossible in the last sector because $M$ has a nonzero point.
This proves (3), including a uniform positive margin by the
initial contradiction argument.

The same proof at $T=Z$ applies on clippings where neither endpoint
ever equals $Z$. The interior probe formulation avoids that
extra condition. The proof still permits strict separation of the
return and the prediction, even after the angular excursion.

## 5. Bringing the shrinking point onto the marked diagonal

Let the incoming and outgoing limiting direction intervals be
$[45,\alpha]$ and $[\beta,360]$, respectively. The endpoint assignments
and connectedness are those of [the outgoing arm proof](outgoing-limit.md).

**If $\alpha<135$ and $\beta>45$, each sufficiently late clipping
contains a configuration with**
$$
 B<Z<C<A,\qquad W_Z=180,\qquad Z\in(A,Q).                        \tag{5}
$$
Here the order symbols refer to parameters in the fixed local cut.
We keep the original marked configuration, including its original
$X$. The point $Z$ is an admissible diagonal mark at (5), possibly
different from $X$. The same conclusion for $\alpha<135$ holds on
clippings reaching $D^-$ without the assumption $\beta>45$.

First $A$ cannot equal $Z$ anywhere on these late pieces. Otherwise
$B,C$ would both be incoming with a 90° separation, impossible on
passing to limits. Thus $W_Z$ is continuous throughout the clipping.
Choose $e>0$ in §§2–3 small enough that $135-e/2>\alpha$.
At a chord hit obtained as the limit of positive targets approaching
zero, the unit vector $u=(A-B)/s$ has a representative angle
$a\in[-135-e/2,e/2]$. This follows from $f=0$ and passes to the limit
because the fixed clipping has a strictly positive minimum side.

From the formulas in §3 the angle of $C$ lies between
$-225-e/2$ and $-45+e/2$, so $C$ is outgoing on late pieces.
The mark $A$ is later, hence also outgoing. Its disk reading about
$Z$ equals $a$. The angle of $Q$ has representative $a-\sigma$,
where $90\le\sigma\le135$. The domain lower bound $-315-o(1)$
excludes subtracting a further 360. Thus $W_Z\le135<180$.
In particular if $B$ is incoming here, its entire incoming portion of
the $BC$ marker interval has signed index zero, by the readings
$W_B=90,W_Z<180$ and the selected-marker sign rule.

To check the order in (5), suppose it never holds. Separate the
clipping into the following two parts.

| Part | Configurations |
|---|---|
| First | $C$ incoming or $C=Z$, together with $B<Z<C$ and $W_Z>180$ |
| Second | $B$ outgoing or $B=Z$, together with $B<Z<C$ and $W_Z<180$ |

These exhaust it under the supposition, since $B<C$ and equality
of the reading in the straddling case puts $Z$ on the open diagonal.
Both parts are relatively open. At $C=Z$ use $W_C=270$ and $B<Z$,
and at $B=Z$ use $W_B=90$ and $C>Z$. The chord hit belongs to the
second part. An encounter $C=D^-$ belongs to the first. If the only
encounters are outgoing, then $\beta>45$ makes $B$ incoming there by
its limiting direction 45°, and [the crosscut calculation](outgoing-limit.md#4-which-side-of-the-domain-contains-the-prediction)
gives $W_Z>180$. This again supplies the first part. Connectedness
proves (5).

### When the original marker itself has to pass through Z

If $\alpha<90$ and the clipping reaches $D^-$, one can force $X=Z$
without changing the prescribed mark. At the incoming encounter
$X<C=D^-$ is incoming. At the chord hit in §3,
$$
 X/s=(t-\ell-i\ell)u .
$$
Since $t>0$ (as $A\ne Z$) and $0<\ell<1$, the parenthesis has angle
in $(-135,0)$. With $e$ chosen so $90-e/2>\alpha$, all possible
angles of $X$ at this hit lie in $(-270-e/2,e/2)$, disjoint modulo
360 from a neighborhood of $[45,\alpha]$. Hence $X$ is outgoing.
Continuity of its parameter on the same connected piece forces
$X=Z$. The original labels give (5) there.

Neither diagonal conclusion places the corner at $Z$. At (5) write
$Z=A+\lambda(Q-A)$ with $0<\lambda<1$. Then
$|Q-Z|=\sqrt2(1-\lambda)s$ is strictly positive. A fourth corner
still requires meeting the boundary at the prediction itself.

## 6. A quantitative bound from four more support directions

For the angles in §4 with probes on the central ray and $|T|/m\to0$,
one can strengthen (3) to
$$
 \liminf \max_{\text{clipping}}(y-x)\ \ge\
 225+\arctan(t_*)=254.067367558\ldots\text{ degrees},
 \qquad 2t_*^3+5t_*^2+2t_*-3=0,\quad t_*>0 .                   \tag{6}
$$
Here all trigonometric arguments are in degrees. The right side is
a lower limit, with no assertion of a fixed margin above it. The same
statement holds at $T=Z$ if neither endpoint hits $Z$.

Use a subsequence approaching the lower limit $w$. By §4 it suffices
to consider $247.5<w<270$. Put $b=270-w$, $a=45-b$ and use the
normalized limit tuples from §4. Write $H_\phi$ for the support of $K$
in direction $\phi$. Then
$$
 -a\le p\le180,\quad45\le y\le270-b,\quad
 -135\le y-p\le90-b .
$$
Again $v=B-A$ lies in direction between $p,y$ on the real interval
whenever the tuple is nonzero. The two useful identities are
$$
 Q=(1-i)C+iA=(1+i)B-iA .
$$

For $\phi=180,225,270$ take a nonzero maximizing $Q$ if the support
is positive. Equation (4) requires $p\ge\phi-180$. Otherwise both
$p$ and $y$ are below $\phi-90$ and strictly above $\phi+45-360$.
The projection of $iA$, with angle $p-90$ when nonzero, is therefore
nonpositive. The first identity gives
$$
 H_{180}\le\sqrt2 H_{225}\le2H_{270}\le2\sqrt2 H_{315}.
$$

For $\phi=315$ a positive maximum cannot come from $p\le0$. In
that case $y\le90-b$ and the second identity has both projections
nonpositive. For $p>0$, (4) requires $y\ge225$, hence $p\ge135+b$.
Both summands of $C=(1-i)A+iB$ lie in the cone $[-90+b,-b]$,
including a possible zero summand. Thus
$C_x\le\cos b\,H_{-b}$ by projecting first on the axis at $-b$
and then onto the horizontal. The projection of $iA$ at 315° is
nonpositive. Since projection of $(1-i)C$ there is $\sqrt2 C_x$,
$$
 H_{180}\le4\cos b\,H_{-b}.                                    \tag{7}
$$

Now take $\phi=-b+\epsilon$ with $0<\epsilon<b$. The branch
$\arg v\ge270-b+\epsilon$ is impossible. The other branch in
(4) gives $p\le45-b+\epsilon$ because $y\ge45$.
Consequently $y\le135-2b+\epsilon$, so the projection of $(1+i)B$
is nonpositive. The other term $-iA$ gives
$|A|\sin(-b+\epsilon-p)$. When positive it has $-a\le p<0$
and $|A|\cos a\le H_{180}$. Letting $\epsilon\downarrow0$ gives
$$
 H_{-b}\le\frac{\sin(a-b)}{\cos a}H_{180}.                      \tag{8}
$$

If $H_{180}=0$, (8) forces $H_{-b}=0$ as well. Points of $K$
have nonnegative real part and lie on or above the line
$y=x\cot b$ in Cartesian coordinates. The allowed directions
of a nonzero $A$ lie in $[180-a,360]$, disjoint from this cone.
Thus all $A=0$, contradicting the rotation argument of §4.
Combining (7) and (8) now gives
$$
 1\le4\cos b\,\sin(a-b)/\cos a
   =\frac{4(t-g)}{1+g^2},\qquad
 t=\tan a,\qquad g=\tan b=\frac{1-t}{1+t}.
$$
Clearing positive denominators gives $2t^3+5t^2+2t-3\ge0$.
The polynomial is strictly increasing for $t\ge0$, proving (6).

### Why the support inequalities alone stop here

The threshold is attained for the relaxed requirements of §§4 and
6 on the limit tuples, namely the slit angles, the linear square
equations and inclusion of $A,C$ in the convex hull of zero and the
predictions. No actual boundary arcs are imposed in this test.

Put $t=t_*$, $g=(1-t)/(1+t)$, $d=t-g=(1+g^2)/4$,
$L=-1+it$, and $P_j=(1-i)^j(1-ig)/4$. The six tuples are specified
by the following pairs, with $B=A+i(A-C)$.

| $A$ | $C$ | $Q$ |
|---|---|---|
| $0$ | $P_j$ for $j=0,1,2$ | $P_{j+1}$ |
| $d$ | $P_3$ | $L$ |
| $L$ | $(1-i)L$ | $t+i$ |
| $d$ | $L$ | $(1-i)L+id$ |

The hull inclusion is exact. The line through $P_1$ and $t+i$
has equation $x=d+gy$ by $4d=1+g^2$. Both $P_0$ and the real
point $d$ lie on the segment. The point $(1-i)L$ is on the
vertical line $x=t-1$ between the segment from $L$ to $t+i$ and
the last prediction. All other required points occur in the hull
list itself.

Assign angle zero to a vanishing $A$ and 45° to a vanishing $B$.
In the first row $B=-iP_j$ has angle $270-\arctan(g)-45j$.
In the third row $B=0$ and the angle of $A$ is
$-180-\arctan(t)$. Both give the asserted maximum
$225+\arctan(t)$ since $\arctan(g)=45-\arctan(t)$.
In the second and last rows $B$ lies in the upper half-plane
with imaginary part larger than its real part, whereas $A=d>0$.
Their angle differences are strictly smaller. A common rescaling
can normalize the maximum middle radius to one. The
[numerical test](../tests/test_chord_sweep.py) checks the formulas
and hull membership independently. These tuples do not supply
a Jordan curve, observer readings, or a continuation from a seed.
The geometric arguments in this note are on paper.

## 7. Excluding incoming exits by placing the outgoing barrier

There is a stronger way to use the order when $\alpha<135$.
The unequal barriers can be chosen so that **no sufficiently late
clipping reaches the incoming barrier**. Thus the outgoing encounter
and its connected angular excursion in [§§4–5 of the outgoing
proof](outgoing-limit.md) are mandatory for this choice. This does
not assert that the middle projection never visits the incoming arm.

Choose $D^-$ first. By the outgoing direction theorem choose a
nonzero outgoing mark $R$ of direction tending to 270° with the
entire arc $ZR$ in the disk of radius $p_-/4$. Next take $D^+$
so close to $Z$ that the whole outgoing arc $ZD^+$ has radius
$o(|R|)$. Choose the low configuration after these choices, with
its apex earlier than $R$, possible by inverse continuity.
These choices satisfy the original clipping requirements.

Suppose the clipping reaches $C=D^-$. At that encounter
$|A|/p_-\to\infty$ and $A$ approaches direction zero. Thus $A$
is outgoing by $\alpha<135$ and lies after $R$. The apex projection
is an interval, so $A=R$ at an intermediate configuration.

However $B<C\le D^+$ there. Each of $B,C$ is incoming, zero,
or has size $o(|R|)$ on the outgoing arm. In the formula
$$
 A=\tfrac12(1-i)B+\tfrac12(1+i)C
$$
the incoming contributions lie, up to vanishing angular errors, in
$[0,\alpha-45]$ and $[90,\alpha+45]$, respectively. A fixed slightly
enlarged interval containing their union has width strictly below
180° and excludes direction 270°. Its closed cone is convex. Thus
even allowing unbounded incoming radii relative to $|R|$, the sum
of the incoming contributions divided by $|R|$ belongs to that
closed cone, and the other terms tend to zero. It cannot converge
to the downward unit vector. This contradicts $A=R$.

For this choice and $\alpha<135$, the surviving case therefore has
a nearest outgoing encounter, a chord through $Z$, and a connected
sweep of middle directions with $|C|/s$ uniformly small on the
angular piece. The chord hit, where $|C|/s\ge1$, is outside that
piece. If $\beta>45$ there is also the diagonal incidence (5).
Strict separation of $Q$ from the curve remains open.

### Review record

The lead developed the chord incidence, the connected sector sweep,
the choice of probes in the open gap and the diagonal passage. The
independent reviewer checked the convex hull inclusion and derived
the two angular estimates and the six limiting tuples. The lead
checked the endpoint inequalities, the projections, and the polynomial
reduction. The degree assignment independently checked the connected sweep,
the order split and the diagonal passage, and supplied the explicit
lower angle estimate at the encounter. The underlying clipping and
angular hypotheses are those of the earlier papers. A complete
independent verification of those hypotheses remains open.
