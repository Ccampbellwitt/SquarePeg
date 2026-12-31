# A boundary point approaches the exterior prediction relative to the side

December 30, 2026

**Conditional paper theorem.** Use the [distinguished exterior probe](exterior-probe.md)
at a lower shrinking end $Z$ with a limiting gap of 45°. Assume the
no-square hypothesis there and the 216° starting construction. Rotate
the gap to $(0,45)$ with $Z=0$. There are compact connected positive-side
pieces of this probe and a connected lift over each piece with boundary
marks ordered
$$
 R<A<B<C,\qquad C-A=i(B-A),\qquad Q=B+C-A,\qquad s=|B-A|>0 ,
$$
$$
 R=B+u(Q-B),\qquad 0<u<1 .
$$
Here $Q$ is exterior. At nearest $A$ witnesses on sufficiently late
pieces, with the angular margins tending to zero,
$$
 \frac As\longrightarrow 0,\quad
 \frac Bs\longrightarrow 1,\quad
 \frac Cs\longrightarrow i,\quad
 \frac Qs\longrightarrow 1+i,\qquad
 \boxed{\frac{|R-Q|}{s}=1-u\longrightarrow0}.                \tag{1}
$$
The nearest $A$ witnesses can be taken on either arm that the apex
projection covers from the low end. The result needs at least one
such arm, proved below. The probe is tied to the original carrier by
the degree argument. It is a different family of triangles.
Equation (1) gives no fixed positive lower bound on $s$.

## 1. Exterior winding labels of the distinguished cluster

Use the opposite windings $n=(-1,1,0)$ in the order $BC,CA,AB$.
At the exterior $Q$ the windings of the same three arc loops
are all zero. We detail this extra qualification, since exteriority
alone would not determine the windings.

In the 216° model let $\vartheta$ be the ordinary lifted angle about
the starting tip and $T=\vartheta+360\log_2 r$. The outgoing and
incoming edges have phases 0 and 216. For an exterior model prediction
choose $216<T_Q<360$. On the closed model sector the direction of
$P'-Q$ admits a real lift, for a variable point $P'$ there. Above
radius $|Q|$ use reference $\vartheta(P')$, with correction
$\operatorname{Arg}(1-Q/P')$. Below it use reference
$\vartheta(Q)-180$ with correction $\operatorname{Arg}(1-P'/Q)$.
Both corrections are strictly between $-90$ and 90. The formulas
agree at equal radius by continuity because the angle of $P'$ there
lies strictly between $\vartheta(Q)-360$ and $\vartheta(Q)$.
The inner formula extends to the tip.

For each directed pair $BC,CA,AB$, subtract the respective direct
turn $-90,45,45$ from the difference of endpoint references.
[The integer interval check](../tests/test_double_projection.py)
puts all these results strictly between $-180$ and 180 for all five
exterior probe roots. The two endpoint corrections change a result by
less than 180, and the corrected result is a multiple of 360. It
is therefore zero.

For a limiting tip, normalize in the [initial collar](double-projection.md#4-what-a-persistent-small-end-looks-like).
The normalized exterior prediction stays strictly outside a slightly
widened closed model sector at its radius by the strict phase margin.
The same two lift formulas apply to the short boundary arcs inside
that widened sector, including passage through the tip. The two local
arcs $AB,BC$ for the distinguished cluster shrink into this chart,
and all reference and radius comparisons persist by the strict
margins and continuity. The remaining winding follows by summing
the three loops, since the chord triangle misses $Q$ and has index
zero there. These integers persist on the selected continuation
because the boundary and the chord edges avoid the exterior corner.

## 2. Obtaining the three nearest witnesses

Use the trapping argument in [the exterior probe proof](exterior-probe.md#5-an-upper-probe-cannot-return-at-a-positive-gap)
with the 405° observer $B$. Work first with fixed sufficiently small
top side and arbitrarily low points tending to $Z$ on the same
selected union. The compact crossings have local order $A<B<C$.
No side-zero triangle is used to connect them. We use the
[nearest marks on the two arms](nearest-winding.md#2-placing-an-interior-center-for-the-swept-arm)
and the [moving sector estimates](diagonal-fibers.md#3-moving-the-interior-sector).

Each projection passes a nearest witness, possibly at different
configurations. Here are the necessary noncollapse arguments. If a
mark's maximum distance from $Z$ tends to zero on a subsequence, order
and the fixed side at the top give the following contradictions.

* If $A$ shrinks uniformly, $C$ covers a fixed initial interval on
  the outgoing arm. Choose $C$ there at its first outgoing hit of
  a small fixed radius. In a limit with $A=Z$, the point $B$ is
  strictly between $Z$ and $C$ in order and has the same radius
  as $C$, impossible.
* If $C$ shrinks uniformly, take an incoming $A$ covered by its
  projection, at a first hit of a small fixed radius going out from
  $Z$ on the incoming arm. In the limit $C=Z$ we have
  $B=(1+i)A$ strictly between $A$ and $Z$ in order, again impossible.
* If $B$ shrinks uniformly, $C$ covers a fixed outgoing interval.
  Choose $C$ there sufficiently near $Z$ with $\Theta_Z(C)$ close
  to zero, using the outgoing gap edge. At the positive-side limit
  $B=Z$ the interior reading $\Theta_Z(A)-\Theta_Z(C)=405$
  contradicts the upper bound $360+e$ for the earlier $A$.

The indicated limits are taken with a fixed nonzero endpoint, so
the length equations keep all three marks distinct. The interval
claims use continuity of the inverse boundary parametrization and
connectedness of each projection from the low point to the top.
After taking a subsequence we can therefore prescribe a fixed
sufficiently near nearest mark in each projection on one arm.
Choose those marks first and then take the low configuration
arbitrarily close to $Z$. Repeat with decreasing margins and tops.

## 3. Determine the actual turns in the exterior

Take a small closed disk chart on the exterior side of the Jordan
curve at $Z$, including a boundary interval and avoiding infinity.
One can obtain it by a local Schoenflies chart. Take the trapping
neighborhood small enough to include all required marks and predictions
in the relative interior of this chart, apart from its Jordan boundary.
For a boundary observer $P'$ denote the exterior argument by
$\Psi_{P'}$. It is a lift on the chart punctured at $P'$. Differences
are continuous by the same disk-path construction as for
[the interior readings](angle-observer.md).

At a nearest observer all the local exterior readings, including
both boundary branches, can be taken in $(45-e,360+e)$ since the
complementary closed subsector is interior up to a uniform radius.
In particular their differences have absolute value below 360.
For two marks on the same side of an observer in parameter, the
exterior and interior differences agree by walking along that part
of the boundary. For earlier minus later, the exterior difference
is the interior one minus 360. This follows at a nearest witness
from the two sector ranges, with the earlier representative unchanged
and the later one raised by 360. It persists by continuity on the
space of locally ordered triples.

Put
$$
 U=\Psi_A(B)-\Psi_A(Q),\qquad V=\Psi_B(A)-\Psi_B(Q),\qquad
 W=\Psi_C(A)-\Psi_C(Q).
$$
The interior turns from $n$ are $270,405,45$ at $A,B,C$ for the
differences $B-C,A-C,B-A$ in readings, respectively. The exterior
ones are thus $270,45,45$. For three locally positively ordered
points the cyclic sum of the three turns (last minus next, cyclically)
is $-180$ by subtracting 360 at the middle observer from the
interior identity with sum 180.

For the arc $AB$, subtract the reading at $B$ from that at $A$
using the other endpoint as first argument and a common exterior
point as second argument. Subtract also the turn of the arc about
that exterior point. The result is constant, being continuous and
180 modulo 360. Letting the point tend to $C$ gives
$270-45-45=180$. For $BC$ let it tend to $A$, giving
$-45-45-(-270)=180$. At $Q$ the two arc turns are $45,-90$ by §1.
Consequently
$$
 U-V=225,\qquad (V-45)-(W+45)=90,\qquad V-W=180 .
$$
Since $U=-45+360j$ for one integer on the connected piece, the
nearest $A$ bound $U<360$ and nearest $C$ bound $W>-360$
give exactly
$$
 U=315,\qquad V=90,\qquad W=-90 .                            \tag{2}
$$

## 4. Normalize at a nearest A

At a nearest $A$ take $b=\Psi_A(B)$ and $q=\Psi_A(Q)$ on the
exterior branch. By (2),
$$
 360-e<b<360+e,\qquad 45-e<q<45+e .
$$
Thus $(B-A)/s\to1$ and $(C-A)/s\to i$. We claim $|A|/s\to0$.
If $s=o(|A|)$ on a subsequence, the nearest interior disk has
radius comparable to $|A|$. At an outgoing witness its inward
normal tends to 90°, so it contains $C$. At an incoming one the
normal tends to $-45$°, so it contains $B$. Both are impossible.
If $|A|/s$ tends to a finite positive value on the outgoing arm,
$A/s\to(p,0)$ with $p>0$ and $Q/s\to(p+1,1)$, strictly inside
the limiting interior gap. On the incoming arm $A/s\to(p,p)$
with $p>0$ and $B/s\to(p+1,p)$, likewise impossible.
This proves the position limits in (1) before selecting $R$.

## 5. Transport the earlier mark from the low end

Move a boundary observer $P'$ backwards from $A$ towards a fixed
earlier point of the chart. The continuous difference
$\Psi_{P'}(B)-\Psi_{P'}(Q)$ starts at 315 and ends close to zero
uniformly on sufficiently small pieces. Lift level 180 by the
[connected scalar lift](../SquarePeg/DiagonalFibers.lean). The
compact connected lift projects onto the whole original piece and
satisfies
$$
 R<A<B<C,\quad \Psi_R(B)-\Psi_R(Q)=180,\quad R=B+u(Q-B),
 \qquad 0<u<1 .
$$
No continuous choice of an individual root is required.

This lift also contains a nearest $R$ witness. Indeed at a prescribed
nearest $A$ of §2, $|R-A|=s\sqrt{1+u^2}\ge s$, and §4 gives
$s>2|A|$ for late choices. Thus $|R|>|A|$. At the low point the
whole segment $BQ$ is arbitrarily close to $Z$. To make the order
of choices explicit, use a sequence of shrinking charts and tops
and, at each top, the subsequence of crossings with the three fixed
witnesses of §2. Prescribe an additional nearest mark on each arm
so near $Z$ that the parameter arc between them has radius below
the fixed $|A|$ at that witness. Take the low point still closer
so that all possible low $R$ are between the two marks. The
$R$ projection must meet one of them. The bound $s>2|A|$ is
uniform for these choices by the subsequence argument of §4.

At the nearest $B$ witness $R,Q$ are on the same ray, hence
$\Psi_B(R)=\Psi_B(Q)$ by the exterior sector width. This persists
on the lift. Put
$$
 h=\Psi_A(R)-\Psi_A(B),\qquad w=\Psi_R(A)-\Psi_R(Q),\qquad
 \theta=\arctan u\in(0,45).
$$
The exterior triple $R,A,B$ gives
$$
 (180-w)+h+90=-180,\qquad w=450+h.
$$
Geometry gives $h=\theta+360k$ with constant integer $k$.
The nearest $R$ witness gives $w<360$, excluding $k\ge0$.
The nearest $A$ witness gives $h>-360$, excluding $k\le-2$.
Consequently
$$
 h=\theta-360,\qquad w=90+\theta .
$$
At every nearest $A$ under consideration, $\Psi_A(R)>45-e$
and $\Psi_A(B)<360+e$, hence
$$
 45-2e<\theta<45,\qquad
 0<\frac{|R-Q|}{s}=1-u<1-\tan(45-2e).
$$
This proves (1). The whole-turn choice is essential. Congruences
alone would allow the earlier mark to stay near $B$.

## 6. A quantitative test on the actual boundary

In physical coordinates write $A=(p,v)$ and $B-A=(x,y)$. Put
$d_B=\max(0,B_y)$ and $d_R=\max(0,R_x-R_y)$. Near the limits in
(1) these are penetrations into the gap from its two edges. Since
$R=(p+x-uy,v+y+ux)$,
$$
 p+uv+(1-u)x\le d_R+(1+u)d_B .                              \tag{3}
$$
In particular $p+uv\ge |A|/2$ and $x\ge s/2$ on late pieces,
so
$$
 |A|+|R-Q|\le 2d_R+4d_B .
$$
The two depths are measured on this same connected lift. Neither
depth has to vanish at a fixed scale.

[Lean source](../SquarePeg/DoubleProjection.lean) treats the
angle choices, clearance identity and depth inequality given the
lift inputs. The construction of both continuations, the physical
degree comparison, the geometric turns and the limiting argument
are paper deductions.

## 7. What would give a positive side

In the coordinates used here the two families have the following
limits at their respective nearest witnesses, dividing each by its
own side.

| Family | Origin corner | Horizontal corner | Vertical corner | Opposite corner |
|---|---|---|---|---|
| [Original](outgoing-limit.md) | $C$ | $A$ | interior $Q$ | $B$ |
| Exterior probe | $A$ | $B$ | $C$ | exterior $Q$ approached by $R$ |

This table identifies limiting positions only. In particular the
two predictions correspond to different corners. If the two
ordered side pairs $(C,A)$ and $(A,B)$ agree at positive side,
the third point of the probe is exactly the carrier prediction.
Even convergence of such pairs to the same pair separated from
the diagonal suffices by compactness. Neither that coincidence
nor $E_Y\to0$ on a fixed interval of the original family follows
from the two separate normalizations.
