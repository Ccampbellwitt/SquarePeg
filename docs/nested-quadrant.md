# One curve with separated returns of positive local degree

December 30, 2026

The [quadrant conclusion](return-sector.md) permits strict separation at
infinitely many scales. This persists with actual square equations, the
prescribed winding labels, and positive **local** joint degree throughout
each closed quadrant. The example has a maximum on the retreating
boundary arc and a different middle mark. It does not supply the
maximizing middle mark on the original connected family. It gives no
counterexample to the Square Peg conjecture.

## 1. One block in local coordinates

Use $L\ge2^{16}$, $M=L^2$ and $l=-M+L$. All complex coordinates
in this section are local. For $0\le\theta\le\pi/2$ put
$$
 u=e^{i\theta},\quad O=0,\quad W=u,\quad Q=2u,\quad C=-16+i,
 \quad A=C-i(Q-C),\quad B=A+Q-C,\quad X=(A+Q)/2.
$$
Thus $C-A=i(B-A)$ and $X$ is the midpoint of $AQ$.
Extend just the three arcs $B,X,A$ by one degree at each end.
Use subscripts $-,+$ for the endpoints at $-1°,91°$. Use this
oriented arc with straight segments between entries except where
indicated.

| Portion | Successive points |
|---|---|
| Entry and first mark | $(l,-24)$, $(2,-24)$, $B_-$, trace $B$ to $B_+$ |
| Diagonal and middle mark | $X_-$, trace $X$ to $X_+$, $(-15,-1)$, $C$, $(-17,3)$ |
| Apex | $A_-$, trace $A$ to $A_+$ |
| Out to the maximum | $(-13,-20)$, $(-20,-20)$, $(-20,4)$, $(-2,4)$, $O$ |
| Retreat | $(-1,6)$, $(-24,6)$, $(l,0)$, $(l,8)$ |
| Return and exit | $(-1/10,8)$, $(-1/10,1)$, $(0,1)$, trace $W$ **backwards** to $(1,0)$, $(1,-1)$, $(4,-1)$, $(4,11)$ |

In fact
$$
 A=-17-15i-2iu,\quad B=-1-16i+(2-2i)u,\quad
 X=(-17-15i)/2+(1-i)u .
$$
The heights of $B,X$ increase strictly and their height intervals are
disjoint, with the join between them. The segment leaving $X_+$ goes
left and up. The line through $C$ continues to $(-17,3)$, from which
the descent has $x\le-17$. The first degree of the $A$ arc is below
the end of this descent, and the rest has $x\ge-17$. The coordinate
$x+0.3y$ increases strictly along $A$ and the next segment. They stay
below the $X$ arc and to the left of the $B$ arc and its join to $X$.
The route back above these portions stays outside them. The segment
from $O$ to $(-1,6)$ passes $x=-1/10$ at height $3/5<1$. These bounds
and the listed levels give simplicity.

## 2. Joining the blocks on one Jordan curve

For integers $j\ge16$ set
$$
 L_j=2^j,\quad M_j=L_j^2,\quad m_{16}=1,\quad
 m_{j+1}=m_j/(8L_j),\quad r_j=m_j/M_j .
$$
Place block $j$ by $z\mapsto m_j+r_jz$. Temporarily omit the
subscripts. The block has $x$ range $[m/L,m+4r]$ and $|y|\le24r$.
Join each smaller block's exit to the next larger block's entry by
a straight segment. The $x$ ranges are disjoint and each join occupies
the intervening gap. Diameters and distances to the origin tend to zero.
Adjoin $Z=0$ to obtain a simple outgoing arc, for instance by giving
successive blocks and joins consecutive parameter intervals of lengths
proportional to $2^{-j}$.

Go from the largest exit straight to $(2,0)$, then on the radius-two
circle counterclockwise to angle $\pi/4$. Return to $Z$ by
$$
 2e^{-t}\exp\!\left(i\left[\pi/4+
 (7\pi/4-1/(1+t))\sin^2 t\right]\right),\qquad t\ge0 .
$$
This arc is injective by radius. On block $j$ and the join immediately
preceding it, $|y|/x\le24/L_j$ and $x\ge m_j/(8L_j)$. At a matching
radius one has
$$
 1+t\le1+\log(16L_j/m_j)\le(j+2)^2,
 \qquad 24(j+2)^2<2^j .
$$
The last inequality holds at 16 and persists by induction. Hence the
absolute outgoing angle in radians, taken near zero, is less than
$1/(1+t)$. This separates the arms even near a full turn. The final
straight link has angle between zero and $\pi/4$ and lies to the right
of all blocks. The outer circular arc shows the orientation is positive.
The limiting directions of the incoming arc fill $[45°,360°]$ by
continuity between successive extrema of $\sin^2 t$. The outgoing
directions tend to zero. The limiting gap has width exactly 45°.

The horizontal segment from $Q$ to $(4,\operatorname{Im}Q)$ in
local coordinates has no earlier boundary hit, by the table and
the separation of the arms. It approaches the upward exit from its
left. Hence $Q$ is strictly interior. In fact the quarter annulus
$1<|z|\le2$, $0\le\arg z\le\pi/2$ lies in the interior by the same
argument. The marks are ordered $B<X<C<A$ in the local cut. The
connected pairing has distances $r$ and $2r$ from the placed $O$,
with side at least $16r$. The maximum prediction radius from $Z$
is $m+2r$. The relative gain above $m$ tends to zero.

## 3. A genuine retreat and a nearest point

Take $D^+=(-M+2L,8)$ on the long returning horizontal segment.
In global coordinates this is $(2Lr,8r)$, of magnitude $o(m)$.
The arc $C\to D^+$ lies in the disk of radius $m$ about $Z$,
with equality only at the placed $O$. Indeed the disk condition is
$2M x+x^2+y^2\le0$ in local coordinates. For $-M\le x\le-1$
and $|y|\le24$ it holds strictly. Use convexity on the two segments
incident to $O$. Thus $W$ follows $D^+$, outside this disk.

The center $Y=(2Lr,2Lr\tan 10°)$ has unique nearest mark $D^+$.
The open ball down to the foot lies above $y=8r$ in global coordinates
and has horizontal half-width below $Lr/2$. In this slab the block
has no point above that level. Other blocks and joins miss the slab.
For the incoming arm the angular separation from $Y$ is at least
10°, giving distance at least $2Lr\tan10°$ even on a whole ray.
The distant closing portions are clear as well.

## 4. Checking the sheets

Use the [disk readings](angle-observer.md) in degrees. The windings
of $BC,CA,AB$ closed by return chords at the respective opposite marks
are $(0,0,0)$ and at $Q$ are $(0,0,1)$. It suffices to check the first
angle, since the observers stay off the loops by simplicity, interiority
and the square equations. At $\theta=0$ the $BC$ loop lies in
$-19<x+y<-10$, missing $A,Q$ with zero winding. The $CA$ loop
lies in $x\le-16$, missing $B,Q$ with zero winding. The triangle
$ABC$ misses $Q$ with zero winding. The three closed arcs sum to the
whole boundary minus that triangle, giving the claim at $Q$.

For the $AB$ loop at $C$, take $C'=C+\epsilon(2+i)$ for small
positive $\epsilon$. This point is on the right of the directed
boundary tangent $(-1,2)$ at $C$, hence exterior. It lies above
the $BC$ loop and triangle, and strictly right of the $CA$ loop.
All these indices vanish. The same sum now gives zero for the $AB$
loop at $C'$ and hence at $C$ by continuity.

At $\theta=0$ go from $A$ along the boundary to $(4,0)$ and then
horizontally to $Q$. The changes of argument about $B,C,X$ are
respectively $-90,-270,-180$. Indeed about $B$ the path misses the
positive horizontal ray. About $C$ and $X$ it crosses the leftward
ray upwards on $x=-20$ once. The retreat has one additional downward
and one upward crossing for $C$, which cancel. The endpoint angle
differences on the principal branch are $-90,90,180$ respectively.
Thus
$$
 W_B=90,\qquad W_C=270,\qquad W_X=180 .
$$
Their residues are fixed by the square and the diagonal. Continuity
preserves the sheets. The two-observer identity gives $U_A=315$
and the $BC$ winding at $A$ gives $V_A=405$.

At the first angle go from $O$ along the retreat to $W_1=i$ (here
the subscript indicates the end of the unextended quadrant), then
radially to $2i$ and clockwise along the prediction arc to $2$.
About $W=1$ the change is $-180$ by the upper half-plane.
By continuity and collinearity,
$\Theta_W(O)-\Theta_W(Q)=180$ on the entire return.
This is the fixed-observer pairing. Replacing $O$ by $C$ changes
that equation.

## 5. Positive local joint degree including both endpoints

Use increasing radian parameters $b,x$ separately on the $B,X$
arcs and displacement $c$ in direction $(-1,2)$ through $C$.
Take $d=|Q-C|$ at the root and the residuals $(F,s-d,H)$ of
[the joint comparison](joint-degree.md) in local length units.
The coordinate order is $(b,c,x)$. Near $A$ the signed distance
has inward unit normal $iu$, since $A'=2u$. Varying $b$ at fixed
$C$ traces the apex arc itself. Varying $c$ at fixed $B$ moves
the predicted apex by $(1+i)(-1+2i)/2=(-3+i)/2$ per unit.
Consequently with $T=32\sin\theta+2\cos\theta$,
$$
 F_b=0,\quad F_c=(\cos\theta+3\sin\theta)/2,\quad
 s_b=-T/s,\quad
 H_x=\det((1+i)(16-i+2u),(1+i)u)=T .
$$
Here $s^2=261+64\cos\theta-4\sin\theta$. The Jacobian determinant is
$$
 -F_c s_b H_x=\frac{(\cos\theta+3\sin\theta)T^2}{2s}>0.
$$
The one-degree extensions make both endpoints ordinary smooth roots.
Similarity changes the scales by positive factors. Each of these
individual roots is isolated on its own side slice and has joint
degree $+1$.

**Limit of the example.** The middle projection of each displayed
family is the singleton $C$, so $O$ is absent from it. The table does
not give the starred configuration at $O$, the low witness, or a
continuation from a common seed. Positivity of isolated roots at
all these scales cannot replace those requirements. The
[computational checks](../tests/test_nested_quadrant.py) sample the
geometry and signs. The assertions about the infinite curve use the
estimates above.
