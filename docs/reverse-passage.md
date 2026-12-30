# Two classified crossings at the shrinking end

December 30, 2026

**Conditional paper result.** Keep the hypotheses of the
[radius transfer](radius-transfer.md). In particular assume the positive
limiting 216° tip with its collar and degree hypotheses, square exclusion,
the common supported carrier seed with no upper shrinking sequence, and
a lower end $Z$ of the distinguished probe with gap $(0,L)$, $L>0$.
Use the original two passages there, with arbitrarily small tops.
Write $Z=0$ in the plane and $z=0$ in the short parameter cut.
All orders below are local boundary orders. The equations are
$$
 C-A=i(B-A),\quad Q=B+C-A,\quad s=|B-C|/\sqrt2 .
$$

In a **single** compact parameter band with $\min s>0$ there are
two compact connected sets of actual triangles.

| Set | Marks on the curve in order | Visits on this set | Missing contact |
|---|---|---|---|
| $R$ | $B<A<C$ | $B=Z$, $A=Z$, $C=Z$ separately | $Q$ |
| $X$ | $B<C<Q$ | $B=Z$, $C=Z$ separately | $A$ |

Throughout both sets $B\le Z\le C$ in parameter order. On $X$ the
distance of **each** of $A,Q$ from $Z$ has a strictly positive minimum.
The missing corner stays on one fixed side of the boundary on each
set if there is no square. Nothing here implies the two sets meet.

## 1. One index for the middle order

Use the [Jordan polygon and phase table](radius-transfer.md#5-which-corner-accounts-for-the-winding).
Keep the axes' endpoints on the two actual passages. Use a homeomorphism
from the square with bottom the approximating carrier arc, top the
approximating probe arc, left $B=Z$ and right $C=Z$. Both vertical
edges run from carrier to probe. Orient the boundary of the square
bottom first from left to right. Thus the windings of $A,Q$ about
$Z$ are respectively $1,0$, independent of how the polygon sits in
the plane of pairs.

For $D=A$ or $Q$, take an orientation preserving Schoenflies chart
with coordinates $t+ir$ of $D$, the first coordinate increasing
on the boundary and the second positive inside. Use the induced
real parameters $b\le0\le c$ of $B,C$, centered at $Z$. Choose
the passages small enough that the whole rectangle of pairs and
both reconstructed corners stay in the chart. This is possible by
continuity before taking the polygon. The chart sends $Z$ to zero.
On $\{r=0\}$ the three orders $t<b$, $b<t<c$, $t>c$ are clopen
because $D$ stays distinct from $B,C$. Denote the middle part by $M_D$.

The polygonal approximations can be taken so close to the compact
original passages that the horizontal edges miss $M_A$ and $Q$ stays
strictly inside on the bottom and strictly outside on the top.
Indeed $A$ is strictly after $C$ on the carrier and strictly before
$B$ on the probe, and the middle locus is closed in the compact
cutoff region. Preserve also the avoidance of $Z$ by $A,Q$ on the
edges and the neighborhoods of their lifts.

For a clopen part of $\{r=0\}$ missing the horizontal edges, let
$m$ be its signed scalar crossing index on the left edge with an
increase of $r$ across zero counted positively. It equals the index
on any vertical fiber by [scalar transport](diagonal-fibers.md#2-a-connected-second-mark).
The index is finitely additive. No simple-crossing assumption is needed.

**Claim.** In these orientations
$$
                  m(M_D)=-\operatorname{wind}_{\partial}(D,Z).
$$
Use the auxiliary map
$$
 p_0=-i(r+it)\overline{(r+i(t-c))}
       =cr+i\big(t(c-t)-r^2\big).
$$
The second factor before conjugation never vanishes on the whole
square, since $D\ne C$. The first factor exchanges the coordinates
of the oriented chart. Hence the boundary winding of $p_0$ is the
negative of that of $D$ about $Z$. Replace $c$ **in the real part
only** by $(1-\lambda)c+\lambda$ for $0\le\lambda\le1$.
At $c=0$ the imaginary part is strictly negative since $D\ne C$.
Elsewhere a boundary zero during this homotopy would require
$r=0$ and $t=0$ or $t=c$, excluded by $D\ne Z,C$ on the edges.

Now $p=r+i(t(c-t)-r^2)$. Its upward ray occurs exactly at
$r=0,\ 0<t<c$. On the horizontal edges these would be middle hits,
and on the right $c=0$. On the left $b=0$, so they are precisely
the middle hits. On this edge the boundary is traversed downward.
A transition from negative to positive real part in upward parameter
order therefore contributes $+1$ to the winding. More generally cut
the argument on this ray and use the integer jump potential on the
left edge. The other three edge corrections telescope. This gives
$\operatorname{wind}_{\partial}p=m(M_D)$ even for intervals of
hits. In particular
$$
                       m(M_A)=-1,\qquad m(M_Q)=0 .                \tag{1}
$$

**Component selection.** Any such clopen class of nonzero mass
contains a compact connected component covering the entire
horizontal parameter interval. Indeed choose a point of the class
such that every clopen neighborhood in the class contains a clopen
piece of nonzero mass. Otherwise a finite cover and disjoint
refinement would give zero total mass. If its component missed a
vertical fiber, a clopen neighborhood would miss that fiber by
compactness and the characterization of components by clopen
neighborhoods. Every clopen subpiece there would have zero mass by
transport. This argument assigns no index to a nonisolated component.

## 2. The reverse component reaches both axes

Apply (1) to $A$. At $B=Z$ the parameter of the apex is positive,
and at $C=Z$ it is negative. The selected component $R$ thus has
all three visits. In the plane they give
$$
\begin{array}{c|cc}
 B=0 & C=(1-i)A & Q=-iA\\
 A=0 & C=iB & Q=(1+i)B\\
 C=0 & B=(1+i)A & Q=iA .
\end{array}
$$
At the middle visit the prediction is a distance $\sqrt2 s$ from
$Z$. The false zero occurs on a component with strictly positive
minimum size even after extending the earlier short-interval result.

Use the [interior readings](angle-observer.md), in degrees, and put
$$
 d=\Theta_A(B)-\Theta_A(C),\quad
 u=\Theta_B(C)-\Theta_B(A),\quad
 v=\Theta_C(A)-\Theta_C(B).
$$
These are constant on $R$ by continuity and fixed residues.
Their sum for order $B<A<C$ is $180$. Indeed for three positively
ordered marks the sum of last-minus-next readings is constant
modulo 360 by reversing the three chords. The space of such triples
on the curve is connected. Evaluate on the original carrier in
order $B,C,A$, where the [known turns](side-observers.md) give
$45+45+90=180$.

At $A=Z$ the earlier and later [sector ranges](diagonal-fibers.md#3-moving-the-interior-sector)
give $d>0$. At $B=Z$ the other two marks are both later, giving
$u>-360$. At $C=Z$ they are both earlier, giving $v>-360$.
Take the chart error less than $L/2$ throughout. The residues
are respectively $270,-45,-45$ modulo 360, so the three lowest
allowed values already sum to 180. Thus
$$
                   (d,u,v)=(270,-45,-45).                        \tag{2}
$$
In particular the 630° alternative at $A=Z$ is impossible without
a restriction on the upper incoming angle.

## 3. Forcing a later boundary prediction

The total $Q$ index on either axis is $-1$ from its two endpoint
signs. By (1) a nonzero contribution lies outside the middle order.
We can locate it more precisely using the actual right-edge readings.

Along the right edge $C=Z$, set $b'=\Theta_Z(B)$ and $p=b'-315$.
Here $Q=(1+i)B/2$, so $p$ is a continuous real argument of $Q$.
On the closed interior and exterior parts of this edge respectively
form the continuous integer readings
$$
 n_+=(\Theta_Z(Q)-p)/360,\qquad
 n_-=(\Psi_Z(Q)-p)/360 .
$$
The [exterior normalization](exterior-clearance.md#3-determine-the-actual-turns-in-the-exterior)
keeps the earlier branch and raises the later branch by 360.
Thus at an earlier boundary hit $n_-=n_+$, and at a later hit
$n_-=n_++1$. The [endpoint table](radius-transfer.md#5-which-corner-accounts-for-the-winding)
gives $n_+=0$ at the carrier end and $n_-=1$ at the probe end.

Take the two potentials $\mathbf1_{n_\pm\ge1}$. Their jump
(exterior minus interior) is one precisely at later hits with
$n_+=0$, and zero elsewhere. This is the indicator on the right
edge of the following clopen class in the full zero set of $r_Q$,
$$
       C<Q,\qquad \Theta_C(B)-\Theta_C(Q)=315.                   \tag{3}
$$
Indeed at $C=Z$ the latter equality means exactly $n_+=0$.
The residue of the turn is fixed on the full zero set. The signed
index on (3) is the initial potential minus the final potential,
$0-1=-1$. Consequently the selection in §1 gives a **single**
component $X$ satisfying (3) across both axes.

For order $B<C<Q$ now use
$$
 d=\Theta_Q(C)-\Theta_Q(B),\quad
 u=\Theta_B(Q)-\Theta_B(C),\quad
 v=\Theta_C(B)-\Theta_C(Q).
$$
Again $d+u+v=180$. At $B=Z$ the marks $C,Q$ are both later,
so $-360<u<360$ and $u=-45$ modulo 360. Hence
$$
             (d,u,v)=(-90,-45,315)\quad\text{or}\quad
                       (-450,315,315).                          \tag{4}
$$
The second requires $\beta\le45$ along a shrinking sequence:
the outgoing reading of $C$ is at least $\beta-360-o(1)$ and
that of $Q$ is at most $o(1)$. At the two axes the relations are
$$
 B=0:\quad C=(1+i)Q,\quad A=iQ,\qquad
 C=0:\quad B=(1-i)Q,\quad A=-iQ.
$$
In particular on the outgoing arm the smaller radius $|Q|=|C|/\sqrt2$
is reached strictly **after** $C$ at the first visit.

## 4. Equal radii and the remaining contact

On $X$ the mark $Q$ stays strictly later than $C\ge Z$.
Under square exclusion $A$ misses the whole curve. Compactness
gives $\min_X|A|>0$ and $\min_X|Q|>0$. The function
$f=(|C|^2-|B|^2)/2$ has opposite strict signs on the two axes.
Thus $X$ contains an equal-radius hit with three boundary corners
and **no** false zero. At every such hit the common squared radius
differs strictly from $s^2$ by the product identity
$g^2+f^2=|A|^2|Q|^2$, where $g=(|B|^2+|C|^2)/2-s^2$.

In fact one continuum preserving equal radii in the polygon meets
**both** $R$ and $X$. Apply [the scalar crossing](diagonal-fibers.md#2-a-connected-second-mark)
to $f$ on the square, using its left and right signs, to get a compact
connected zero set joining bottom to top. Each left-to-right continuum
meets it by [disk separation](alternating-ends.md#3-comparing-the-two-actual-continua-at-the-return).
These intersections can be different pairs. In particular the visit
to $R$ need not be the visit $A=Z$. The approximating top and bottom
are only parameter arcs.

The two left-to-right continua can run parallel. If they intersect,
both reconstructed corners lie on the curve and the result is a
positive-size square. The same follows if the missing corner on
either changes sides. The argument has not forced this. Nor has it
transferred opposite radius signs while preserving a third contact
and avoiding the false zero throughout. No common positive lower
bound across shrinking bands follows.

## Verification and review

[Lean source](../SquarePeg/ReversePassage.lean) computes the marked
mass from four-edge circulation under the ray conditions, extracts a
component across the fibers from a selected index, handles the
complementary class, the third visit, the integer turns, and the
calibrated potential implication. The [exact tests](../tests/test_double_projection.py)
check the complex product, threshold and turn arithmetic. The Jordan
chart, transport of geometric readings, polygon construction and
their application to the curve remain paper arguments.

The lead and geometry reviewer independently derived the reverse
continuation by slice degrees. The topology reviewer checked its
three turns and supplied the middle-order cancellation for $Q$.
The geometry reviewer checked that cancellation and isolated (3).
The lead unified both index computations with the moving segment
in §1 and implemented the certificates. The fixed-observer review
checked the limits of the equal-radius argument. A through component
need not account for a signed difference contributed by a component
returning to just one edge. Other side comparisons and proposed
transport of additional model classes are not used. The ten research
roles were combined into four assignments. A separate reconstruction
of the original collar proofs and a complete formal Jordan application
did not run.
