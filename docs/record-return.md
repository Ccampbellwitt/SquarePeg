# Two visits to the same boundary observer

December 30, 2026

**Conditional contact test, on paper.** Consider a proposed contact-free
return of the [original marked component](side-passage.md) at a 45°
gap. Set $Z=0$, put the gap at $(0,45)$ and write the incoming limiting
directions as $[45,\alpha]$ in degrees. If $\alpha<360$, then at
**every sufficiently near outgoing observer** $R\ne Z$ the earlier
local boundary arc must have the following properties as seen from $R$.

* One ordered pair of marks at equal distances from $R$ increases
  the lifted angle by exactly 90°. Another such pair decreases it
  by more than 90°.
* A sum of absolute angle changes at **at most five** earlier
  marks in order exceeds **270°**. The marks exclude $R$. One
  can prescribe any sufficiently small fixed local neighborhood,
  then take $R$ sufficiently near $Z$.
* On the same compact positive-side family, $R$ occurs as the apex
  $A$ and, at another configuration, as the second diagonal mark
  $Y$. In the latter configuration there is a further boundary point
  $T$ after $A$ with $R,C,T$ on one line in that spatial order.

The same conclusions hold for $\alpha=360$ on outgoing intervals swept by both
marks, for instance between the low marks and an outgoing
barrier reached as $C$ in §1. Even without an outgoing exit or a restriction
on $\alpha$, the second visit and a bound **strictly above 180°**
are forced at every sufficiently near outgoing observer.

A failure of any of these necessary conditions at arbitrarily small
observers on the specified arm excludes that return. Section 4 gives
a criterion using non-strict bounds on a fixed positive scale.
The proof does not show that every Jordan arm meets the criterion.

## 1. Retain the second mark before clipping

Use the [connected second mark](diagonal-fibers.md#2-a-connected-second-mark)
on the original trapped crossings, restricting the observer to the
arc from $A$ to the fixed supporting cut as in [§5 of that proof](diagonal-fibers.md#5-the-surviving-order-and-the-turns-at-c).
This puts $Y$ locally after $A$. Keep this lift while forming the
other covering lifts, then do the [unequal barrier clipping](interior-excursion.md#3-two-barriers-at-different-radii).
The order and equations are
$$
 B<X<C<A<Y,\qquad C-A=i(B-A),\qquad Q=B+C-A,\qquad s=|B-A|>0,
$$
$$
 X=A+\ell(Q-A),\qquad Y=A+\mu(Q-A),\qquad 0<\ell<\mu<1,
 \qquad \eta=\arctan\frac{\mu}{1-\mu}.
$$
Here $Q$ is in the open Jordan domain. Write $\Theta_R$ for the
[disk argument](angle-observer.md) and put
$V_R=\Theta_R(C)-\Theta_R(Q)$, $W_R=\Theta_R(A)-\Theta_R(Q)$ and
$G_R=\Theta_C(R)-\Theta_C(Q)$ when defined.

We can impose the following exact readings simultaneously, including
if the incoming barrier is the only exit. Put $p=135-\eta\in(45,135)$.
$$
 \Theta_A(Y)=\Theta_A(Q),\qquad W_Y=180,\qquad
 \Theta_C(Y)-\Theta_C(A)=\eta-360,\qquad G_Y=\eta-90,
$$
$$
 V_Y=45+\eta,\qquad
 \Theta_Y(B)-\Theta_Y(A)=\Theta_Y(A)-\Theta_Y(C)=p,\qquad
 \Theta_Y(X)=\Theta_Y(A).                                    \tag{1}
$$

Indeed, after fixing the two barriers $D^-,D^+$ with radii $p_-,p_+$,
choose further nearest marks on both arms so the entire intervening
arc through zero lies inside radius $p_+/4$ and strictly between the
barriers. Choose the low point with all five actual marks strictly
inside this shorter parameter interval. This is possible for $Y$
since it lies on $AQ$. At an encounter $C=D^\pm$ the [nearest equality
estimate](turning-sectors.md) gives
$$
 p_+=o(s),\quad A/s\to1,\quad B/s\to1+i,\quad Q/s\to i.
$$
Thus $|A|,|B|,|Y|$ exceed $p_+/4$, since the segment from $1$ to
$i$ misses zero. Each projection attains a nearest mark, possibly on
different arms, by the interval property. The exit supplies a nearest $C$.

Apply the [moving sector bounds and transported readings](diagonal-fibers.md)
with sufficiently small margins. At a nearest $A$, the earlier $X$ and
later $Y$ are on the same ray, so their lifted difference is exactly
360. The known difference for $X,Q$ is 360. At a nearest $Y$ both $A,X$
are earlier on the same ray and have equal readings, while the second
mark test gives $\Theta_Y(X)-\Theta_Y(Q)=180$. At a nearest $C$, the
earlier $X$ has reading $\Theta_C(A)+\arctan(\ell/(1-\ell))$.
The later $Y$ reads strictly below $X$ and within 360 of the later
$A$. This selects $\eta-360$.

At a nearest $B$ both $A,Y$ are later. The residue of
$\Theta_B(Y)-\Theta_B(A)$ is $-\eta$. By $W_B=90$ and the domain
lower bound, $\Theta_B(A)>-225-e$ for the small sector margin $e$.
Adding a turn to $-\eta$ would put $Y$ above the later range.
Subtracting a turn is impossible since this range has width below
360. Thus the difference is exactly $-\eta$.

All choices persist on the connected lift by the fixed residues,
with the varying angles subtracted where appropriate. Now $W_C=270$
gives $G_Y$. The positive triples $C,A,Y$ and $A,Y,B$ give respectively
$$
 (\eta-360)+405+(180-V_Y)=180,\qquad
 315+\Theta_Y(A)-\Theta_Y(B)-\eta=180,
$$
proving (1).

## 2. Every point of the returning arc is a second diagonal mark

This conclusion applies to the [return quadrant](return-sector.md)
with unrestricted incoming directions. The fan of observers there can
be taken **between $A$ and $Y$**. In the [moving-level proof](interior-excursion.md#2-a-whole-interval-of-directions-on-one-boundary-arc)
use that very arc in place of the arc to the remote cut. For any
continuous level $u$ in a closed subinterval of $(0,270)$ the test
$\min(V-180,G-u)$ starts positive and ends negative by (1). The two
terms cannot vanish together. At the nearest $C$ witness all hits of
$V=180$ on this arc have $G=0$ by the [nearest witness calculation](fold-transport.md#1-a-boundary-point-on-the-opposite-ray).
Thus the connected lift of zeros covering the clipping uses only
$V>180$ and the chosen $G$ level. The same compact graph test gives
the entire closed fan interval on one arc.

Put $m=\max |C|$ on the clipping. At a maximizing configuration the
outward arc $J$ constructed by the return quadrant proof now satisfies
$$
 D^+<J<Y_*,\qquad |W|>m\quad(W\in J).
$$
Indeed $J$ is after $A_*$, and the intervening arc from $C_*$ to $D^+$
stays in the support disk. The low $Y$ precedes $D^+$. Parametrize
$J$ by $W(t)$ in boundary order. The difference of the boundary
parameters of $Y(k)$ and $W(t)$ has strict opposite signs at the low
and maximizing configurations, uniformly in $t$. The [crossing lemma](interior-excursion.md#4-a-return-with-a-connected-family-of-near-contacts)
gives **one compact connected set of pairs** covering $J$ with
$$
 Y(k)=W,\qquad W\in(X(k),Q(k)),\qquad V_W(k)=45+\eta(k)<135 .
$$
In particular $\max |Y|>m$. At the maximizing configuration the same
observers have $V_W>180$. This pairing and the radial pairing
$W\in(C_*,Q(k'))$ need not use the same configuration.

## 3. The earlier arc at an arbitrary outgoing observer

Fix sufficiently late barriers, and consider an arbitrary compact
outgoing interval strictly between $Z$ and $D^+$. Choose the low
configuration after fixing this interval so its $A,Y$ precede the
whole interval. Section 2 gives a $Y$ beyond $D^+$ even if the only
exit is incoming. Thus the $Y$ projection covers the interval. The
$A$ projection does too if there is an outgoing exit. If $\alpha<360$
and the exit is incoming, $A/s\to1$ places $A$ on the outgoing arm
since the incoming limiting directions omit zero. Also
$|A|/p_-\to\infty$ at this exit, so $A$ is beyond the arc $ZD^+$
of radius at most $p_-/2$. Again we have both projections. The
nearest estimates are uniform for late choices by the shrinking
upper bound on the side. One can fix the barriers first and take
the low configuration as late as needed for each interval.

Write $F_R$ for the continuous lift of the direction from $R$ along
the earlier local arc. This agrees with $\Theta_R$ on that arc up
to an additive constant. At the configuration with $Y=R$, let
$t=|A-R|>0$ and $r=|Q-R|>0$. Then
$$
 \mu=\frac{t}{t+r},\qquad p=45+\arctan(r/t),\qquad
 |B-R|=|C-R|.
$$
The last equality holds because $AQ$ bisects $BC$ perpendicularly.
By (1), in parameter order,
$$
 F_R(B)=F_R(A)+p,\quad F_R(X)=F_R(A),\quad F_R(C)=F_R(A)-p.
                                                                  \tag{2}
$$
The argument about **$C$** along $A\to Y$ drops by
$360-\eta>270$. On that arc take the scalar test
$$
 h(T)=\Theta_C(T)-\Theta_C(Y)-180.
$$
Its endpoint values are $180-\eta>0$ and $-180$. Use the
[connected scalar lift](diagonal-fibers.md#2-a-connected-second-mark)
over the whole clipping. At every zero $Y,C,T$ are collinear with
$C$ strictly between the other two. Thus
$\Theta_Y(T)-\Theta_Y(C)$ is a multiple of 360. At the nearest
$Y$ witness in §1, both $T,C$ are earlier so the sector bound
forces this multiple to be zero. The lift is connected and covers
that witness, so we can use $F_R(T)=F_R(C)$ at **every** $Y=R$.
The positive triple $C,T,Y$ also gives
$\Theta_T(C)-\Theta_T(Y)=360$. Collinearity alone would only
have supplied a congruence.

Let $L_R$ be the supremum of sums of absolute successive changes
of $F_R$ on lists of at most five earlier marks in parameter order.
The test still uses only five marks for arcs of infinite total
variation. Subtract $F_R(C)$ and denote the result by $f$.
The four marks $B,C,A,T$ give the values $2p,0,p,0$. Hence
$$
 L_R\ge 4p=180+4\arctan(r/t).                                 \tag{3}
$$
When the apex also visits $R$, call its earlier equal-radius
pair $U<V$ in parameter order. We have $f(V)-f(U)=405-315=90$.
We can choose at most five marks out of the six with
$$
 L_R\ge\max(4p,180+2p)\ge270+2\arctan(r/t).                    \tag{4}
$$
In fact (3) supplies the first term. For the second write $u=f(U)$
and $v=f(V)=u+90$. The comparisons below are in parameter order.
Repeated endpoints of equal value can be omitted.

* If $B\le U<V\le T$, use $B,U,V,T$. The positive variation is
  at least 90 and the net change is $-2p$, giving at least $180+2p$.
* Suppose $U<B$. If $u\le2p-90$, prepend $U$ to $B,C,A,T$ to
  add at least 90. Otherwise $v>2p$. For $V\le C$ the list
  $U,V,C,A,T$ gives $90+v+2p$. For $C<V\le T$ use $B,C,V,T$
  to get $2p+2v$. For $V>T$ append $V$ to $B,C,A,T$ to get
  $4p+v$.
* It remains that $B\le U$ and $V>T$. If $v\ge90$, append $V$
  to the original four. Otherwise $u<0$. For $U\ge A$ the list
  $B,C,A,U,V$ gives $4p-u+90$. For $U<A$ use $B,U,A,T,V$ to
  get $4p-2u+|v|\ge4p-u+90$.

Here $4p+90\ge180+2p$ and $6p\ge180+2p$ since $p>45$.
This proves (4).
The estimates use one compact clipping for the whole prescribed
interval. Only the parameter projections need to be intervals.
No path of configurations is assumed.

## 4. A positive-size criterion and the role of the scale

Take any fixed compact positive-side clipping as in §3 covering an
outgoing interval $I$ by $Y$. Let $s_-,s_+$ denote its minimum and
maximum side, and $d$ its minimum prediction distance to the boundary.
Under strict interiority $d>0$ by compactness, and $0<s_-\le s_+$.
For every $R\in I$ at a visit by $Y$,
$$
 r\ge d,\qquad t+r=\sqrt2s,\qquad
 \arctan(r/t)\ge\arctan\frac{d}{\sqrt2s_+}.
$$
Thus even the **infimum** of $L_R$ on $I$ must exceed 180°, or
270° if both projections cover $I$. No continuity of variation is
needed. Equivalently, if a sequence of observers on this same
clipping approaches the corresponding threshold from above, then
$r/t\to0$, hence $r\to0$. A compact limit puts $Q=Y$ on the
boundary with $s\ge s_->0$. The square equations ensure all four
vertices are distinct. For this last formulation one can use the
closure of the positive-side family and stop at its first contact.

A test using just two earlier points is available even if only $Y$
covers $I$. Put
$$
 D_R=\sup\{F_R(U)-F_R(V): U<V<R,\ |U-R|=|V-R|\},
$$
using only the earlier local interval. By (2),
$D_R\ge90+2\arctan(r/t)$. When $D_R<270$, putting
$k=\tan((D_R-90)/2)$ gives the clearance estimate
$$
 \frac{\operatorname{dist}(Q,\Gamma)}s
 \le \frac{r}{s}=\sqrt2\,\frac{r}{t+r}
 \le \sqrt2\,\frac{k}{1+k}.
$$
Thus $\inf_{R\in I}D_R\le90$ suffices for contact on the fixed
family, independently of how much the angle changes between marks
at different distances. In particular no limiting equality of arm
directions is needed.

The difference between this criterion and a sequence of clippings
matters. If only the infima on successively smaller clippings tend
to the threshold, the proof gives no common $s_->0$.

### A distance test without angle lifts

For earlier equal-radius pairs define the real number
$$
 E_R(U,V)=|U-V|^2-2|U-R|^2.
$$
At $Y=R$ the square gives, exactly,
$$
 |B-Y|^2=|C-Y|^2,\qquad E_Y(B,C)=4\mu(1-\mu)s^2=2tr .           \tag{5}
$$
Indeed the two squared distances equal $(t^2+r^2)/2$ and
$|B-C|=t+r$. This makes a direct test possible. For every
$\varepsilon>0$, suppose some $R$ in the **same** compact
$Y$ projection has $E_R(U,V)<\varepsilon$ for all earlier
equal-radius pairs. The continuous function $E_Y(B,C)$ attains
its minimum on the clipping. Testing at those observers makes the
minimum nonpositive. With $s>0$ and $0<\mu\le1$, (5) then forces
$\mu=1$, hence $Q=Y\in\Gamma$. This version allows contact in
the compact family itself. It needs no continuity of the choice
of observer and no lower bound on $\mu$ supplied in advance.
Allowing $\mu=0$ would permit the wrong endpoint $Y=A$.

[ReturnSector](../SquarePeg/ReturnSector.lean) contains
`chord_excess` and `observer_contact` for this calculation.
The Lean hypotheses include the square equations and an abstract
relation containing the earlier pairs. The proof does not construct
the compact Jordan family or establish the upper bound for it.
This distance test discards the orientation of the angle. It is
sufficient even if the angular variation is infinite.

### Freeze a cut before choosing the observers

Here is a way to obtain a common positive side bound **across
different low configurations**. Use one fixed late pair of barriers
as in §1. Write $S=D^+$, $p_+=|S|$. Along the outgoing arm after
$S$, stop at the first mark of radius $2p_+$. Choose a nonempty
compact subarc $I$ strictly between $S$ and this stop. The stop
exists by continuity, using any fixed nonzero outgoing mark for
the far endpoint. Let $L$ be the closed earlier local parameter
interval through $S$, starting far enough back to include the
trapped $B$ marks. Identify arcs with their images and put
$$
 d_0=\operatorname{dist}(I,L)>0.
$$
This is a distance between two disjoint compact portions of one
Jordan curve. It is independent of the low configuration.

On each sufficiently late admissible clipping with these barriers,
the $Y$ projection covers $I$. Indeed the [clipping estimate](interior-excursion.md#3-two-barriers-at-different-radii)
gives $m>2p_+$ for sufficiently late barriers. As usual the low
errors must be sufficiently small for the chosen barriers. To
spell out the uniformity, if arbitrarily late pairs admitted
arbitrarily late lows failing this inequality, choose one such low
per pair with all the required errors tending to zero relative to
$p_+$. This would contradict $p_+=o(m)$ on that sequence. The same
diagonal argument applies to the late conclusions in §§1–2.
Now $D^+<J<Y_*$ and every point of $J$ has modulus greater than
$m$. Thus the low $Y$ and $Y_*$ straddle $I$. The crossing lemma
even gives a compact connected covering as in §2. The apex also
covers $I$ when the exit apex is outgoing, since its radius exceeds
$2p_+$ at late exits.

Every visit $Y\in I$ satisfies $B<X<C\le S$ and $X\in(A,Y)$.
Consequently
$$
 t=|Y-A|>|Y-X|\ge d_0,\qquad
 s\ge d_0/\sqrt2,\qquad
 |Q-Y|=\frac{E_Y(B,C)}{2t}\le\frac{E_Y(B,C)}{2d_0}.           \tag{6}
$$
In particular one only has to test earlier pairs **through $S$**,
and one can restrict further to the actual marked visits. If their
excess tends to zero along any sequence with these fixed arcs,
compactness of the boundary gives a convergent subsequence of
$(A,B,C,Y)$. The limit has $Q=Y$ and four distinct vertices by
(6). This is contact in the positive-side closure. No compactness
assumption on the union of different clippings is needed. If the
visits are taken in the same closed positive truncation of the
original component, the limit stays there.

In particular on a curve without a square there would be a single
$e_0>0$ with $E_Y(B,C)\ge e_0$ for **all** these visits, however
late the low point is taken. Replacing the fixed barriers by smaller
ones changes $d_0$ and can change $e_0$. Also, a large excess for an
unrelated earlier pair need not occur for the selected triangle.
The [oscillating arm](observer-sweeps.md) illustrates this distinction.

## 5. First support lines and visits in a common annulus

For $\alpha<225$ fix a normal of angle $\phi$ with
$\alpha+90<\phi<315$. Measure height by projection on the normal.
All sufficiently near incoming points except $Z$ have strictly
negative height. The [outgoing directions](outgoing-limit.md)
contain $\phi$, so positive heights occur arbitrarily near zero.
Take the first outgoing hit $R$ of a sufficiently small positive
height. Every earlier local point lies strictly left of the support
line in the frame with normal pointing right. Use $F_R$ in $(90,270)$.
The negative variation alone exceeds 135° by the four marks of §3.
An ordered clockwise drop strictly greater than 90° is required.

At the apex visit, in coordinates centered at $R$,
$$
 B=(-b,c),\qquad C=(-c,-b),\qquad b,c>0 .
$$
At the second diagonal visit write $A=-t u$, $Q=r u$ in the same
frame, with $|u|=1$ and $\psi=\arg u\in(-90,90)$. Then
$$
 B=\tfrac12[(r-t)-i(r+t)]u,\qquad C=\tfrac12[(r-t)+i(r+t)]u .
$$
Both real parts are strictly negative, giving
$$
 t>r,\qquad |\tan\psi|<\frac{t-r}{t+r}=2\mu-1<1 .
$$
In particular $R$ lies strictly beyond the midpoint. The earlier
pair is below then above the normal line at $R$, reversing the
order of the apex visit.

Suppose further that $\alpha<135$ and $R$ is a strict first radius
record of modulus $H$, with direction in a fixed closed subinterval
of $(\alpha+135,270)$. Use that radial direction as normal. In
coordinates based again at $Z$, use
$$
 A=\tfrac12((1-i)B+(1+i)C),\qquad Q=\tfrac12((1+i)B+(1-i)C).
$$
Every incoming contribution has nonpositive projection on this
normal, even after either rotation by 45°. Every earlier outgoing
contribution has length less than $H/\sqrt2$. At the apex visit $A$
has height $H$, and at the second diagonal visit $Q$ has height
strictly above $H$. Thus both earlier marks $B,C$ are outgoing
in each case and $|B|+|C|\ge\sqrt2 H$. Each lies in the annulus
$$
 (\sqrt2-1)H<|T|<H .
$$
The two opposite orders require at least three ordered visits
alternating sides of the radial line within this annulus. Without
the stated radius records this last test makes no assertion.

## 6. Why one visit is insufficient

Consider the polygon in the following positive order, closing back to $B$,
$$
 B=(-1,-3),\quad X=(-2,0),\quad C=(-1,3),\quad A=(-4,0),
$$
$$
 (-4,6),\quad (-1/2,6),\quad Y=(0,0),\quad
 (0,-4),\quad (4,-4),\quad (4,8),\quad (-6,8),\quad (-6,-6),\quad (-1,-6).
$$
Here $Q=(2,0)$ is interior, $\ell=1/3$, $\mu=2/3$, and the arc
from $B$ up to $Y$ stays strictly on the left until its endpoint.
The required $T$ occurs at $(-2,6)$. The long clockwise turn
about $C$ coexists with a strictly positive clearance at this one
diagonal visit. The [coordinate tests](../tests/test_record_return.py)
check simplicity, the indicated turns and opposite windings, and
sample the variation, chord and support inequalities. They include
all 15 interleavings of the two lists with distinct positions and
also permit coincidences. This is a check
against a shortcut using one configuration. The polygon supplies
neither a sequence of clippings nor a counterexample to square
existence.

### Verification boundary

The geometry, projection choices and comparison of real lifts are
paper arguments. The existing [scalar lifting](../SquarePeg/DiagonalFibers.lean)
and [crossing lemma](../SquarePeg/ReturnBand.lean) supply abstract
steps. The remaining problem is to force an upper bound at an
observer on the same fixed positive-side family, or to obtain contact
by a different comparison. None of the inequalities here supplies
that upper bound.


### Review record

The lead integrated the record argument, the additional collinear
point and the compact distance test. The nesting assignment obtained
the two opposite turns, their extension to outgoing observers and
the oscillating example.
The independent review assignment shortened the moving fan to the
second diagonal mark, supplied the polygon and sharpened the
ordered variation estimate. The degree assignment independently
checked the lift choices and supplied the connected lift of the
collinear point and the fixed-cut separation argument. The lead checked the order cases and added the
finite tests. Four assignments combined the ten research roles.
The full separate rotation, independent reconstruction of the
upstream clipping hypotheses and formalization of the geometric
sweep did not run.
