# Four contacts on one connected family

December 28, 2026 · Square Peg research

**We can now connect the two strict side comparisons with the labels and one positive side length fixed.** Both endpoint placements satisfy the required diagonal equations. In between, a diagonal can have the wrong length. The unrestricted conjecture remains open.

## 1. Exactly what is proved

For a continuous injection of the circle into the plane, either there is an inscribed square or the following holds for every sufficiently small prescribed $r>0$.

There is a compact connected set of ordered quadruples $X,Y,Z,W$ on the curve with a single cyclic order and
$$
 X+Z=Y+W,\qquad p=Y-X,\quad q=Z-Y,\quad L=|p|,\quad M=|q|=r .
$$
All six pairwise distances are at least some $d(r)>0$ throughout the set. The four points may move. A connected set need not be the image of an interval.

| Where in this set | Side comparison | Diagonals |
|---|---|---|
| One placement | $M<L$ | $\lvert XZ\rvert^2=2M^2$ and $\lvert YW\rvert^2=2L^2$ |
| Another placement | $M>L$ | Both equations again |
| An equal-sided placement | $M=L=r$ | $\lvert XZ\rvert^2<2r^2$ and $\lvert YW\rvert^2>2r^2$ |
| Everywhere | $M=r$ | $\lvert XZ\rvert^2\le 2M^2$ and $\lvert YW\rvert^2\ge 2L^2$ |

There is also a compact connected family at each such size on which the direction of the two errors below has **no continuous real argument**. That conclusion is stronger than simply attaining every direction. Inside **that same winding family**, there is a connected subset with the properties of the table and a second connected subset with the reverse weak inequalities. The two subsets need not share the same endpoint placements.

The formal entry points are [ContactTurn](../SquarePeg/ContactTurn.lean), especially `square_or_both_passages`, `square_or_detour` and `square_or_turns`. Each starts with just continuity and injectivity of a map from the circle. The second alternative describes what a counterexample would have to contain. It does not assume the existence of a counterexample. There is no assumed path through a selected set of triangle contacts.

## 2. The two errors

Put
$$
 u=M^2-L^2,\qquad v=2p\cdot q,\qquad U=u+iv .
$$
Expanding the squared lengths gives
$$
 \lvert XZ\rvert^2-2M^2=v-u,\qquad \lvert YW\rvert^2-2L^2=u-v.
$$
The desired diagonal law is the line $v=u$. Equal sides mean $u=0$. Right angles mean $v=0$. A square requires the origin. In particular a connected crossing between the two strict signs of $u$ **on that line** would finish the proof.

In Lean the tuple is $((Y,Z),(W,X))$. Write $A=W-Y$ and $B=X-Z$. On all tuples use the continuous expression
$$
 U=-A\cdot B+\tfrac i2(|B|^2-|A|^2).
$$
At a midpoint match this agrees with the preceding $U$. A cyclic shift sends $(A,B)$ to $(B,-A)$ and negates $U$. This symmetry is used to prove the existence theorem. No label change is used to manufacture the two witnesses in the table.

## 3. Why the entire passage exists

This proof uses the repository's [gap index](../SquarePeg/GapCycle.lean), [continuation theorem](../SquarePeg/GapContinuation.lean) and [physical length estimates](../SquarePeg/PhysicalLevel.lean). The earlier [three-shape theorem](../SquarePeg/PrincipalSweep.lean) used lifted angular data. Here the error field measures the two Euclidean equations themselves, so a specified direction fixes a relation between the actual metric errors.

Assume square exclusion. Write $\beta$ for the sum of the forward parameter gaps $Y\to Z$ and $W\to X$. On any closed band inside $0<\beta<1$, the [gap slice](../SquarePeg/GapSlice.lean) gives compact midpoint matches with all six distances uniformly positive. A cyclic shift replaces $\beta$ by $1-\beta$. On a symmetric closed band $U$ is continuous, changes sign on a shift and is nonzero. The existing continuation theorem therefore applies. Along a continuous choice of gaps and unit directions there is a compact connected set of matches covering the parameter interval. The direction may depend continuously on the quadruple itself.

At $\beta=1/2$ the first side $M$ has a positive lower bound. For $\beta$ sufficiently near zero it is uniformly small. For a prescribed small $r>0$ take a gap path between these two regimes. To hold the length exactly fixed while another parameter $t$ varies, use [level crossing](../SquarePeg/LevelCrossing.lean) on $M-r$. For every continuous substitution of $t$ as a function of the gap parameter and the tuple, the preceding continuation gives connected witnesses on which $M-r$ takes opposite signs. Level crossing gives a connected set **on** $M=r$ spanning the full interval in $t$. Projecting onto the actual tuples preserves compactness and connectedness. The band supplies $d(r)$ before any direction is chosen.

For the table, request the unit vector in the direction
$$
 H(t)=\big(2t-1,\ 2t-1-4t(1-t)\big),\qquad 0\le t\le1.
$$
It never vanishes. At a match $(u,v)=kH(t)$ for some $k>0$. At $0$ and $1$ the two entries agree with opposite signs at the two ends. At $1/2$ the entries are $(0,-k)$. Throughout, $v-u=-4kt(1-t)\le0$. This is a precise description of the gap in an intermediate value argument. The side comparison changes sign, but the diagonal error can stay strictly negative in the interior.

## 4. Winding at fixed size

Keep the compact set of all midpoint matches at $M=r$ in the symmetric gap band chosen above. If $U/|U|$ had a continuous real argument there, extend the argument to the ambient quadruple space by Tietze extension. Request the negative of its exponential in the fixed-size theorem. At a match the actual unit direction would equal its own negative, which is impossible.

The [component theorem](../SquarePeg/ContactPasting.lean) now gives a connected component with the same obstruction. Briefly, a lift on one component extends to a neighborhood by correcting a real extension with a small principal argument. Clopen neighborhoods and compactness would paste these lifts together if every component had one. Projecting the selected component to actual tuples retains the obstruction. Thus the conclusion concerns one connected family, without assuming it contains a parametrized loop.

**Keeping the passage inside that very family.** Fix any continuous interval of requested unit directions $w(t)$. For every continuous choice of $t$ depending on the tuple, the requested phase $w(t)$ deforms to a constant since it factors through an interval. Dividing the actual phase by this request therefore leaves a phase with no real lift. It must hit one, since the circle with one point deleted admits an argument. Thus a match is forced even with this variable request. Restrict to the compact subset where some $t$ matches, and minimize while preserving the property for all requests. A split into two compact pieces would allow their failing requests to be pasted using real interval extension. The resulting connected subset attains every requested direction. Lean checks this step in `requested_phase` and `inside_turns`. Applying it to $H/|H|$ and $-H/|H|$ gives the two passages of `square_or_both_passages`. Their equal-sided placements have opposite signs of $v$. One set containing both placements need not stay on the equal-side locus.

## 5. A concrete obstruction in the plane of shapes

The following consequences are on paper. On the connected family from §4 put $z=p/q$. The values $0,1,-1$ are excluded by distinctness. In this plane the two square positions are $i$ and $-i$, and
$$
 \frac{U}{M^2}=1-|z|^2+2i\operatorname{Re}z=-(z-i)\overline{(z+i)} .
$$
For at least one $a\in\{i,-i\}$, the phase of $z-a$ has no real lift on the family. Otherwise subtract the two lifts and add $\pi$ to obtain a lift for $U$.

In contrast, $z$, $z-1$ and $z+1$ have real argument lifts. Their numerators are respectively $Y-X$, $Y-W$ and $Z-X$, and the common denominator is $Z-Y$. On ordered distinct parameter quadruples each directed chord admits an angle on the real parameter cover. The space $x<y<z_0<w<x+1$ is convex and each chord is nonzero there. Under a simultaneous unit translation every directed chord angle increases by the same multiple of $2\pi$. Indeed forward chords are described by a starting parameter and a gap in $(0,1)$, a connected strip, and a reversal adds a constant $\pi$. Subtracting the denominator angle therefore descends to the ordered quadruples. This argument uses the common cyclic order in §1.

It follows that **every path from this same $a$ to any of $0,1,-1$ meets the attained shape set**. Otherwise transport an argument along that path. The disjoint compact path and shape set have positive distance. Subdivide the path so that each change of the center is less than half that distance. At each step the quotient of the new and old differences lies in the right half-plane and adds a continuous argument. A lift at the end would give one at $a$. The same proof works for a path from $a$ out past the entire bounded shape set, since a sufficiently distant center gives a lift.

Consequently, on that single family, with the same choice of square orientation, there are

- two rectangles on the rays $z=ta$ with $0<t<1$ and $t>1$ respectively,
- two rhombi on the two open quarter circles joining $a$ to $1$ and $-1$ respectively.

The first two paths are the inward and outward segments of the imaginary axis. The latter two are arcs of the unit circle. The resulting four witnesses are noncollinear. Other points of the family may be collinear. This conclusion gives a test involving actual shapes at one positive size. A hypothetical counterexample must separate at least one square position from all three forbidden collisions and from infinity in this precise sense.

## 6. Both branches arbitrarily near one point

Here is a separate localization argument on paper. It uses the semicircle $v\le u$, not the whole circle in §4. It builds on the [earlier nested sweep method](../research/c4-nested-sweeps.md).

**Claim.** Under square exclusion there is a point $P$ such that in every open parameter neighborhood of $P$, some $R>0$ works as follows. For each $0<m<R$ there is a compact connected family entirely in the neighborhood, in the short linear order $Y,Z,W,X$, with $m\le M\le R$ and $v\le u$. For every continuous request for a length in $[m,R]$ and a direction on this semicircle, there is a simultaneous match in the family. Both requests can depend continuously on the whole tuple. On each prescribed length slice some connected subset realizes the entire semicircle. In particular the two ends of the diagonal law occur with the original labels in this short arc.

**Short order.** Use a small closed interval of positive spacings $\beta$. On $v\le u$ one has
$$
 -2LM\le v\le M^2-L^2,\qquad L\le(1+\sqrt2)M.
$$
Thus as the upper spacing tends to zero, all four marks are close uniformly. By uniform continuity of the inverse embedding they lie in a short parameter arc, with a unique long complementary gap. The gaps $Y\to Z$ and $W\to X$ are short by definition. The long gap is therefore either $X\to Y$ or $Z\to W$. Apply the label shift by two if necessary to put this long gap last. This rule is continuous on the compact semicircle set since the two choices are separated. It preserves $U,M,\beta$ and gives the short order above. It never exchanges the two side comparisons.

**Simultaneous requests.** Choose a small upper spacing first, then $R$ strictly below the positive minimum side at that spacing. For any $m$ in the claim choose a lower positive spacing so small that $M<m$ there. Consider the compact set of all semicircle matches in this spacing band after the preceding choice of order. From a requested direction on it take its continuous angle in $[-3\pi/4,\pi/4]$. Pull the angle and length back by the ordering rule and extend them to the ambient space by Tietze extension with their interval bounds. Apply the theorem `field` to the angle along the spacing interval. The connected crossing it gives lies entirely in the semicircle, so the ordering rule and requested values agree there. Along it the actual length minus the requested length takes opposite signs, hence vanishes somewhere. This gives a joint match.

Restrict now to $m\le M\le R$. Every request there also extends to the preceding compact set by the same interval extension. Any joint match automatically has length in this range. A minimal compact subset retaining all requests exists by taking intersections of decreasing chains, since each request has a closed set of witnesses. It is connected. Indeed if it split into disjoint compact parts, two failing requests on the respective parts would combine continuously to a failing request on the union. This is the principle formalized in [ForceComponent](../SquarePeg/ForceComponent.lean). For a prescribed length, keep the length request constant and extend angle requests from that slice. Minimizing once more gives the connected subset in the claim. Each compact family has positive separation by the gap band.

**Trapping the family.** At $W$ the estimate checked in Lean as `sight` reads
$$
 (Y-W)\cdot(X-W)=M^2-v/2\ \ge\ (L^2+M^2)/2>0 .
$$
Consequently the angle between the two sight lines is less than $\pi/2$. Let $D$ be the real argument change about $W$ along the long arc from $X$ to $Y$. The integer $k$ such that $|D-2\pi k|<\pi/2$ is unique and constant on the connected set. Continuity follows by lifting the chord angles along the arc, as in §5.

At any fixed parameter of tangency to a disjoint open disk of winding $\ell$ in $\{0,1\}$, a sufficiently short configuration with $W$ there would have $|D-2\pi\ell|<4\pi/3$. Indeed the vectors to $Y$ and $X$ lie in a sector of width $4\pi/3$ opposite the disk center, by the squared distance inequality for a disk. Close the long arc in that sector inside a ball about $W$ of radius smaller than the disk radius, interpolating angles and radii. The loop misses the radius from $W$ to the disk center, so its winding is the same at the two points. At the center it is $\ell$ by replacing the short arc inside the ball. This proves the bound. The two bounds are incompatible if $k\ne\ell$, since $\pi/2+4\pi/3<2\pi$. Both kinds of tangencies are dense by taking nearest points from each complementary domain. Use a positive parametrization for the signs of these windings, or replace $1$ by $-1$ in the reversed orientation.

If no point had the claimed property, choose a finite cover by failing neighborhoods. Take a small mesh of cuts of each disk type, using the Lebesgue number of the cover so that each closed cell enlarged by the short parameter span fits inside one failing neighborhood. Choose the upper spacing sufficiently small for these finitely many cuts and the required span. Take the common $R$ above. For each failing neighborhood choose a failing lower length in $(0,R)$ and take their minimum as $m$. The compact connected family just constructed avoids, in its $W$ coordinate, all cuts of at least one type. Hence it is confined to a single cell of that mesh. All four marks then lie in one failing neighborhood. Restricting to its chosen lower length through $R$ still gives all requests there by extension and minimization. This is a contradiction.

This proof does not identify $P$ with the point previously obtained for opposite-sign triangles. It gives no fixed separation as the whole size band shrinks.

## 7. Why winding and distinctness alone cannot close the gap

Here is an exact example on a single Jordan polygon. Join the following vertices in order, including the segment back to the first vertex.
$$
 (0,1/4),\ (0,-1/4),\ (-1/4,-1),\
 (5/4,-1),\ (1,-1/4),\ (1,1/4).
$$
The two vertical portions lie above the two outward slants, and the horizontal top and bottom close a simple boundary. Put
$$
 X=(0,x),\quad Y=(y,-1),\quad Z=(1+y,-1),\quad W=(1,x).
$$
For $|x|,|y|<1/4$ these are four distinct contacts in order. The midpoint equation holds, $M=1$ and the absolute area is $1+x>3/4$. Their errors are
$$
 u=1-y^2-(1+x)^2,\qquad v=2y.
$$
For any $|u|,|v|\le1/10$ the continuous inverse choice $y=v/2$, $x=\sqrt{1-u-y^2}-1$ lies in the indicated open bounds. The formulas and bounds are checked by `sample_errors` and `sample_inverse`.

Choose the circle $u^2+v^2=1/100$. This gives a connected loop of genuine contacts at fixed side, with the error direction winding once. Its half with $v\le u$ reaches both strict branches of the law. There is no square on this loop. The polygon **does** contain a square, realized at $x=y=0$ in the disk filled by these formulas. This example tests the inference from a selected connected family. It is not a counterexample to the conjecture and does not reproduce square exclusion at all scales.

## 8. Roadmap and verification

1. **Established in Lean.** At every sufficiently small prescribed positive side, square exclusion gives a connected family with all four genuine marks uniformly separated, a switch of the longer side, and both diagonal-law endpoints. The alternative winding theorem also starts at an arbitrary circle embedding.
2. **Established on paper.** The winding forces the obstruction around one of the two signed square shapes. The semicircle construction can be trapped arbitrarily near a single point. The point and the winding family are separate selections.
3. **Open.** A route to a square is to connect the two diagonal-law endpoints *inside* that law. A different sufficient target is to find arbitrarily small positive sizes at which every such component admits a real argument of $U$. In shape coordinates it would suffice, under square exclusion, to connect each of $i,-i$ to a forbidden value or to infinity while missing the relevant component's image. A path in the plane alone needs a proof of avoidance. The polygon shows that a winding loop can surround attainable shapes without itself containing a square.

The [audit](../scripts/lean/ContactChecks.lean) covers all twenty-three declarations in the new Lean source. The physical crossing and winding implications use earlier formal results on chart construction, gap bands, continuation, compact separation and extension of real functions. The quantitative sight-line estimate and polygon formulas are formalized. The applications in §§5–7 beyond those calculations are paper arguments.

Four assignments shared the planned research and review roles. The lead integrated the results, produced the Lean argument from the existing gap index and checked the independent constructions. The degree assignment developed a second argument by generic approximation. The order assignment checked the degree calculation and fixed-length reduction. The local geometry assignment checked the disk bound, tested the order restrictions and constructed examples. The proof presented here uses the existing formal gap argument, so the generic approximation argument is unnecessary for the stated alternatives.
