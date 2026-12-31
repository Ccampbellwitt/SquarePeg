# Fixed base length and the signed excess

December 28, 2026 · Square Peg research

**The remaining equality is open.** We can keep the base length fixed, the diagonals equal and perpendicular, and all six distances at least $L/\sqrt{10}$ while **each** midpoint coordinate takes both signs on **one** connected set. The zero sets in this construction are explicitly disjoint. A second argument shows exactly what must happen at every smaller opposite-side length if the inward real test fails.

## 1. The signed extension and the conclusions

Use a positively oriented Jordan parametrization $\gamma$ of period one. Label the contacts $X,Y,Z,W$ in forward order. Fix a physical length $L$ and impose $|W-X|=L$. Throughout the contact arguments the forward parameter gap $\delta$ from $W$ to $X$ is greater than $1/2$. The base may move. Apply the direct similarity sending $X$ to $0$ and $W$ to $1$ and use lower-case letters for the other two normalized positions.

In the [earlier trapezoid test](moving-probes.md), at $u=1/2$ one has
$$
 y=-h/(2L)-i(1+h/(2L)),\qquad
 z=1+h/(2L)-i(1+h/(2L)).
$$
Here $h$ was nonnegative. On the full branch of equal perpendicular diagonals given by $-z=i(1-y)$, write $w=z-y=a+ib$. Solving gives
$$
 y=\tfrac12(1-i-(1+i)w),\qquad z=\tfrac12(1-i)(1+w).
$$
The vector from the midpoint of $YW$ to that of $XZ$, in physical units in the rotated frame, is
$$
 \frac L2(a-1,b).
$$
Define $H=L(a-1)$ and $N=Lb$. On $b=0$ these formulas are exactly the signed extension of the old test with $h=H$. On $b\ne0$, $H$ is only its tangential coordinate. A square in this branch requires $w=1$. In particular the condition $H=0$ on a larger space would be insufficient.

**Length range.** Set
$$
 m_*=\min_{x,\ 1/4\le g\le1/2}|\gamma(x+g)-\gamma(x)|>0.
$$
For each $0<L<m_*$, either the curve has a square of side **at least** $L$, or all the following conclusions hold. Under full square exclusion we can instead take any $L$ below the minimum half-period chord, by the original fixed-length argument in §8 of the earlier test.

1. One compact connected set at exact length $L$ realizes both signs of each of $H,N$, with both diagonal equations exact and all distances at least $L/\sqrt{10}$. It includes a genuine old $h>0$ configuration. It also includes $H=0$ with both signs of $N$.
2. Either there is a **real** contact ratio $-1<w<1$, $w\ne0$, or for **every** $0<\rho<1$ there are contacts with $|YZ|=\rho L$ in both open halves $\operatorname{Im}w>0$ and $\operatorname{Im}w<0$. In the latter case each sign has a connected family covering any closed subinterval of these radii. All retain the two diagonal equations. The four vertices are distinct at every positive radius.
3. On a different connected family, perpendicularity and $H=0$ hold identically. The points where the diagonals have equal lengths realize both signs of $N$. This family also realizes two opposite orders of reciprocal leg lengths.
4. There are placements with three exact square corners and a fourth contact strictly short of the missing corner on its diagonal, and other placements with that contact strictly beyond it.

A negative real $w$ reverses the opposite side. The marks are in cyclic **parameter** order, with no claim that every straight-edged polygon here is convex. None of the assertions selects the same base endpoints at different contacts.

## 2. The input degree with the length protected

Here and below degrees are modulo two. In particular a nonzero degree requires an actual root even when the parametrization is only continuous. We include the argument to clarify the size qualification.

Take the circle of first labels times the simplex of four successive gaps summing to one. In the interior this has dimension four. Deform the embedding through positive embeddings to a positive standard ellipse with distinct semiaxes. The planar Schoenflies theorem with its annulus version gives a boundary-matching homeomorphism fixed outside a large disk. The Alexander trick gives the isotopy. Use the four real equations
$$
 X-Z-i(W-Y)=0,\qquad X+Z-Y-W=0
$$
on the region where each gap is at most $1/2$. At a root any repeated parameter would imply total collapse, impossible in this region by injectivity. At most one half-gap face can be active. A square of the starting curve in this cut would have side at least $m_*$ since some gap is at least $1/4$. Hence the smaller squares allowed by our hypothesis do not contribute.

Cyclic relabeling acts freely near the roots, multiplying the first test by $-i$ and the second by $-1$. Work in the quotient with the associated real rank-four bundle. The ellipse gives one transverse orbit strictly inside the cut. Indeed a rectangle on the ellipse has center zero by subtracting opposite quadratic evaluations in its two independent diagonal directions. For a square with half-diagonals $v,iv$, the two remaining quadratic conditions give $v_1^2=v_2^2\ne0$ and a fixed norm. Their gradients are independent. The two center equations also have independent gradients. Equivalently one can restrict the four ellipse equations to the linear subspace of squares. A transverse approximation near the compact zero set, relative to the final transverse roots and transverse also on the remaining boundary, counts the ends of a compact one-manifold. This gives odd boundary degree on the half-gap faces together. Each such orbit has one unique labeling with $\delta=1/2$, so this is the labeled half-gap degree. The half-gap label condition already implies the other three cuts there.

On that labeled slice throughout the isotopy introduce $r\ge0$ and impose
$$
 y=-i(1+r),\qquad z=1-i(1+r).
$$
The half-gap base stays uniformly positive. The upper end of $r$ can be taken free by bounded diameter. At zero these equations differ from the square test by an invertible change of the four readings. No rectangle on the final ellipse has adjacent vertices antipodal. Counting the two available boundary faces of this five-dimensional problem gives odd rectangle degree on the starting curve, with $r>0$.

For the scale transfer use the four normalized errors and the fifth reading
$$
 (1-\eta)(\delta-1/2)+\eta(L-|W-X|),\qquad 0\le\eta\le1.
$$
Work in $2/5\le\delta\le d_0<1$ where $d_0>1/2$ is so close to one that every chord of gap at least $d_0$ has length below $L$. The end signs are negative and positive. At a zero $\delta\ge1/2$ and $|W-X|\ge L$, because for $\delta\le1/2$ in this band the chord is at least $m_*$. Thus $r=0$ stays free even if smaller squares exist. Compactness of the band bounds $r$. Slicing the fifth coordinate at $\eta=0$ gives the preceding degree. At $\eta=1$ it gives the fixed-length rectangle ray with odd degree. In subsequent arguments keep the fifth reading $L-|W-X|$. Its zeros have $\delta>1/2$. For the enlarged length range under full square exclusion, replace $2/5$ by a lower cutoff sufficiently close to $1/2$ that all chords between the cutoff and the half-gap exceed $L$. Such a uniform cutoff exists by compactness.

## 3. Changing the path of predicted positions

This step lets us use the inward test without assuming that a particular pair of real contacts continues around a collision. Let
$$
 U=\{(y,z)\in\mathbb C^2:y\ne0,\ z\ne1,\ y\ne z\}.
$$
For a path of target pairs in $U$, use four real position errors and the fixed-length reading on the four label variables and one path variable. Compact paths stay clear of adjacent collisions. Nonadjacent label collisions force an adjacent one by order. In particular $y=1$ or $z=0$ **inside** $U$ is an empty target. Actual normalized coordinates are bounded by $\operatorname{diam}(\Gamma)/L$ in modulus.

**Every path from the square target to a sufficiently distant target has the same odd degree**, provided it stays in $U$. To see this, the degree on loops is additive and homotopy invariant by the boundary formula for degree. For concatenation one can perturb the tests jointly and count mod two, with transverse endpoint restrictions. Equivalently work with a closed loop parameter and use the compact one-manifold boundary argument over a surface filling the loops. Endpoint perturbations for paths with empty ends preserve their degrees.

Fill any loop by a disk in $\mathbb R^4$ and use a relative general-position approximation (first approximate the loop inside $U$). The disk meets the three deleted real codimension-two planes at isolated transverse points and misses their pairwise intersections. Cutting out little disks reduces its boundary degree to the sum over small meridians. Each plane minus its intersections is path connected and unbounded. Slide each meridian along that plane, shrinking its radius as needed, to a place outside the bounded range of the actual pairs. Each meridian has degree zero. This proves the path assertion by closing up with the rectangle ray outside the bounded range. The outside of a large ball minus those planes is path connected by general position.

In particular **any such path ending at $(1,0)$ has odd degree**. Continue it by $(1,-r)$, $r\ge0$, an empty tail. This proof concerns total degree. It does not assign the same degree to a chosen component of a set of triangles.

**Connected continuation used below.** For a compact parameter interval or box of tests with a common bounded domain, free boundary and odd slice degree, a single compact connected set of roots projects onto the box. On each clopen part of the total compact root set its isolated slice degree is locally constant by excision and continuation, hence constant. Take a minimal nonempty closed intersection of nested odd clopen parts, or successively refine finite clopen partitions using a countable clopen basis for the component quotient. More explicitly the compact metric root space has only countably many clopen sets by finite subcovers from a countable basis. Enumerate them and at each cut retain an odd part. The nested intersection meets every fiber by compactness, and no clopen set separates any of its points. Components in a compact Hausdorff space are intersections of clopen neighborhoods, which gives the assertion. This argument makes no assumption of a continuous choice of marks.

## 4. Two sign reversals with both diagonal conditions exact

From §1 the five nonbase squared distances, divided by $L^2$, are
$$
 \frac{a^2+(b+1)^2}{2},\quad \frac{a^2+(b-1)^2}{2},\quad
 a^2+b^2,\quad \frac{(a+1)^2+b^2}{2},\quad \frac{(a+1)^2+b^2}{2}.
$$
The three excluded adjacent collisions in this plane are $w=-i,i,0$. The value $-1$ interchanges $X,W$ with $Z,Y$ and is impossible in the selected order.

For $-1\le p\le1$ use the ray
$$
 w=1+r(1-3|p|/2+ip),\qquad r\ge0.
$$
It satisfies $2a+|b|\ge2$. For any $c\ge0$ with $2x+|y|\ge c$, squaring gives $5(x^2+y^2)\ge c^2$. Applying this with $x=a$, $y=b\pm1$ gives $c=1$. With $x=a,y=b$ we get $c=2$, and with $x=a+1,y=b$ we get $c=4$. Thus the legs are at least $L/\sqrt{10}$, the opposite side at least $2L/\sqrt5$ and the diagonals at least $\sqrt{8/5}\,L$.

The ray speeds have positive minimum and $|w|$ is bounded at contacts. Truncate at a common distant end. By §3 the degree is odd on each ray, and one compact connected set reaches every $p$. Its $r$ values are bounded away from zero by exclusion of the square at $L$. The exact readings are

| $p$ | $H/(Lr)$ | $N/(Lr)$ |
|---|---:|---:|
| $-1$ | $-1/2$ | $-1$ |
| $-2/3$ | $0$ | $-2/3$ |
| $0$ | $1$ | $0$ |
| $2/3$ | $0$ | $2/3$ |
| $1$ | $-1/2$ | $1$ |

At $p=0$ the old excess is exactly $h=Lr$. At $p=\pm2/3$ the tangential error vanishes with nonzero normal error. This explicit mismatch explains why twice applying the intermediate value theorem cannot finish the argument. The proof also works over a closed interval of allowed base lengths, provided the size exclusion holds down to its lower endpoint.

## 5. Making the normal error small on the inward side

Use a path in the $w$ plane from $1$ to $-1$. Go straight to $\rho$, traverse either half-circle $|w|=\rho$ to $-\rho$, then go straight to $-1$, where $0<\rho<1$. This avoids all three forbidden points. The total degree is odd by §3.

Suppose there is no real solution in $(-1,0)\cup(0,1)$. Then both real parts of the path are free, as are its endpoints. **Each open half-circle separately has odd degree.** Thus every radius has genuine contacts on both sides. The estimates are
$$
 |YZ|=\rho L,\qquad -(1+\rho)L\le H\le-(1-\rho)L,\qquad 0<|N|\le\rho L.
$$
For $\rho_0\le\rho\le\rho_1$ with $0<\rho_0\le\rho_1<1$, the lower bound on every pairwise distance is
$$
 L\min\{\rho_0,(1-\rho_1)/\sqrt2\}.
$$
Apply the compact continuation argument to each half-circle separately. In fact if the real solutions are absent on a whole compact band of base lengths, there is for each sign one connected set covering the product of that band with $[\rho_0,\rho_1]$.

There are two different potential failures here. A genuine inward real solution supplies a negative $H$ with $N=0$ but need not be connected to the positive real solution inside $N=0$. In its absence the small-error limit satisfies $w\to0$, so $H\to-L$, **not zero**. Exactly $Y,Z$ merge at $(1-i)/2$. It is the right-angle vertex of an isosceles triangle on hypotenuse $XW$. The other distances stay bounded away from zero. In particular any proof excluding one of the two open half-circles at even one radius forces a genuine inward real solution or a square of side at least $L$.

## 6. A family with the tangential reading zero throughout

Here we keep $z-y=1+2it$ and perpendicularity. The diagonal lengths are allowed to differ. Take $t\in\mathbb R$, $-1<s<1$, $d=\sqrt{1-s^2}$ and put
$$
 M=(1+it)(s-id)=c-ib_0,\quad c=s+td,\quad b_0=d-st,\qquad
 y=M-it,\quad z=1+M+it.
$$
Then
$$
 1-y=(1+it)(1-s+id),\qquad -z=(1+it)(-1-s+id).
$$
The vectors are orthogonal, with squared lengths $2(1+t^2)(1-s)$ and $2(1+t^2)(1+s)$. The equal-length locus is precisely $s=0$. The midpoint error is $it$ and the centered locus $t=0$ consists of rhombi. On $s=0$, $y=t-i(1+t)$ and $z=1+t-i(1-t)$, so every pair is at least $L/\sqrt2$ apart.

The full contact set $K$ is compact under our size exclusion. Indeed $|z-y|^2=1+4t^2$ bounds $t$, and the legs are at least $\sqrt{1+t^2}-|t|>0$ in normalized units. At $s=1$ we would have $y=1$, and at $s=-1$ we would have $z=0$. Both are impossible by order with all adjacent distances positive. Hence all six distances have a common positive lower bound on $K$. The origin $(t,s)=(0,0)$ would be the square.

**One component sees every direction.** On $K$ the phase $F=(t+is)/|t+is|$ has no continuous real argument. For the proof consider the four position errors, the length reading and $F$ together in the six variables consisting of the four labels and $t,s$. Their degree at $(0,0,0,0,0,i)$ is odd. In a chart about $i$ the last reading slices out $t=0,s>0$ with nonzero normal derivative. The remaining path is $y=s-i\sqrt{1-s^2}$, $z=1+y$, from the square to $(1,2)$. Its endpoint is empty by order, and the tail $(1,2+r)$ stays empty. Section 3 applies.

If the phase lifted on $K$, extend its real argument by Tietze and make a small principal-angle correction on a neighborhood to give an exact lift there. On a relatively compact neighborhood of $K$ inside that neighborhood, the first five readings have no common zero on the boundary. Deforming the lifted phase to a constant different from $i$ would give degree zero, a contradiction. All maps used in the degree argument are defined off the excluded origin.

If every component admitted a lift, the same extension procedure and compact clopen refinement would give one on all of $K$. Thus some component $C$ already has essential phase. For any continuous path $W_0:[0,1]\to S^1$ there is a compact connected subset of $C$ whose phase image is exactly its range. Indeed every continuous choice of parameter on $C$ has a coincidence with $F$, since the chosen phase lifts and otherwise the quotient would avoid one. Apply the compact connected selection lemma to $F^{-1}(\operatorname{range}W_0)$, using the coincidence equation. The Lean theorem `passage` verifies this implication.

Taking the two semicircles gives a connected passage from $t>0$ to $t<0$ in $s\ge0$, and another in $s\le0$. Their ends satisfy both diagonal conditions. Their intermediate centered shapes may have unequal diagonals. They need not share the same ends.

**Reciprocal legs on the same component.** Replace $s$ by $s+\lambda td$ in the phase numerator, for $0\le\lambda\le1$. It never vanishes, so the phase remains essential. In particular $c=0$ occurs with both signs of $t$. Now $s=-td$, $b_0=d(1+t^2)>0$, and $b_0^2=1+t^2$. These are exact perpendicular endpoint contacts
$$
 y=-iA,\qquad z=1-iB,\qquad A=b_0+t>0,\quad B=b_0-t>0,\quad AB=1.
$$
The physical leg product is $L^2$. Either leg can be longer on $C$. A connected subset **in the reciprocal locus** joining the two orders would give $A=B=1$. This extra connection is unproved. More generally $|y|^2|z-1|^2=1+4t^2c^2$.

### Compatibility with the original family

The three constructions in §§1, 4 and 6 can be placed in **one component of their union**. In particular the sector test can start from the same collection of positive-excess placements used in the earlier trapezoid argument. This statement concerns a union. The two diagonal equations hold throughout the sector part of that union.

For details take the compact spaces of labeled roots for the old $0\le u\le1$ family, the $p$ family, and $K$, using the original fixed $L$. Glue the old $u=1/2$ slice to the $p=0$ slice by $h=Lr$. Glue $p=2/3$ to $s=0,t>0$ by $t=r/3$. Both are exact identifications of the same labeled predictions. These are disjoint closed gluings since $r=0$ and $(t,s)=(0,0)$ are excluded. The quotient is compact metrizable.

For any clopen part of this union take its mod-two degree on the old $u=1/2$ slice. By continuation it has this same degree at every old $u$ and every $p$ in the sector. For the old family this uses the noncolliding trapezoid targets of §1 with general $u$ as in the linked proof, and $h$ is bounded at roots. By the second gluing, the degree is also the joint phase degree on the part in $K$ at $F=1$, since that chart slices out $s=0,t>0$. The total is odd.

Choose nested odd clopen parts as in §3. Their intersection lies in one component. In each part one can select a continuum spanning the old interval and another spanning the sector, by §3. Take subsequential Hausdorff limits in the respective compact spaces. They remain connected, cover the intervals, and lie in the intersection. On the intersection with $K$ the phase is essential, since a lift there would extend to a neighborhood and hence to the $K$ portion of a sufficiently late part, contrary to odd phase degree. Thus the essential component of §6 can also be taken within the same component of the union. Forgetting the auxiliary parameters gives an actual connected set of ordered contacts with uniform positive separation. The explicit $L/\sqrt{10}$ estimate is for the sector, not for arbitrary points of $K$.

## 7. Fix three corners exactly

Keep $y=-i$ and use $z=r(1-i)$ with $r\ge0$. Going from $r=1$ to $r=0$ ends at $z=0$, an impossible opposite collision. Append the empty path $z=0,y=-i(1+v)$, $v\ge0$. Going from $r=1$ to infinity also has a free far end. Both paths stay in $U$. Hence each has odd degree by §3. There is an ordered fourth contact with $0<r<1$ and another with $r>1$, possibly at different base placements. The separation from $Y,W$ is $L\sqrt{r^2+(1-r)^2}\ge L/\sqrt2$ and $r=0$ is excluded on the compact short test. These kites keep perpendicularity. The signed remaining error is proportional to $r-1$.

This does not give two points on the same diagonal of one fixed triangle. Even such points would require control of the arc between them to deduce the missing corner.

## 8. Why fixed length and connectedness alone cannot finish the proof

Even a circle has only one square size. Here is a stronger example which actually carries the entire earlier positive-excess family at a missing size. Take the union of the two closed regions
$$
 \{|x-1/2|+|y+1|\le3/2,\ y\le0\},\qquad
 \{|x-1/2|+|y-R+1/2|\le R,\ y\ge0\},\quad R=7.
$$
Their common segment $[0,1]\times\{0\}$ is internal except for its ends. The outer boundary is a simple polygon. In counterclockwise order use
$$
 X=(0,0),\quad Y=(-u,-2+u),\quad Z=(1+u,-2+u),\quad W=(1,0),\qquad 0\le u\le1 .
$$
These four points are on the boundary. They are the original trapezoids with $L=h=1$ everywhere. All six distances are at least one. The gap from $W$ to $X$ in arclength parametrization is $(4R-1)/(4R+4)>1/2$.

In fact $m_*>1$ for this parametrization. Measure polygonal length in units of $\sqrt2$. The whole perimeter is $4R+4=32$, of which the lower part accounts for five. Any two points at distance at most one are within six units along some boundary arc. For two lower points use the whole lower arc as a bound. For mixed points the upper one has height at most one, within one unit along an edge of the seam endpoint. Two upper points this close on the full upper diamond lie on the same or adjacent sides, with a joining boundary arc of at most one unit by the right-angle inequality. If the removed bottom tip intervenes, replace that tip by the lower arc of length five. Thus no parameter gap between $1/4$ and $1/2$ has chord at most one.

**There is no unit square on this boundary.** If all four vertices lie in one half, they are on one full diamond. Four square vertices on the boundary of a larger square must touch two opposite supporting lines. Otherwise all would lie on at most two adjacent supports, which is impossible since two disjoint edges of a square are parallel. The diagonal bound then requires side at least the diamond radius, here at least $3/2$.

In a mixed square take a strictly upper and a strictly lower vertex. The distant cap of the upper diamond is out of reach. A lower point on the line $x+y=-2$ has distance at least $\sqrt2$ from any upper point, since $x+y\ge0$ there. Equality with an upper point $(-v,v)$, $v>0$, would require the lower point $(-1-v,v-1)$ outside the lower diamond. Reflection handles the other lower cap. All remaining vertices lie on the two sets $x=-|y|$ and $x=1+|y|$. Each set lies on two perpendicular rays with common endpoint. A single such pair cannot contain a square by the same adjacent-support argument. Using both sets requires at least two square edges crossing between them, but the only unit pair crossing is $X,W$. This is impossible.

Larger inscribed squares exist, for instance the axis-parallel square with vertices $(1/2\pm R/2,R-1/2\pm R/2)$ on the upper diamond. Thus the example refutes a shortcut. It does not refute the square peg conjecture or the alternative of a square of side at least $L$.

## 9. What remains to prove

The desired implication at the original $u=1/2$ test would follow from **one connected real-ratio family** meeting both $w>1$ and $0<w<1$, at positive size. It is enough to allow the base to vary in a closed positive band. Another sufficient condition is a connected passage between the two orders of reciprocal legs in §6 within that exact locus. Neither follows from the two sign reversals. The immediate obstruction isolated by §5 is the need to exclude a whole band of ordered, smaller opposite sides on both sides of the base direction, or to use those two families to obtain a real contact. A real inward solution still leaves the connection problem.

**Verification scope.** The module SquarePeg/NormalSweep.lean checks the formulas for both families, the separation bounds, the signed test and its conditional zero, and connected passage for a given essential phase. The initial degree, comparison of paths, its application to the geometric contacts, and polygon argument are paper proofs. No Lean theorem here asserts an inscribed square on every Jordan curve.

**Review record.** This session split the work between a lead and three independent assignments for degree, scale and counterexamples. The degree and scale reviews checked the perpendicular family and proposed the kite and leg tests. The adversarial check supplied the missing-size example. The lead developed the sector and inward tests and integrated the formalization. The full ten-role review did not run. A second review checked the path comparison, the application to both half-circles, the compatibility of the three families, and the scale cutoff. A separate check confirmed the sector constants and the polygon argument.
