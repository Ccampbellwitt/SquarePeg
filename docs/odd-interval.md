# One point for length matching and the two-ray obstruction

Work under square exclusion. Fix the order $\nu\in\{+1,-1\}$, the three integers and the cut type $\ell\in\{0,\nu\}$ of [the local pairing proof](matched-ends.md), with $\ell\ne n_Z$. The symbol $\nu$ denotes the order called $\sigma$ there. In the order parameter $g(t)=\gamma(\nu t)$ the short arc runs from $Y$ through $Z=g(t)$ to $X$ and has gap $r$. Only $0<r\le1/2$ will be needed.

**Conclusion.** One may choose the point $p$ of the local pairing theorem so that it has no sufficiently small qualifying two-ray scale as defined in [the small-scale test](arms-at-small-scales.md#3-a-local-obstruction-without-any-supporting-corners). In particular the matching of opposite signs, strict interlacing and four-contact conclusions hold in every neighborhood of this same $p$. The forbidden sign for a spanning triangle is inside for $\nu=+1$, outside for $\nu=-1$.

## 1. A point where every protected length occurs

For an open parameter interval $I$ with two distinct endpoints from the dense cut set, let $\mu(I)$ be the stable mod-two inside degree in [§4 of the pairing proof](matched-ends.md#4-local-cancellation-for-each-full-integer-vector). It equals the outside degree there. It is additive on subdivision by further cuts. A finite list of cuts carries no contribution in the small-$r$ limit, by the disk argument at each cut. Thus this also defines an additive degree on finite unions of cut intervals, ignoring inclusion of the finitely many endpoints. Its value on the entire circle is one.

Let $m_0>0$ be the minimum of $L=|X-Y|$ for $r=1/2$. Consider intervals $I$ as above and numbers $0<D<m_0$ with the following two properties for the fixed order and integer vector.

1. At either endpoint $t$ there is no genuine triple of either sign with $0<r\le1/2$ and $L\le D$.
2. In $I$ one of the signs is absent at $L=D$ for $0<r\le1/2$.

Call such an interval blocked. Every finite intersection of blocked intervals has degree zero. Indeed use the least of the corresponding $D$ and the sign excluded by an interval attaining this least value. On each component of the intersection, the second condition then holds for this sign and the first holds at both endpoints by the endpoint intervals' own bounds. Among the selected roots of this sign, restrict to middle parameter in that component and $L<D$. This selection is relatively clopen on every compact $r$-band in $(0,1/2]$. At $r=1/2$ it is empty. At all sufficiently small $r$ the length restriction is automatic, by uniform continuity. Degree invariance gives zero for that component. If an intersection has an isolated omitted cut, the same argument can use an additional subdivision at the cut. Either missing sign works because the stable degrees agree.

Let $U$ be the union of the blocked intervals. There is a parameter outside $U$ with odd cut intervals in every neighborhood. Otherwise each parameter outside $U$ has an open cut interval neighborhood in which all subintervals with cut endpoints have degree zero. These neighborhoods together with the blocked intervals cover the circle. Choose a finite subcover. Intersections involving any of the zero neighborhoods have degree zero by subdivision. All other nonempty intersections have degree zero by the preceding argument. Inclusion and exclusion on the common finite cut partition contradicts degree one on the circle.

Take $p$ to be the image of such a parameter. The matching proof needs only a sufficiently small odd cell inside each prescribed neighborhood of $p$. Those cells need not be nested. In addition, whenever a cut interval containing this parameter satisfies condition 1 at some $D<m_0$, both signs occur in that interval at **every** length in $(0,D]$ with $0<r\le1/2$. Otherwise the interval would be blocked at the missing length. This last assertion does not require a single connected family for the whole interval of lengths.

## 2. The two endpoint cuts in a two-ray chart

Use the positively ordered chart $\xi$ of [the small-scale test](arms-at-small-scales.md#3-a-local-obstruction-without-any-supporting-corners) at scale $R$, with $p$ translated to zero and lengths divided by $R$. The model arms have unit directions $e_-,e_+$, separation $s=|e_--e_+|/2>0$ and error $0<\varepsilon\le s^2/4096$ for labels in $[-6,6]$. The rest of the curve misses the closed disk of radius 4. For sufficiently small original $R$, the entire chart lies in a parameter arc of length less than $1/4$ by uniform continuity of the inverse embedding. Thus any three marks in the chart with $r\le1/2$ have their short arc from $Y$ through $Z$ to $X$ inside this chart. Its positive linear order is $Y,Z,X$ for $\nu=+1$ and $X,Z,Y$ for $\nu=-1$.

For either model ray $e$ with other direction $f$, take two centers
$$
 b_\pm=e/2\ \pm\ (2s/5)i e .
$$
Each has distance $2s/5$ from its own ray. For $u\ge0$,
$$
 |b_\pm-u f|^2-(2s/5)^2
 \ge 1/4+u^2-u(1-2s^2+8s^2/5)\ge (4/25)s^2 .
$$
The first inequality uses $e\cdot f=1-2s^2$ and $|\det(e,f)|\le2s$. The second follows by completing the square and $s\le1$. In particular the other ray is farther than $2s/5+2\varepsilon$. A nearest point on the actual curve therefore belongs to the arm of $e$, and the disk radius lies between $2s/5-\varepsilon$ and $2s/5+\varepsilon$. If the absolute label at this point is $q$ then
$$
 (q-1/2)^2\le (2s/5+2\varepsilon)^2-(2s/5)^2< (1/50)^2.
$$

The centers are in opposite Jordan components. Straighten the chart to the two model rays by linear interpolation, using short joins to its endpoints, as in the small-scale test. The homotopy misses the centers by the distance estimates, and the joins and remaining curve stay outside radius 4. In the final loop the segment of centers crosses the ray $e$ once in its interior and misses the other ray. Indeed the displayed distance estimate for a center also excludes the other ray throughout the segment, whose length from $e/2$ is at most $2s/5$. The winding numbers at the centers thus differ by one in absolute value and this holds for the original Jordan curve too. On each arm choose the center of the cut type $\ell$ and one nearest mark. Their two parameters bound a short interval $I$ about the chart origin, read in the $g$ coordinate.

## 3. Why this interval is blocked

Set $D=sR/4<m_0$, for $R$ sufficiently small. Continue using scaled lengths in the chart. For $Z$ in the closed interval of the two cuts, its absolute label is at most $0.52$. At any genuine triple with $L\le D$ in original units both $X$ and $Y$ are within $\sqrt2 s/4$ of $Z$ in scaled units. In particular they are in the chart and have absolute labels less than 1.

If $Z$ is either cut, its absolute label is at least $0.48$. Any point of the other model ray is at least $0.48s$ from its model location, by the opposite-ray distance identity in the small-scale test. Even allowing $2\varepsilon$ error, this exceeds $\sqrt2 s/4$. Both other marks must be on the arm of $Z$. Their labels differ from that of $Z$ by at most $\sqrt2 s/4+2\varepsilon$. Hence the entire short arc lies within distance
$$
 \sqrt2 s/4+4\varepsilon < 2s/5-\varepsilon
$$
of $Z$. The disk argument of [§3 of the pairing proof](matched-ends.md#3-a-dense-set-of-cuts-for-the-middle-parameter) now excludes the selected $D_Z=\pi/4+2\pi n_Z$. This verifies condition 1 even when $r$ has not been chosen small in advance.

At $L=D$ the scaled squared side is $s^2/16\ge256\varepsilon$. If all three marks lie on one arm, all differences perpendicular to the ray have magnitude at most $2\varepsilon$. Since the two genuine legs are perpendicular and equal, this would give $L/R\le2\sqrt2\varepsilon<s/4$. Otherwise the interval of outer marks spans the chart origin. Set $A=Y$, $B=Z$, $C=X$, $Q=W$. These satisfy $C=A+i(B-A)$, $Q=B+C-A$. The determinant and winding argument of [the spanning triangle test](arms-at-small-scales.md#a-triangle-spanning-the-center-has-the-wrong-sign) applies. Its lower bound on the maximum absolute label was used only to ensure squared side at least $256\varepsilon$, already given here. Its other bounds use only the maximum label at most one and the given approximation. Thus $W$ is outside for positive order $Y,Z,X$, and inside for positive order $X,Z,Y$. Condition 2 holds with the opposite missing sign in each case.

Consequently the interval about the selected parameter is blocked, contrary to §1. This proves the stated exclusion without supporting corners, even if the individual arms contain arbitrarily many sharp bends.

## 4. Stronger choice with paired continuation

In §1 one can enlarge the class of blocked intervals. Retain condition 1, and replace condition 2 by failure of compact connected paired continuation for some compact subinterval of $(0,D]$. Here both signs must occur at a common length in the same cell with $0<r\le1/2$ and the fixed order and vector. This includes each previously blocked interval, by using the single length $D$ or a closed band ending at $D$.

For a finite intersection take the smallest of the associated bounds $D$. If the intersection has odd degree, some component has odd degree. At either endpoint of that component condition 1 holds through $D$. In that component the length-slice degree from [the pairing proof, §6](matched-ends.md#6-equal-physical-side-length-and-connected-families) is odd for either sign at sufficiently small lengths, even when the gap variable is extended up to $1/2$. Indeed the extra compact gap range away from zero has a strictly positive minimum length. This odd degree persists up to $D$. The middle-parameter faces are guarded by condition 1 and the upper gap face by $D<m_0$. On each compact positive length band uniform continuity excludes a neighborhood of $r=0$, and the root equation stays away from $a=0,r$. Product degree and compact continuation now give the paired connected family throughout the band in the component. This contradicts the designated failure in the original interval with the least bound. The same finite-cover argument therefore supplies one point enjoying the stronger conclusion. No simultaneous pairing of a physical length and a parameter gap is used.
