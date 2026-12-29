# Reversing a midpoint sign with equal perpendicular diagonals

December 28, 2026 · Square Peg research

**The common midpoint remains open.** The three protected families below are obtained under the hypothesis that a Jordan curve has no inscribed square of positive side. In those families every configuration has four actual boundary marks in the original cyclic order. Each compact family has a positive lower bound on all six distances. Bounds may depend on the family.

| Family | Equations held throughout | What it reaches |
|---|---|---|
| One connected set containing both earlier crossings | First bisection, and at least one of perpendicularity and equal length | Both signs where both diagonal equalities hold. The combined phase has no continuous real argument. |
| One connected set at a prescribed positive length, or covering a rectangle of lengths and angles | Equal perpendicular diagonals | A strict change of the projection along $A$. The bisection $D\cdot B=0$ holds at the start and then moves. |
| Connected pairs with the same actual chord in each pair | First bisection and a tilted diagonal equation at each of the paired endpoints | A passage between the endpoints forces both complementary triangle tests to vanish, possibly at different places. |

The exact sign change at fixed physical size is proved in §3. The small-scale application is in §§4–7. At one selected point, two distinct limiting directions are impossible even with arbitrarily many radial folds. If both arms have the same limiting direction, one sufficiently flat Lipschitz graph already suffices for a contradiction. At an isolated scale approximating two separated rays, a surviving family requires many separate deep returns with new nearest points.

## 1. The local degree used here

We use the [signed degree calculation](signed-midpoint.md), §§3, 4 and 6. Write the embedding as a period-one function and use successive lifts $y<z<w<x<y+1$ with values $Y,Z,W,X$. The gaps are $\alpha,\beta,\delta,\epsilon$ in that order and $s=\alpha+\delta$. Put
$$
 A=W-Y,\qquad B=X-Z,\qquad D=X+Z-Y-W,\qquad
 q=Z-Y,\quad k=W-X.
$$
Thus $D=q-k$, $A-B=q+k$. Take the real lifted angle $\theta$ of $B/A$ from the chord argument of §3 there. If the antipodal exchange adds $c$ to the chord argument, put $\exp(ic/2)=\sigma i$. Use
$$
 F=|B|^2-|A|^2+i|A||B|\arctan(\theta-c/2),\qquad
 J=(F,\operatorname{Im}(D/A)).
$$
At $F=0$ we have $B=\sigma iA$. At $J=0$ also $D=dA$ with $d$ real. A zero $d$ would give a genuine square. We work in the order $\epsilon>3/4$.

Here is the precise input. On small fixed $s$ there are opposite odd local degrees of $J$ for the two signs of $d$, after restriction to one integer $n$ and a small cell of the $Z$ parameter. The integer records the change of argument about $Z$ on the long arc $X$ to $Y$, rounded to the nearest multiple of $2\pi$. One can take nested cells shrinking to a point with these same parity conclusions, decreasing the allowed maximum $s$ at each stage. The earlier argument proves this by the index $2\bmod 4$, half-turn symmetry, continuation to large diagonal ratio and cuts at nearest points of empty disks. We retain the integer and the cells in what follows. We explain why they still work on each enlarged locus.

Whenever
$$
 (X-Z)\cdot(Y-Z)=(|B|^2-A\cdot B-D\cdot B)/2\ge0
$$
and the marks are distinct, the change is within $\pi/2$ of its indicated multiple. The integer is locally constant. The cut proof still applies with equality since $4\pi/3+\pi/2<2\pi$. In detail, choose the disk side whose winding is different from $n$. At each fixed tangency $Z$, for small enough configurations, the two endpoint rays lie in a sector of width $4\pi/3$ opposite the disk center. Closing the long arc there, inside a ball about $Z$ of radius less than the disk radius, gives the disk-side winding about $Z$ by sliding the reference to the center. This is incompatible with $n$. Thus any fixed finite set of these cuts excludes the enlarged configurations for sufficiently small $s$, provided their short arcs shrink uniformly.

**Degree on compact pieces.** We use ordinary oriented local degree, with any one consistent orientation. A relatively clopen piece of a compact solution set is isolated by an open neighborhood with no solutions on its relative boundary. For a parameterized test the degree on the piece in each fiber is locally constant by compactness, excision and homotopy invariance. This works at a parameter face as well, in the relative topology. If the parameter domain is connected, nonzero degree in one fiber forces the piece to project onto the whole domain.

In particular a compact solution space with nonzero degree has a connected component projecting onto the whole parameter domain. Otherwise each component would have a clopen neighborhood missing a fiber, by the characterization of components by clopen neighborhoods in compact Hausdorff spaces and compactness of the missed fiber. A finite disjoint clopen refinement would make every summand of the degree zero. We will also use decreasing clopen partitions of a compact metric space. A countable clopen basis for separating its components exists by second countability of the space of pairs of points in different components. Refining by the first $j$ cuts and following a nested sequence of pieces of nonzero degree leaves a single component in the intersection.

## 2. Putting the two connections together

Choose a cell as in §1 and a sufficiently small fixed $s$. Write
$$
 u=|B|/|A|-1,\quad v=\operatorname{sign}(c)(\theta-c/2),\qquad
 d=\sigma\operatorname{Im}(-D/B).
$$
On $D\cdot B=0$ take the union of the two sets
$$
 L:\ v=0,\ u\ge0,\qquad T:\ u=0,\ v\ge0.
$$
Their intersection $E$ is the exact locus $J=0$ in this cell, and there $d$ agrees with §1. On each set $|B|\ge|A|$, so the sight bound holds. The compactness proof of [§6 of the signed calculation](signed-midpoint.md) applies. Briefly a collision gives $D=\pm A\pm B$ and forces equality in $|A\cdot B|\le|A||B|\le|B|^2$, hence $D=0$, impossible on a collision at this spacing. In a limit with $A=0$ the order forces $D=\pm B$, hence full collapse, and $B=0$ also forces $A=0$. The ratios and lifted angles are bounded on each closed positive band. As $s\to0$, failure of clustering would give $A,B$ tending to the same nonzero chord with $\theta\to0$, incompatible with the lifted angle constraint.

For clopen portions of $E$ write $\mu$ for the degree of $J$. **Every clopen piece of either enlarged set has total degree zero on its intersection with $E$.** Continue out that axis to a parameter beyond the compact bound, using the readings
$$
 |B|^2-(1+u)^2|A|^2,\qquad
 \theta-c/2-\operatorname{sign}(c)v,\qquad
 \operatorname{Re}(D/B).
$$
At the start the degrees agree with $\mu$ up to a fixed sign. The old angle coordinate is a positive multiple of the new one locally and, on their common first two zeros, the old last coordinate is $\sigma$ times the new one. At the far end the fiber is empty. This proves cancellation with arbitrary clopen restrictions.

The complex number $P=d+i(u-v)$ never vanishes on this union. Its direction is **essential**, meaning that it has no continuous real argument. Suppose an argument exists. On $L$ subtract the upper half-plane argument in $[0,\pi]$ and divide by $2\pi$ to obtain a locally constant integer $m$. On $T$ use the lower argument in $[-\pi,0]$ to get $j$. Their ranges are finite. On $E_+$ we have $j=m$, and on $E_-$ we have $j=m+1$. Write
$$
 p_i=\mu(E_+\cap\{m=i\}),\qquad q_i=\mu(E_-\cap\{m=i\}).
$$
Cancellation on $L$ gives $p_i+q_i=0$ and cancellation on $T$ gives $p_i+q_{i-1}=0$. Finite support forces all these integers to vanish. This contradicts the odd sign degree.

There is a compact connected component on which the direction remains essential. Indeed an argument on a component extends over a neighborhood by extending its real values and taking a small principal-angle correction. A finite clopen refinement would paste such arguments globally if each component admitted one. Inside this component **each** of the two axes contains a connected compact set meeting both signs of $E$. Otherwise separate the two signs on that axis by a clopen partition. Add or subtract $2\pi$ on the negative piece to match the other axis's argument at both signs. The two arguments then paste, a contradiction.

This still allows a zero of $d$ on $L$ at $u>0$ and another on $T$ at $v>0$.

### Fixing size or a parameter gap

The argument works with either $|B|=r$ or $x-z=g>0$ in place of fixed $s$, for each sufficiently small positive target. First choose $s_+$ with the desired cut restrictions. The size reading has a positive lower bound over both enlarged sets at that upper face. Choose the target below that minimum. Uniform clustering allows a positive $s_-<s_+$ at which all corresponding readings lie below the target. Add the size reading minus its target to each test on this band. At the initial exact locus straight interpolation with $s-(s_-+s_+)/2$ gives the same nonzero signed degrees up to orientation, by slicing. The strict inequalities on the two faces ensure continuation for every clopen piece as above. These are separate choices of size reading.

## 3. Keeping both diagonal equations on a single continuum

Now keep $F=0$ exactly. For an arbitrary fixed $1<T<\infty$ and $0\le t\le T$ impose
$$
 D=-r((1-t)A+tB),\qquad r>0.                                      \tag{1}
$$
For every sufficiently small closed band $[s_1,s_2]\subset(0,s_+]$ **one compact connected set of solutions covers the full rectangle** $[s_1,s_2]\times[0,T]$ in $(s,t)$. The result is local in the same cells of §1. These families need not be graphs of functions.

Indeed $|A|^2+|B|^2=|q+k|^2$ ensures uniform clustering. Full collapse is impossible on a fixed positive band, so $|A|=|B|$ is bounded below on the closed $F=0$ locus there. With $A\perp B$ this bounds $r$ above. Its zero limit is excluded by square exclusion once collisions are checked. The equations for consecutive collisions are
$$
 Y=Z:\ D=-A+B,\quad Z=W:\ D=A+B,\quad W=X:\ D=A-B,\quad X=Y:\ D=-A-B.
$$
The first two have positive $B$ coefficient and the third has coefficient sum zero. In (1) the $B$ coefficient is nonpositive and the sum is strictly negative. Thus these three are excluded, and the last is impossible with the long gap $\epsilon>3/4$ and positive small $s$. Indeed $X=Y$ would make the short span zero or one. Opposite collisions also force adjacent collisions. The sight product is $(1+rt)|B|^2/2>0$, hence the same cuts apply.

Use the four real readings $(F,D+r((1-t)A+tB))$ in the three fixed-spacing variables and $r$. At $t=0$ division of the last complex reading by $A$ and elimination of $r=-\operatorname{Re}(D/A)$ give exactly the degree on $E_-$ up to a common sign. Division is orientation preserving, and elimination is translation in the extra coordinate. This is the same local reduction used for the signed calculation. The degree is nonzero. Apply the compact component argument of §1 to the rectangle.

On this whole set the two projections divided by $|A|^2$ are
$$
 \frac{D\cdot A}{|A|^2}=-r(1-t),\qquad
 \frac{D\cdot B}{|A|^2}=-rt.
$$
The first reading is strictly negative at $t=0$, zero at $t=1$ and strictly positive for $t>1$. This is a real sign reversal on **one connected set with both diagonal equations exact**. The other reading is strictly negative whenever $t>0$. The sum is $-r$, so the two zeros cannot coincide in this construction. The angle is measured relative to the moving orthogonal basis $A,B$, from $-A$ toward $-B$. It increases continuously from zero through $90^\circ$ toward $135^\circ$ as $T$ grows. For every fixed endpoint angle below that limit one can cover the whole sector up to that angle with uniform positive separation. We assert no uniform bound as the endpoint tends to the limit.

For example, taking $T=2$ gives normalized readings $(-r,0)$, $(0,-r)$ and $(r,-2r)$ at $0,1,2$, respectively. Each $r$ belongs to its own configuration. The example diagram uses one fixed coefficient for illustration and does not claim a continuous selection on a given curve.

**Compatibility with §2.** At fixed spacing attach (1) to $L\cup T$. It meets that union exactly in $E_-$. Give a clopen piece of the combined space the charge $\mu$ of its part of $E_-$. A piece of nonzero charge covers all $t$ in (1) and has essential direction on its part of $L\cup T$, by the same cancellation proof. Follow nested nonzero pieces as in §1. The limiting component meets every $t$ by compactness, and its part of $L\cup T$ still has essential direction by extension to a neighborhood. Inside it there is a connected subset of (1) covering all $t$. Take such continua in the nested clopen pieces by §1 and pass to a Hausdorff limit. Thus the two relaxed crossings and a turn with both diagonal equations exact can be situated in one component of their union. No common zero on their intersection has been deduced.

### Prescribing the physical length exactly

The same conclusion holds at **every sufficiently small fixed physical diagonal length** $\ell>0$. More generally, one connected set covers $[\ell_1,\ell_2]\times[0,T]$ for every sufficiently small positive closed length interval. For a fixed length use a one-point length interval and apply the argument directly. We make no assertion that taking a level set of an already chosen continuum preserves its connectedness.

On the upper spacing face the minimum of $|A|=|B|$ over the full exact diagonal locus in the closed long-gap class is positive, even allowing the collision $W=X$. Indeed zero diagonals force full collapse in cyclic order. Choose $\ell_2$ below this minimum. On a sufficiently low positive spacing face $|A|<\ell_1$ uniformly, by $2|A|^2=|q+k|^2$. In the intervening band add the reading $|A|-\ell$ to the four readings for (1), treating $s$ as an additional variable. On the face $t=0$ homotope this last reading to the centered spacing reading, with strict signs preserved on the two ends. Slicing at the central spacing gives the nonzero negative degree from §1. Compactness and the component argument now apply over the length and direction rectangle. This also permits using the fixed-length versions of both relaxed sets in the preceding compatibility argument.

At a fixed length, take $T=2$. The two endpoints of the parameter range have opposite strict signs with the exact same diagonal length. Throughout the continuum all adjacent distances have a common positive lower bound depending on the curve and the chosen length. In fact the coefficient sum in (1) prevents the adjacent collisions independently of the value of $\ell$ in the allowed band, with $X=Y$ separately excluded by the short order.

There is a direct separation estimate for $0\le t\le2$. Put $a=r(t-1), b=-rt$, so $D=aA+bB$. The vectors $2(Z-Y)$ and $2(W-Z)$ have $B$ coefficients $b-1$ and $1-b$, giving lengths of the corresponding sides at least $\ell/2$. For $2(W-X)=(1-a)A+(-1-b)B$ observe that
$$
 2(1-a)+(-1-b)=1+r(2-t)\ge1.
$$
Cauchy–Schwarz gives $|W-X|\ge\ell/(2\sqrt5)$. For $X-Y$ take $0<\delta<1/4$ so parameter differences below $\delta$ give chord lengths less than $\ell$. Since $|W-Y|=\ell$, the span $x-y$ lies in $[\delta,1/4]$. The minimum chord length on that compact range of gaps is positive by injectivity. This is the only side in this estimate requiring the curve's modulus and inverse separation.

The signed coordinate that changes here is the projection along $A$. Away from the original bisection it differs from the side comparison, since $|q|^2-|k|^2=D\cdot(A-B)$. In particular the sign change does not allow reusing the bisection identity off its zero set.

### The only possible collision in the remaining half turn

There is a useful dichotomy at **each** small fixed $s$ in the same localized cell. Either one compact connected set with both diagonal equalities exact and $D\cdot B\le0$ joins $E_-$ to $E_+$ with all marks distinct, or **each sign** has a connected compact set reaching a collision $W=X$. The two collisions in the latter case need not agree.

Indeed use the closed half circle
$$
 D=R(-\cos\phi\,A-\sin\phi\,B),\qquad 0\le\phi\le\pi,\quad R>0.
$$
Allow adjacent coincidences for this argument only. The coefficient list above leaves just $W=X$ at $\phi=3\pi/4$, $R=\sqrt2$. The excluded $X=Y$ face cannot occur in the short order. The same sight estimate, long-arc integer and cuts work even at $W=X$, since $Z$ remains separate from both endpoints. Both diagonals stay bounded away from zero at this fixed spacing and $R$ stays bounded above and below. The extended set is compact.

If no component meeting $E_-$ meets either $E_+$ or the collision set, clopen separation isolates all of $E_-$ away from both. Degree continuation on that piece is valid all the way to $\pi$ because the piece misses the boundary. It would carry the nonzero initial degree to an empty fiber. Thus such a component must meet one of the two targets. Starting at the other end gives the same conclusion for $E_+$, using its opposite nonzero degree. If the distinct crossing fails, both components obtained this way meet the collision set. At such a contact $Y,Z,W$ are a genuine isosceles right triangle with right angle at $W$, and $z-y=s$ since the last short gap has vanished.

The same dichotomy holds for a sufficiently small prescribed diagonal length by the extra reading above, with $z-y$ then free at collision. This identifies the first boundary where uniform protection can fail. Even the disjoint-from-collision branch of this dichotomy keeps the original bisection only at the two ends. Requiring it on the whole crossing is the simultaneous problem.

## 4. Selecting the widening order and its landing point

At $t=1/2$ put $h=r/2$. Then
$$
 D=-h(A+B),\qquad 2(X-Y)=(1-h)(A+B),\quad 2(W-Z)=(1+h)(A+B).
$$
We need $0<h<1$. A priori the bisector direction of §3 could have $h>1$, interchanging the ends of the outer side.

**The total local degree for $h>1$ is zero.** On that portion continue the first reading of $F$ to $|B|^2-\lambda^2|A|^2$ for $\lambda\ge1$, leaving the lifted angle test and the equation for $D$ unchanged. Then $B=\sigma i\lambda A$ when $A\ne0$. We still have $|A|^2+|B|^2=|q+k|^2$ and the sight product is $(1+h)|B|^2/2$. The same integer, shrinking and cut arguments apply. No adjacent collision is possible by orthogonality and comparison of the coefficients of $A,B$. At $h=1$ the equation forces $X=Y$, impossible in this order. On a fixed band $h$ is bounded since otherwise $A,B$ both tend to zero. If $\lambda$ were unbounded then $A$ would tend to zero. In the limit $Y=W$ in the short arc forces $Y=Z=W$ and $D=B$, inconsistent with $D=-hB$ unless all four collapse. These observations give a compact continuation to an empty terminal face even in the localized cell. This proves the assertion.

It follows from §3 and additivity that $0<h<1$ carries nonzero degree at each such spacing. Apply §1 again with parameter $s$ alone. This produces connected crossings of every small band entirely in the widening order.

**Choosing the landing.** In one fixed cell choose an upper spacing $s_0$. Let $C_j$ be any widening crossing from $b_j\downarrow0$ to $s_0$. Take a subsequence of the lower endpoints converging to a point $p_0$ by compactness and uniform clustering. This suffices for §§5–7. We do **not** assume that the landing equals the point selected by the nested degree cells, nor that crossings from an arbitrarily specified smaller cell must extend to $s_0$.

At $p_0$ use a short lifted chart, with incoming and outgoing arms. Trim a crossing through its low member to the part with all four parameters in any fixed small closed chart interval about $p_0$. The component through the low member meets an end of the chart. Otherwise compact clopen separation inside the truncation disconnects the original crossing. Its high member cannot fit into such a chart for sufficiently small intervals, by the positive lower bound on the diameter at $s_0$. This works for unequal arm lengths in parameter, including first exits from a disk. Since $x-y<1/4$, the marks in the chart are linearly ordered $Y,Z,W,X$.

Choose an orthonormal frame for each trapezoid, allowing reflection. Write $p_0=0$ and let $H=|A|/\sqrt2$. For some real $a,b$ we have
$$
\begin{array}{ll}
Y=(a,b-(1-h)H/2), &X=(a,b+(1-h)H/2),\\
Z=(a-H,b-(1+h)H/2), &W=(a-H,b+(1+h)H/2).
\end{array}
$$
In particular the diameter is at most $2H$. Both middle vertices see the two outer ones at acute angles, with sight product $(1+h)H^2$. The triples $Y,Z,W$ and $Z,W,X$ also have acute middle angles, with product $h(1+h)H^2$.

## 5. A quantitative obstruction at one isolated scale

Let $R>0$ be small. Stop each initial arm of $p_0$ at its first exit to radius $R$. Suppose for some unit vectors $e_-,e_+$ and error $\eta$ that
$$
 \Delta=|e_--e_+|/2>0,\qquad 0<4096\eta\le\Delta^2,\qquad
 |P-|P|e_\pm|\le\eta R                                             \tag{2}
$$
for each point on the respective stopped arms. Directions and error may vary with $R$. There is no condition on the remaining curve. For this test we measure arm parameters outward from the tip.

**Necessary returns.** Before the two first exits, there must be at least
$$
 N=\left\lfloor\frac{1}{40\eta}\right\rfloor
$$
separate returns from radius at least $0.8R$ to below $0.6R$, counted across the two arms. In each of the $N$ successive steps at least one arm must improve its previous nearest distance to one of two fixed centers on that arm. The statement allows an arbitrary number of other radial folds. In particular infinitely many scales satisfying (2) with fewer than $N$ returns are impossible.

### Comparing the outer and inner radii

Write $M$ for the largest mark radius. Consider a member on the stopped arms with $M\ge 2R/5$. For $u,v\ge0$ the identity
$$
 |u e_--v e_+|^2=\Delta^2(u+v)^2+(1-\Delta^2)(u-v)^2
$$
bounds each cross-arm distance below by $\Delta$ times the larger radius minus $2\eta R$.

If there are two marks on each arm, both diagonals cross arms. Thus
$$
 \sqrt2 H\ge (2\Delta/5-2\eta)R,\quad
 H\ge\Delta R/4,\quad 2\eta R^2\le H^2/128.
$$
Write $[P,Q]$ for a determinant about the tip. Two marks on one arm satisfy $|[P,Q]|\le2\eta R^2$ by replacing them one at a time by their radial models. In the displayed frame of §4,
$$
 [Y,Z]=H(b-C),\quad [X,W]=H(b+C),\quad C=(1-h)H/2+ha.
$$
Thus $|b|,|C|\le H/128$ and $a\le H/32$, since $C$ is a convex combination of $H/2$ and $a$. An outer radius is at most $|a|+|b|+(1-h)H/2$, and an inner radius is at least $H-a$. Splitting at $a=0$ gives
$$
 \max(|Y|,|X|)+H/3 < \min(|Z|,|W|).                               \tag{3}
$$

In every other allocation there are three consecutive marks on one arm. In the frame of §4 let the two orthogonal unit axes be $u,v$ with $W-Z=(1+h)Hv$. Their components transverse to the model ray of this arm satisfy $|v_\perp|\le2\eta R/H$ and $|u_\perp|\le4\eta R/H$ using $Y-Z$ or $X-W$. Hence $H\le\sqrt{20}\eta R$. A fourth mark on the opposite arm would give a cross-arm distance at least $(2\Delta/5-2\eta)R>2H$, impossible. Thus all four lie on one arm. The tip itself may be assigned to either incident arm for these estimates.

### The first-exit grid and the winding test

Put $\rho_j=(4/5+8j\eta)R$ for $0\le j\le N$. For step $j\ge1$ trim the crossings of §4 to the two first exits at $\rho_j$. At the high member only $Y$ or $X$ can meet an exit by parameter order. Equation (3) excludes a split. All four marks therefore lie on one arm, say with model direction $e$, and
$$
 |Z|\ge\rho_j-\sqrt2 H>\rho_{j-1}.
$$
Here $|Z-X|=\sqrt2H$ and $|Z-Y|=\sqrt{1+h^2}H$. By connectedness the $Z$ parameters sweep from arbitrarily near the tip to beyond the preceding first exit on this arm. To be precise, first choose the low member sufficiently near the tip for all nearest marks specified below on either arm. Then use the arm of the high member.

Close the two arcs stopped at $\rho_j$ by a circular return on that radius. Use the centers
$$
 c_\pm=R e/2\ \pm\ i(\Delta R/32)e.
$$
The windings of this loop about them differ by one in absolute value. Indeed deform each stopped arm to its radial model by straight interpolation. Its moving exit can be joined to the original exit in the outer annulus with short segments. These deformations miss the centers by (2) and the ray distance bound. On each ray interpolate the radial parameter to a monotone one. The segment between the centers now crosses just the one ray, once and transversely.

Suppose that for both centers the minimum distance along the chosen arm up to the preceding exit is unchanged up to the current exit. Take a minimizing mark for each on the preceding portion. These are also minimizers relative to the current loop. Testing a mark at radius $R/2$ gives a distance at most $(\Delta/32+\eta)R$. The opposite arm is farther by the ray bound applied at $R e/2$, and the return is farther as well. The two nearest marks have radii in
$$
 [2R/5,\ R/2+2(\Delta/32+\eta)R]\subset [2R/5,3R/5).
$$
Both are therefore swept in role $Z$.

For each configuration replace the short arc $Y$ through $Z,W$ to $X$ by the straight chord $YX$. The winding of this modified loop about $Z$ is constant on the connected crossing. The unchanged parts miss $Z$ by injectivity and the return radius. The chord misses it by the acute sight product. The replacements depend continuously on the parameters, for example by parametrizing each piece on a fixed interval.

At either nearest mark we may slide the winding reference from $Z$ to its center. Indeed the other arc points miss that segment by minimality. To check the chord, put $v=Y-Z,w=X-Z,c'=c_\pm-Z$. Nearest distance gives $2c'\cdot v\le |v|^2$ and $2c'\cdot w\le |w|^2$. A hit $\lambda c'=a'v+(1-a')w$ with $0\le a',\lambda\le1$ would imply $a'<1/2$ and $1-a'<1/2$ by taking the two dot products and using $v\cdot w>0$.

The replacement also preserves the winding about the center in question. For one arm the subarc and chord lie in its strip, away from the center. For a split, (3), $H\ge\Delta R/4$ and the nearest upper bound put both outer radii strictly below $R/2$. Deform both subarcs toward their radial models as before and move the chord endpoints with them. The chord stays inside radius $R/2$, and the arms avoid the center throughout. Straighten the two radial portions by interpolating radii, leaving a triangle inside radius $R/2$. Its winding is zero. Thus at both nearest marks the same constant would equal the two different original windings. This is impossible.

Consequently at least one running minimum strictly decreases on this step. Its new minimizer is below $0.6R$ and occurs after the first visit to $\rho_{j-1}$ and before the first visit to $\rho_j$. The intervals used on each arm have disjoint interiors. This proves the count. In particular $\Delta=1,\ \eta=1/4096$ requires at least 102 returns.

**Why the record condition matters.** Connectedness up to a high $Z$ alone does not cover the entire stopped arm. A later fold before the exit may come closer to a center. Preserving this possibility is necessary in the proof.

## 6. Two limiting directions and a more general turning test

We give an additional result allowing unrestricted radial backtracking. Suppose that on each of two fixed local arms and at every sufficiently small $R$ a unit vector $e_\pm(R)$ satisfies
$$
 |P-|P|e_\pm(R)|\le R/4096\qquad (|P|\le4R) .                       \tag{4}
$$
This applies to all visits on these arms. If even arbitrarily sparse scales also have the **separated** estimates (2) up to first exits, we obtain a contradiction. In particular two distinct limiting directions are excluded. For that case choose the limiting directions for (2) and shrink the scale until the requested accuracy holds. The directions in (4) may also rotate without limits.

First, no mark can be the tip on a sufficiently small crossing. If it is $Y$, look at $Z,W$ on the same arm. Their distances from $Y$ are between $H$ and $\sqrt2 H$ and their angle there is at least $\pi/4$. At $Z$ use $W,X$ at distances between $H$ and $2H$, with angle $\pi/4$. At $W,X$ use the reversed list. Condition (4) at $R=H$ forbids each such pair. The argument remains valid in a noncollapsed limit with $0\le h\le1$.

Trim as in §4 to a small fixed chart. The arm assignment is constant on each trimmed connected crossing. Pass to a subsequence with the same assignment. On its high face every role stays uniformly away from the tip in parameter. Otherwise a limit with one mark at the tip and another at a fixed chart endpoint would violate the preceding argument. In particular each role covers a punctured initial interval on its arm. Whenever one such role approaches the tip the other marks converge there too. These claims follow by compactness on the fixed chart, including $h=1$ in limits. If there are two marks on each arm, trim once more to the first exits at a scale (2) small enough. A high member is impossible by (3).

In all remaining assignments select a consecutive triple on one arm, either $Y,Z,W$ or $Z,W,X$. Its middle sight product is strictly positive. We give details of the winding argument because the direction of a folded arm may turn. Use the radial straightening from [the single-arm winding test](bend-barrier.md), §6. With $\delta=1/4096$ interpolate the directions in (4) at consecutive dyadic radii and normalize. At each radius $r$ both adjacent model vectors are within $2\delta$ of an actual unit direction there. Thus the interpolated unit vector $u(r)$ is within $4\delta$ of every such direction. For $R/2\le r\le2R$ we have $|u(r)-e(R)|\le6\delta$ on this arm. The radial rotation $P\mapsto P/u(|P|)$ fixing zero is an orientation-preserving homeomorphism, by extension constantly outside the chart and isotopy using a continuous argument on the radius interval. The arm in these coordinates lies in $|\Im z|\le\Re z/16$.

Close the arm at a fixed small first exit along the outer circle and then the negative axis in the rotated plane. Use the inverse image of the return in the original metric. Take the parameter chart for the crossings strictly inside this arm interval. For small $R$ use original centers $R e(R)\pm i(R/4)e(R)$. Nearest marks have radii between $0.7R$ and $1.4R$ by comparison with a mark at radius $R$. Both occur as the middle mark of the chosen triple on one crossing by the coverage just proved and inverse continuity.

For the triple at either nearest mark let $M$ be its largest radius. The transverse estimate of §5 with $R=M$ gives $H\le\sqrt{20}\delta M$ using (4) on this arm alone. Thus $M<1.5R$ and each chord point is within $14\delta R$ of the nearest mark. Its radius lies in $[R/2,2R]$, and its direction differs from that of the nearest mark by at most $56\delta$ by normalizing the two vectors. The nearest direction differs from $e(R)$ by at most $2\delta$. After radial rotation the chord is within the same convex cone $|\Im z|\le\Re z/16$ as the arm, by the bound $64\delta$ on unit direction error. The centers lie outside this cone on opposite sides, with transformed imaginary parts of absolute value above $0.24R$. The segments to the centers stay in the shell with positive transformed real parts and miss the return. The two windings differ by one by straightening the rotated arm inside the cone. The chord replacements preserve winding about the appropriate centers by convexity there. Apply the nearest-point argument of §5 in the original metric using the acute middle angle of the triple. Constancy again contradicts the two windings.

## 7. One graph at a common limiting direction

Suppose both arms at $p_0$ have the same limiting direction, taken horizontal toward positive depth, and one is a Lipschitz graph with constant at most $m$ for some $0<m<\sqrt2-1$. The other arm may fold. Condition (4) holds, so the no-tip, coverage and single-arm portions of §6 force exactly two marks on each arm. Reverse the entire traversal once if needed to put the graph on the incoming arm. This sends $(Y,Z,W,X)$ to $(X,W,Z,Y)$ and preserves $D=-h(A+B)$ since $D$ and $A+B$ both negate. Fix this convention. Reflect vertically if necessary to put the other arm above the graph $g$ by connectedness. Thus $Y,Z$ are on the graph, $W,X$ above it, $q_x<0$ and $|q_y|\le m|q_x|$.

**Orientation.** If $B=iA$, both $A$ and $iA$ go from the graph to above it. Hence $A_y>-m|A_x|$ and $A_x>-m|A_y|$, implying $A_x+A_y>0$. Yet $2q=A-B-h(A+B)$ gives
$$
 A_x+A_y=\operatorname{Im}(A+B)=2(q_x-hq_y)/(1+h^2)<0.
$$
Consequently $B=-iA$.

**The cap map.** We use the [graph argument](landing-cap.md), §§4–6, for the following precise fact. Extend $g$ constantly off the local interval. For any two extended graph points $U,V$ let
$$
 G(U-i(V-U))=V-i(V-U).
$$
This defines a bi-Lipschitz area-preserving plane homeomorphism fixing the graph. Under square exclusion $G^{-1}$ sends every sufficiently near point of the closed thin side into that closed side. Here the thin side is the Jordan component trapped near the tip in the cone $|y|\le m x$, on the upper side of the graph.

We recall the proof to specify its hypotheses. With $u,v$ the graph depths, $w=u-v$, and $b=g(v)-g(u)$, the inputs and outputs are $(u+b,w+g(u))$ and $(v+b,w+g(v))$. Their horizontal row maps at fixed height have secant slopes $1+a'-b'+a'b'\ge1-2m-m^2$ for graph slopes $a',b'$, and are onto by the constant extensions. Their Jacobians agree almost everywhere, giving the homeomorphism and area assertion by the Lipschitz change of variables formula. Both vertical clearances differ from $w$ by at most $m^2|w|$. Thus the upper side is preserved and depth strictly decreases there.

The image of a sufficiently short punctured upper arm avoids the curve. Otherwise $w>0$ and both graph partners are genuine. Indeed $v\le0$ would give $w\le m(v+b)\le m^2w$ at the image, impossible. This would be a positive square. The image therefore lies in one Jordan component. If it lies on the thin side, all sufficiently near points of the closed thin side map into that side. To see this, use a small neighborhood with both Jordan components connected there, by Jordan–Schoenflies. The thick part misses the image boundary and contains a fixed point of the negative horizontal ray. Its inverse is therefore entirely on the thick side. Cutting the local closed thin side by $x\le a$ gives a compact cap shrinking to the tip as $a\downarrow0$. This cap would map into itself by the depth inequality, missing an interior thin-side point on the face $x=a$ and a relatively open neighborhood of positive area, impossible. Hence the image of the upper arm is on the thick side. Now the thin part of such a small neighborhood misses the image boundary. It has a point with inverse in the thin component just above a fixed punctured graph point. Connectedness and closure give the asserted inverse inclusion.

**The step supplied by the actual trapezoid.** Write $X^*=Y-iq$, $W^*=Z-iq$. Then $G(X^*)=W^*$ and substitution gives
$$
 L=X-X^*=-hA,\qquad W-W^*=iL.
$$
Write $L=(x,y)$. Both $A$ and $-iA$ start at the graph and end above it, so
$$
 y<m|x|,\qquad -x<m|y|.
$$
To produce $W$ as the output instead of $W^*$, let the two graph points move by $u(1+ia)$ and $v(1+ib)$, respectively, with $|a|,|b|\le m$. Subtraction gives
$$
 (1+b)v-au=-y,\qquad bv+u-v=x,\qquad
 J_0=1-a+b+ab>0,\qquad J_0v=ax-y.
$$
The inverse step is
$$
 G^{-1}(W)-X=(-bv-y,\ x+v),\qquad J_0(x+v)=(1+b+ab)x-y.
$$
Put $C=1+b+ab$. We have $C>m$ and $Cm<1$, by $1-2m-m^2>0$ and $m(1+m+m^2)<1$. On the closed cone $y\le m|x|,\ -x\le m|y|$ the last numerator is positive except at zero. For $x\ge0$ this follows directly. For $x<0$ we need $y<0$ since otherwise $-x\le m^2(-x)$, and then $Cx-y\ge(1-Cm)|y|>0$. By compactness with $|L|=1$ and homogeneity there is a fixed $k>0$ such that the vertical gain strictly exceeds $k$ times the absolute horizontal displacement.

Fix a small compact cap of the closed thin side. For small $r>0$ maximize
$$
 \Phi_r(\xi,\nu)=\nu-k|\xi-r|
$$
there. The common limiting direction gives $|\nu|=o(\xi)$ uniformly in the cap near zero by the thin-side description in arbitrarily narrow cones. Shrink the fixed cap so $|\nu|\le k\xi/8$ throughout. Testing $(r,g(r))$ puts every maximum strictly between depths $r/2$ and $2r$. It cannot be an interior point or a graph point, as a small vertical increase is available there. It is therefore on the upper arm. Use coverage in role $X$ and convergence from §6. For small $r$ the associated $G^{-1}(W)$ belongs to the fixed cap by the inverse inclusion and continuity. It strictly improves $\Phi_r$ by the gain inequality. This contradiction excludes one graph at a common limiting direction.

## 8. Two triangle tests over a common chord

Here is an additional consequence of the cancellation argument in §2. It concerns the degree cells of §1 and does not require choosing the landing in §4. Reflect the coordinate frame once if necessary so the exact equation is $B=iA$. Replace the two axes of §2 by the two halves of
$$
 B/A=i+\xi,\qquad \xi\in\mathbb R,\qquad D\cdot B=0.
$$
Use the continuous lift of the target angle anchored at the selected exact angle. The ratio is $\sqrt{1+\xi^2}\ge1$, and $|A|\le |A-B|=|q+k|$ ensures clustering, since $B$ is then small as well. The collision, compactness and sight arguments still apply. At the origin the same test coordinates as in §2, with the new target length ratio and lifted angle, give the same degree up to a common sign.

Fix a sufficiently small positive parameter gap $g=x-z$ as in §2. Normalize each chord continuously by an orientation-preserving similarity in the chosen frame so $Z=-1,\ X=1$. Put
$$
 a=\xi/(1+\xi^2),\quad b=1/(1+\xi^2),\quad d=\operatorname{Im}(-D/B).
$$
Then
$$
 Y=-a+i(d+b),\qquad W=a+i(d-b).
$$
The direction of $P=d+ia$ on a compact connected set is essential by exactly the two half-plane argument of §2. Its imaginary part has the sign of $\xi$ and vanishes only at $\xi=0$.

Apply [the equal-height pair lemma](../SquarePeg/ChordSplit.lean) to this direction with height equal to the real lifted parameter $z$ of the chord start. It gives one compact connected family $K$ of pairs of configurations with the same $z$ and essential relative direction $P_1/|P_1|$ divided by $P_2/|P_2|$. Within each pair the two configurations have the same $x=z+g$ also, so these are the very same marked chord, with one common normalization. Different pairs may use different chords.

Move $Y$ along the actual boundary between the two $Y$ parameters of a pair, and $W$ between the two $W$ parameters, by simultaneous linear interpolation in parameter. Throughout, $Y$ precedes $Z$ and $W$ is strictly between $Z$ and $X$ in the short chart. Compactness of $K\times[0,1]$ gives one positive separation for the entire motion. Define the complex errors
$$
 U=-i(Y-i),\qquad V=i\overline{(W+i)}.
$$
At either endpoint $U=d+b-1+ia$ and $V=d-b+1+ia$. For **every continuous real weight** $f$ on the motion,
$$
 (1-f)U+fV=0                                                     \tag{5}
$$
somewhere. At each end the weighted reading differs from $P$ by a real multiple of $b-1$. Straight interpolation to $P$ avoids zero because $a=0$ implies $b=1$. Thus the ratio of endpoint directions is still essential. If the reading never vanished, its direction during the motion divided by its terminal direction would deform that essential ratio to the constant one, impossible.

In fact take the compact set of motion points that solve (5) for some weight in $[0,1]$. It still answers every continuous weight request on the original motion with values in that interval. Choose a minimal compact subset with this property using compactness of the closed witness sets for decreasing chains. It is connected, since if split into two closed pieces their failing continuous requests could be pasted by a scalar cutoff. This is the [compact selection argument](../SquarePeg/ForceComponent.lean) with a single request.

On this connected subset the constant requests zero and one give the two actual triangle contacts $Y=i$ and $W=-i$. If the errors never vanish together the witness weight is unique and varies continuously by compactness of its graph. It covers $[0,1]$. The value $1/2$ forces $\operatorname{Re}Y=\operatorname{Re}W$ and $\operatorname{Im}Y=-\operatorname{Im}W$, so perpendicularity and one bisection return. The length equality need not return there. The two triangles may occur over different chords. Taking the same weight for every pair does not give both triangles on a single chord.

## 9. Scope, checks and next test

| Claim | Evidence |
|---|---|
| Essential endpoint quotient forces a zero, including deformed endpoint directions. Equal-start pair selection with the unadjusted endpoint test. | Lean, using the existing equal-height lemma |
| Coordinate projections during the exact turn, side identities, ray separation, determinant budget, inward gap, cone gain and inverse increment | Lean algebra and scalar implications |
| Degree continuation, essentiality from cancellation, winding, placement on genuine arms, the return count and the cap application | Paper proofs |
| One family joining the signs with $D\cdot B=0$ and $B=\sigma iA$ throughout, or a square for an unrestricted Jordan curve | **Open** |

[FoldedRays](../SquarePeg/FoldedRays.lean) contains 20 new declarations in the [focused audit](../scripts/lean/ContactChecks.lean). Its hypotheses make the distinction between the topological inputs and the formal calculations explicit.

The next geometric test is whether the return records in §5 can continue indefinitely on two disjoint arms. In the common-direction case with both arms folded, the missing input is a replacement for the graph inverse step in §7. At the level of §8, a zero at the same pair and time for the two unweighted errors would already give a positive square.

Research review combined the degree, connector and turning roles, with separate geometric attempts on the cusp and oscillating cases. Independent checks of the inverse increment and folded-arm comparison identified the uncovered tail at a single scale. The grid of new minima keeps that obstruction explicit. The ten planned roles were grouped into working and review passes. No independent full formal verification of the paper topology was performed.
