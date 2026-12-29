# Exact right triangles on the two arcs between acute supports

December 28, 2026 · Paper continuation of [the three-anchor argument](graph-cap.md#8-a-graph-free-test-using-any-finite-set-of-marks).

**Result.** Suppose a square-free Jordan curve has two distinct points $D,E$ at each of which the entire curve is contained in a closed angle of width **strictly less** than $\pi/2$. On **each** of the two open arcs between $D,E$ there is one connected family of genuine right-isosceles triangles with the following properties.

- The right vertex and one acute vertex lie on the chosen arc, in a fixed strict order. Each of these two vertices separately visits the entire open arc.
- The remaining acute vertex visits the entire other open arc. The missing square corner is strictly inside throughout.
- For every prescribed point of the chosen arc there is a compact connected subfamily straddling that point, from its occurrence as right vertex to its occurrence as acute vertex. Side length and distance of the missing corner from the curve have positive minima on this subfamily.

The signs of rotation in the two families obey a common parity law. Section 5 links them by exact configurations at the same prescribed marks.

## 1. Conventions and compactness

Give the curve its positive orientation. Call the positive arc $E\to D$ the arc $T$, and call the other one $J$. Parametrize **both** from $E$ to $D$ by $[0,1]$, using $T,J$ also for these maps. Without their endpoints the arcs are disjoint. Write $\epsilon_T=1,\epsilon_J=-1$ for their orientation signs. Write $\rho$ for signed distance, positive in the bounded domain $\Omega$.

We study ordered triples of actual marks $X,Y,Z$ satisfying
$$
 F=X-Y-i(Z-Y)=0,\qquad W=X+Z-Y\in\Omega.
$$
Thus $Y$ is right and $X,Y,Z,W$ are the square in positive geometric order. The ordered side chart $(Y,Z)$ has predictions $(X,W)$, while $(X,Y)$ has predictions $(W,Z)$. We use the six words $I_1I_2I_3$ in $T,J$ using both letters, with $X=I_1(x),Y=I_2(y),Z=I_3(z)$.

The following checks apply also to limits of roots in the closed parameter cube.

1. Equality of any two genuine vertices forces $X=Y=Z=W$. In particular $X=Z$ gives $(1-i)(Z-Y)=0$. Because both letters occur, total collapse requires all parameters to be zero, or all to be one.
2. At a positive-size limiting root, $W$ belongs to the closed domain. A genuine vertex at $D$ or $E$ would have two nonzero perpendicular neighbor vectors in an angle of width less than $\pi/2$, which is impossible. The closed domain lies in those angles by convexity.
3. A positive-size limiting root with $\rho(W)=0$ is a square and is excluded. Thus every other limit remains in the open cube with $\rho(W)>0$.

Consequently each coordinate projection on a word's roots is proper over $(0,1)$. Whenever one coordinate tends to an end, the other two tend to the same end. For every repeated letter the order of its two parameters is a clopen label on the roots.

## 2. Localized degree without transversality

Use the Brouwer degree of
$$
 (\Re F,\Im F,\lambda-t)
$$
in the oriented variables $(x,y,z)$ for $0<t<1$, restricting to the open cube, $\rho(W)>0$, and optionally a specified strict order of the repeated letter. Here $\lambda$ may be any of $x,y,z$, or any convex combination of them. The zero set is compact in the specified open region by §1, uniformly over the simplex of combinations and over every compact range of $t$ in $(0,1)$. Take the degree on a bounded open isolating neighborhood with closure in the region. Excision makes the choice immaterial, with degree zero for the empty set. Homotopy invariance makes the integer independent of the coordinate chosen and of $t$. Write $\mu_{I_1I_2I_3}$ for this integer without the order restriction. Its reduction modulo two is the localized parity. It is the sum of the two restricted degrees by additivity.

**Eliminating a boundary mark.** Let $C$ be one embedded oriented arc, parametrized by $u$, and $V(v)$ a continuous plane path. On a compact isolated part of $C(u)=V(v)$ with $u$ in the open arc, the degree of
$$
 (u,v)\longmapsto C(u)-V(v)
$$
equals $-\epsilon_C$ times the scalar degree of $\rho(V(v))$ on the corresponding isolated part in $v$. Here $\epsilon_C$ compares the parametrization with positive boundary order. It suffices that the selected scalar zeros are relatively clopen and compact inside the parameter interval and that all lift uniquely to the indicated open arc. These conditions hold below by §1 and the continuous inverse of the Jordan parametrization. In particular, changes of the missing sign or an assigned arm at a limiting intersection are excluded, and equality of the two marks on the repeated arm would force total collapse.

To justify the formula, cover the selected scalar zeros by finitely many disjoint isolating intervals with zero-free ends, excluding the other zeros. Shrink their union near the compact set so that $V$ stays in a Schoenflies collar chart of a compact subarc of the open arc. One chart suffices by choosing the subarc to contain all the selected target marks in its relative interior. Use oriented chart coordinates $(q,n)$ with $q$ increasing in positive boundary order, $n=0$ on the boundary, and $n>0$ inside. The local degree is unchanged by replacing the two plane points by their images in this same oriented chart before taking their difference. Indeed the class of the normalized difference on the complement of the diagonal in a disk times itself is determined by its winding on a small circle about a fixed second point. This complement has first homology $\mathbb Z$, as seen by identifying the open disk with the plane and using the difference and second point as coordinates. Both difference maps have winding $+1$ there. Pulling back to the boundary of an isolating rectangle therefore gives the same winding. Use rectangles with the chosen subarc in $u$ and the short isolating intervals in $v$.

In chart coordinates the equations are $q(C(u))-q(V(v))$ and $-n(V(v))$. At the two $u$ ends the first equation has opposite strict signs after shrinking the isolators as above. Deform $q(V(v))$ to a fixed interior coordinate, keeping those signs and the second equation unchanged. The product rule gives the asserted factor $-\epsilon_C$. Replacing $n(V(v))$ by $\rho(V(v))$ preserves the endpoint signs. The scalar degree on each interval is half the difference of the two endpoint signs. In particular all orientation signs disappear modulo two.

For later use, write $[X]$, $[Y]$, $[Z]$ for the signed scalar degrees of the indicated **predicted** mark meeting the curve, with all the word, order and missing-corner restrictions retained. The free scalar variable is the remaining genuine parameter after one parameter is fixed.

| Fixed | Predicted | Free | $\mu$ |
|---|---|---|---|
| $y$ | $X$ | $z$ | $\epsilon_{I_1}[X]$ |
| $z$ | $X$ | $y$ | $-\epsilon_{I_1}[X]$ |
| $x$ | $Z$ | $y$ | $\epsilon_{I_3}[Z]$ |
| $x$ | $Y$ | $z$ | $-\epsilon_{I_2}[Y]$ |
| $z$ | $Y$ | $x$ | $\epsilon_{I_2}[Y]$ |

Indeed place the predicted parameter first, the free one second, the fixed one last. Multiply the elimination sign above by the sign of this permutation from $(x,y,z)$. The complex coefficients of the three marks in $F$ are $1,i-1,-i$, all nonzero and thus orientation preserving as plane multipliers. Eliminating the last equation simply freezes the fixed parameter, by the product rule or a homotopy to that value on a small product isolator.

## 3. The six degrees and the side winding

Denote the six integers by
$$
 a=\mu_{TTJ},\quad b=\mu_{JTT},\quad
 c=\mu_{TJJ},\quad d=\mu_{JJT},\quad
 e=\mu_{JTJ},\quad f=\mu_{TJT}.
$$
The side probe on the ordered pair $(B,U)$ is
$$
 (p,q)=(\rho(B+i(U-B)),\rho(U+i(U-B))).
$$
For one fixed mark $B\in T$ and $U$ moving on $J$ from $E$ to $D$, let $r_{TJ}$ be the signed change of lift in turns relative to the cut on the positive real axis. Define $r_{JT}$ by interchanging the arcs, still moving from $E$ to $D$. Endpoints miss the entire closed first quadrant by the acute angles. Either positive ray computes this same integer. For the positive real ray the crossing contribution is the scalar degree of $q$ where $p>0$, and for the positive imaginary ray it is minus the scalar degree of $p$ where $q>0$. These formulas follow by isolating intervals as in §2 and using the argument on the open half-plane containing the relevant ray. In particular no generic perturbation of the curve is required.

The table in §2 gives
$$
 r_{TJ}=-a+e=f-c,\qquad
 r_{JT}=d-f=b-e.                                      \tag{1}
$$
For example, the imaginary ray in the $TJ$ chart has $Y=B$, $Z=U$ and $X$ genuine on either $T$ or $J$. The two scalar counts are $a,-e$. The real ray has $X=B$, $Y=U$ and $Z$ genuine, giving $f,-c$. In the $JT$ chart the imaginary ray gives $-d,f$ before the minus sign, and the real ray gives $b,-e$. This also proves independence of the fixed mark within its arc.

Let $m$ denote the winding on a positive generator of the ordered-pair cylinder. It is odd under square exclusion by [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340). Apply the rank-two loop of [§8](graph-cap.md#8-a-graph-free-test-using-any-finite-set-of-marks) to $D,E$ and any point $V$ of $T$. Its two marks traverse the curve once in positive order. When $D$ or $E$ is fixed, both predictions cannot be in the closed domain, by the strict angle at that point. The only contributing steps hold $V$ fixed and move the other mark along $J$ from $D$ to $E$.

The step $B=V$ contributes $-r_{TJ}$. For $U=V$ first compute the imaginary-ray count with $B$ moving in the reverse direction $E\to D$. Here $Z=V$ is fixed and $Y=B$ moves, so the second row of the table gives the signed angular count $f-d$. Restoring the loop direction gives $d-f=r_{JT}$. Hence
$$
 m=r_{JT}-r_{TJ}=a+b-2e=c+d-2f.                         \tag{2}
$$
In particular **exactly one of $a,b$ is odd and exactly one of $c,d$ is odd.** Modulo two the $2e$ term is the cancellation of contacts with both acute vertices on $J$, counted from both choices of moving leg. The analogous cancellation for the other arm is $2f$.

## 4. Extraction of connected families and a protected crossing

For an odd word, select an odd order class of its repeated letter. In fact exactly one order class is odd. For $a$ this gives $Y,X\in T$, $Z\in J$ and $X=Y+i(Z-Y)$. For $b$ exchange the two acute names to write $X=Y-i(Z-Y)$ with $X,Y\in T$, $Z\in J$. The same conventions give sign $+$ for $d$ and sign $-$ for $c$ on $J$. No exchange of names is made in the degree formulas.

Here is the compact continuation argument for a selected odd class. Prescribe one coordinate $t$ in a compact nontrivial interval $I\subset(0,1)$. The roots over $I$ are compact. Every relatively clopen piece has a well-defined localized parity on each slice, constant in $t$. Indeed separate it from the complementary compact roots by an open neighborhood and apply excision and homotopy invariance locally in $t$. Equivalently use the full three-variable equations with the last target equal to the slice. Moving this target to a nearby value preserves the localized degree since all selected and excluded roots are separated. Contributions add over a finite clopen partition. An odd piece must meet every slice.

There is a compact connected crossing. In the compact metric root set enumerate the clopen sets, which are countable by a countable base and compactness. Starting with the whole odd piece, successively split by each clopen set, retaining an odd part. The nested intersection meets every slice. It cannot meet two different components, since components in a compact Hausdorff space equal quasi-components and hence can be separated by clopen sets. Take the component containing the intersection.

For precision about exhaustion, let $I_j=[2^{-j-2},1-2^{-j-2}]$, $j\ge1$. On $I_n$ choose a compact connected crossing. Restrict to $I_{n-1}$ and take a connected crossing there, continuing down to $I_1$. The restriction step follows by compact separation. If no component of the intersection touched both faces, a clopen partition separating the faces in that intersection, enlarged by the corresponding lower and upper tails, would disconnect the original crossing. On each fixed $I_j$ use compactness of the hyperspace of nonempty compact subsets of its root set. A diagonal Hausdorff limit yields nested compact connected crossings $K_j$ with all constraints preserved. Their union is connected and the prescribed coordinate covers $(0,1)$. By §1 all other coordinates approach 0 and 1 at the respective ends. Thus each coordinate separately covers $(0,1)$ by connectedness.

For a prescribed parameter $s$ on the repeated arm, write $l<r$ for the two parameters there. A sufficiently large $K_j$ contains a point with $r<s$ and another with $s<l$. On this compact connected crossing the function $(s-l)/(r-l)$ therefore takes values above 1 and below 0. Restrict it to $[0,1]$ by the preceding compact separation argument. The resulting compact connected family has $l\le s\le r$ throughout and reaches both $l=s$ and $r=s$. All genuine vertices remain distinct and $\rho(W)>0$, so the side length and fourth-corner distance have positive minima there. This works for **every** prescribed point of either arm with the same fixed word and strict order for that arm.

## 5. The two arms are linked

Equation (1) gives the additional signed relation
$$
 \kappa=a-c=b-d=e-f.                                    \tag{3}
$$
It has a diagonal interpretation. Fix $X\in T$, vary $Z\in J$ from $E$ to $D$, and put
$$
 Y_*=\tfrac{1+i}{2}X+\tfrac{1-i}{2}Z,\qquad W_*=X+Z-Y_*.
$$
The signed corrected angular count of $(\rho(Y_*),\rho(W_*))$ is $\kappa$. At $E,D$ the adjacent vectors to the two predictions at that endpoint are perpendicular, excluding the closed first quadrant. On the imaginary ray the fourth row of the table gives $a-c$ after reversing the scalar sign. On the real ray exchange $X,Z$, which exchanges the predicted corners, and apply the fifth row to obtain $b-d$.

In particular the two selected rotation signs agree precisely when $\kappa$ is odd. More is true. For the table below a side chart $TJ$ means that the first mark is on $T$ and the second on $J$. A triple presents the imaginary ray in chart $(Y,Z)$ and the real ray in chart $(X,Y)$. We display only the charts having endpoints on different arms.

| Word degree | Imaginary ray | Real ray |
|---|---|---|
| $a$ | $TJ$ | |
| $b$ | | $JT$ |
| $c$ | | $TJ$ |
| $d$ | $JT$ | |
| $e$ | $TJ$ | $JT$ |
| $f$ | $JT$ | $TJ$ |

**Even $\kappa$.** The odd classes include $a,c$ or $b,d$. In the first case use their common chart $TJ$, in the second case $JT$. The selected classes give opposite axes of one ordered side test.

**Odd $\kappa$.** The odd classes include $a,d$ or $b,c$, and exactly one of $e,f$ is odd. The latter class has its right vertex alone on one arm and both acute vertices on the other. This one triple presents both mixed charts, with the right mark common to the two charts. It links the other two classes. In one shared chart the compared rays are opposite. In the other chart they are equal, but their third genuine vertices are on different arms.

**Simultaneous choice on a connected set.** In the even case choose either arm as the common arm. In the odd case take the arm of the right vertex of the linking class. Use the chosen mixed side of each class to prescribe its mark on that arm at the same parameter $t$. In the linking class this prescribes its right vertex for both charts at once.

For each fixed $t$ the remaining pairs of variables for the two or three selected triples are independent. The product degree modulo two is one by the product rule and §2. All roots over compact subintervals are compact by §1. Hence the clopen continuation and nested exhaustion of §4, applied to this product with one common variable $t$, give a **single connected family of tuples** covering that entire common arm. Each triple projection still visits every point in each of its three roles. Every compact subinterval of the common parameter is covered by one compact connected subfamily with positive lower bounds on all the side lengths and missing distances.

For each comparison in a shared chart the other partners are distinct. Equality for opposite axes would require a square at the common pair. For equal axes it would identify the uniquely predicted third corner on two disjoint open arms. Thus the other partners have a fixed strict relative order in their arm on the connected family. In the odd case the two partners of the linking configuration are also distinct by nondegeneracy. No comparison of unrelated partners in opposite charts is needed.

**A more flexible matching in the odd case.** The common mark in each comparison can also be chosen on either arm independently. Choose any coordinate of the linking triple as the main parameter $t$. In each of the other two triples prescribe the coordinate of the chosen side endpoint to equal the corresponding coordinate of the linking triple. Over a fixed compact range of $t$ the linking roots are compact, so these two prescriptions remain a positive distance from both ends. Homotope each prescription linearly to $t$. By §1 the joined root set stays compact throughout. At the end of this homotopy the product parity is one, so it was one at the start. The same continuation proof applies. In particular either comparison can be made at a prescribed mark on $T$, including the apex in §6. If both comparisons use different acute vertices of the linking triple, the two common marks are distinct and can straddle a prescribed point as in §4.

## 6. An obtuse-triangle consequence

In the coordinates of [§8](graph-cap.md#8-a-graph-free-test-using-any-finite-set-of-marks) take $T$ through the apex $A=0$ and $J$ opposite. Use the protected subfamily of §4 with $A$ straddled on $T$. In the positive sign case, at $Y=A$ necessarily
$$
 Z=(-a_0,-t),\qquad X=(t,-a_0),\qquad
 W=(t-a_0,-t-a_0)\in\Omega
$$
with $a_0,t>0$ and $a_0+t<h$. The negative sign case is the reflection in the altitude, with the acute names chosen as in §4. This uses the other genuine mark on $T$, which is absent from the two-prediction strip calculation.

Suppose $J$ stays within distance $b_0<h$ of the base. Then $t\ge h-b_0$. Thus a square follows if $T$ misses the region
$$
 h-b_0\le |x|<h,\qquad 0<-y<h-|x|.
$$
Even when this test fails, the very same compact connected family reaches a configuration with $X=A$ and $Y$ a different point on $T$. The missing corner remains strictly interior. The linked selections and fixed orders above do not prove coincidence of the two mixed side charts or furnish a square for every obtuse triangle.

### A horizontal square with three actual contacts

In the straddling family just obtained, take the two genuine points of $T$ in the convention of §4, so $X=Y+\sigma i(Z-Y)$ and $Z\in J$. At the configuration with $Y=A$, the height of $X$ is strictly smaller than that of $Y$. At the configuration with $X=A$ the reverse holds. The signed height difference therefore vanishes somewhere on this **same compact family**. There $X,Y$ are distinct, $Z$ is vertically aligned with $Y$, and the missing corner $W$ is horizontally aligned with $Z$. The four points form an axis-aligned square. The whole construction keeps the side bounded below, including the configuration with equal heights.

This argument also works with any continuous real function on the upper arc having a unique maximum at $A$, giving equal values at $X$ and $Y$. For instance using the negative distance to $A$ forces two different contacts on a circle about $A$. Different choices can give different squares.

### A test using only the opposite arc at a fixed mark

Use the odd class among $c,d$ with a prescribed $V\in T$. For $c$ put $X=V$ in the original word, and for $d$ put $Z=V$. In either case the other repeated vertex $Y$ is on $J$. One fixed sign $\sigma$, positive in the first case and negative in the second, works for every $V$ and forces
$$
 Y\in J,\qquad Y+\sigma i(Y-V)\in J,\qquad V+\sigma i(Y-V)\in\Omega .
$$
Thus $J$ intersects a copy of itself rotated by $\sigma\pi/4$ and enlarged by $\sqrt2$ about $V$. It suffices to exclude each sign at some mark of $T$, possibly different marks for the two signs, to obtain a square by contradiction. In particular one can test both rotations at the fixed apex. This is a consequence of the paper degree argument. It does not assert that the two intersections must coincide.

The [Lean calculations](../SquarePeg/AcuteReturns.lean) include the horizontal conclusion from a supplied connected family. The local degree, continuation, classification and matching arguments are paper results. See [the transfer analysis](apex-transfer.md) for examples and the independent return tests.
