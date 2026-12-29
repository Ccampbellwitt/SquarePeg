# Small squares near a cusp, near turning arms and without supporting corners

December 28, 2026 · Square Peg research · Paper results with selected Lean proofs

**The unrestricted conjecture remains open.** This note gives three tests. The first two start with two acute supports. The third has no supporting-corner assumption. Throughout, a square means four distinct vertices on the same Jordan curve. A square with one vertex still inside or outside is called a placement.

| Difficulty | New restriction under square exclusion | What would rule it out |
|---|---|---|
| Both arms approach the same direction | A chain of genuine contacts must make a transverse move at least as large as the squared step divided by the depth, at arbitrarily small scales. | Variation smaller than that move on the reachable part of one arm. See [the chain proof](corner-chains.md). |
| Neither arm has a limiting direction | A partner must occur in a particular radial interval and within an explicit angular gap. | Even one sufficiently separated pair of angular bands at each selected end. |
| No two supporting corners | One point requires a sequence of short, sharply bent subarcs on one arm in every sufficiently small accurate two-ray approximation there. Independently, at most four parameters control one end of every global crossing of the opposite sign. | The first condition fails if each point has arbitrarily small such approximations with one suitable mark on each arm. The [finite set theorem](crossing-ends.md) needs no approximation hypothesis. |

## 1. Common direction and arbitrarily many folds

A strict acute support is a point where the whole curve lies in a closed angle of aperture less than $\pi/2$. At the two supports assume for now that both incident arms have the same limiting unit secant from that end. Measure depth $t$ along that ray and transverse height $y$ perpendicular to it.

Here is one consequence of [the chain argument, §§4–6](corner-chains.md). At **each** end allow the arms, in either transverse orientation, to satisfy
$$
 y=-a t^p+o(t^p),\qquad y=b t^p+o(t^{2p-1}),\qquad a,b>0,\quad p>1.
$$
All visits to a given depth must satisfy the estimates. The two arms need not be graphs. The constants, the exponent and the choice of the more tightly controlled arm may vary between ends. **The curve inscribes a square.**

For example at $p=2$ one arm may follow a quadratic to error $o(t^2)$ and the other to error $o(t^3)$. The proof compares contacts on the actual arms. It makes no smoothness assumption on their errors.

The main step is to take a chain, oriented away from its initial end, with consecutive genuine contacts of depths $t_{j-1},t_j$ on one arm. Put $h_j=t_j-t_{j-1}$. Opposite contacts are on the second arm. The small squares have $h_j/t_j\to0$ as $j\to-\infty$. At a positive record of this ratio,
$$
 h_j-h_{j-1}\ge h_j^2/t_j.
$$
The left side is exactly a transverse displacement between an interior prediction and the preceding boundary contact, after choosing the appropriate sign. A boundary exit must travel even farther. The estimate becomes contradictory when the available variation is too small. The companion proof explains the choice of initial end, the quantitative hypothesis, and a version that permits exceptional scales. Every comparison is made at a finite index with positive side. The common direction alone gives no upper bound of the required order on the variation.

## 2. An angular test with no limiting directions

Suppose the curve has two strict acute supports. Work at one, $E$, with positive traversal arriving on $J$ and leaving on $T$. Put $E$ at zero. Write $\beta<\pi/2$ for the aperture there. If the curve has no square, [the order argument](apex-transfer.md#3-one-order-controls-the-entire-arc) forces the following assignment at **one** of the two ends. Every $B\in T$ has a partner $U\in J$ with
$$
 P=B+i(U-B),\qquad Q=U+i(U-B)
$$
both strictly in the bounded domain. Here $T,J$ name the open arcs between the two supports, named anew at each end. This assignment at one end is the opposite order at the other.

### Which scales can be partners?

For $0<\theta<\pi/2$ write
$$
 c(\theta)=\frac{\cos\theta}{1+\sin\theta}
          =\tan(\pi/4-\theta/2).
$$
Every vertex of a square in that angle has radius in $[c(\theta)r,r/c(\theta)]$ about the tip if one vertex has radius $r$. This factor is sharp.

Indeed, if $A,C$ and $R,S$ are the diagonals in cyclic order $A,R,C,S$, then
$$
 R\cdot S=A\cdot C,\qquad
 2|\det(R,S)|=\big||C|^2-|A|^2\big|.
$$
The sum of squared radii is the same on each diagonal. Nearest and farthest can therefore be chosen as opposite vertices. For $a=|A|\le b=|C|$ at these extrema,
$$
 (b^2-a^2)\cos\theta\le2ab\sin\theta.
$$
Solving gives $a\ge c(\theta)b$. Equality is attained with $A,C$ on the bisector and $R,S$ on the bounding rays.

Look at the annulus
$$
 c(\beta)r\le |z|\le r/c(\beta).
$$
Use only this annulus to find the smallest closed subsector containing the boundary there. The closed domain in this annulus lies in the same subsector. At each fixed radius, any point outside it can escape along the circle to a direction outside the original supporting angle and then to infinity. So it is exterior. This argument permits folding and additional visits at the same radius.

Let $\omega$ be this smaller aperture. If it is zero, a positive square in the annulus is already impossible. Otherwise one can shrink the interval to $[c(\omega)r,r/c(\omega)]$ while retaining all four vertices. One can repeat this restriction. No limiting construction is necessary.

### The angular gap

Rotate the frame so the lower ray is the negative horizontal axis. Angles increase toward the upper ray, with a point represented by $(-z,g)$ at angle $\arctan(g/z)$. Write
$$
 B=(-z,g),\qquad U=(-u,d),\qquad M=\tan\omega,\quad m=g/z,\quad k=d/u .
$$
Thus $z,u>0$ and $0\le m,k\le M$. Since $P$ is below the upper ray and $Q$ above the lower,
$$
 g-(u-z)\le M(z-g+d),\qquad u-z<d.
$$
These imply $(g-d)/z<M/(1+M)$ and, when $k<1$, $d/z< k/(1-k)$ if $k>0$ with equality allowed at $k=0$. Hence
$$
 \boxed{\quad \arctan m-\arctan k<
       \Phi(\omega):=\arctan\frac{\tan\omega}{1+\tan\omega}.\quad}          \tag{1}
$$
To verify this, put $a=M/(1+M)$ and $k_*=M^2/(1+M+M^2)$. When $k>k_*$ use $m\le M$ and $\tan(\omega-\Phi(\omega))=k_*$. For $0\le k\le k_*$ use $m<a+k/(1-k)\le(a+k)/(1-ak)$. The latter comparison follows by clearing the denominators, giving $k[a^2-k(1-a+a^2)]\ge0$.

**Square criterion.** At each support find a radius $r$ and an outgoing point $B$ of that radius such that its angle exceeds every possible incoming angle in the annulus by at least $\Phi(\omega)$. Then (1) rules out the required order at both ends. One may take different radii and frames at the two ends. The test also works if there is no candidate incoming point in the annulus. In particular it suffices that the outgoing band be above the incoming band, with their two angular oscillations summing to at most $\omega-\Phi(\omega)$.

This handles persistent turning. For example at each end let the two arms, with the outgoing one above, have directions
$$
 a\sin(\log\log(1/r))\ \pm\ \eta/2 +o(1)
$$
about a fixed reference direction within an acute supporting angle. Take $a,\eta>0$ with $2a+\eta<\pi/2$. Neither arm settles into a direction. Within any fixed multiplicative radial interval the angular variation on each arm tends to zero. The aperture tends to $\eta$ and $\Phi(\eta)<\eta$. This proves the square criterion for such ends. The estimate is uniform over all visits in the annulus.

For a closing gap, $\omega-\Phi(\omega)\sim\omega^2$ as $\omega\downarrow0$. The same test applies when the total oscillation on these annuli is little-oh of the squared opening. A common limiting direction with faster oscillation still requires another argument.

## 3. A local obstruction without any supporting corners

Here is a different route. It uses the actual sign of the missing vertex. It does not assume the whole curve lies on one side of any specified line.

### A precise approximation at a point

Let $p$ be on the positively oriented Jordan curve $\Gamma$. For scale $R>0$ translate $p$ to zero and divide coordinates by $R$. Use a positively ordered embedded subarc $\xi:[-6,6]\to (\Gamma-p)/R$ with $\xi(0)=0$. Require the rest of the curve, outside the open subarc, to miss the closed disk of radius 4. Let $e_-,e_+$ be two distinct unit vectors and $\sigma=|e_--e_+|/2$, the sine of half their smaller angular separation. Write
$$
 V(s)=\begin{cases}
 -s e_-&s\le0,\\
 s e_+&s\ge0 .
 \end{cases}
$$
The scale qualifies when, for some $\varepsilon>0$,
$$
 \sup_{[-6,6]}|\xi(s)-V(s)|\le\varepsilon,\qquad
 4096\varepsilon\le\sigma^2.                             \tag{2}
$$
The labels need only respect arc order. They need not be arclength or exact radius. The frame, directions and error can change with the scale. In particular (2) permits an opening tending to zero if the errors decrease fast enough. The constant is chosen for slack.

**Obstruction.** If there is no inscribed square, there is one point $p$ such that at every sufficiently small qualifying scale at $p$, **one of the two arms** $s\mapsto\xi(\pm s)$ has the following property. For every $t\in[1/2,1]$ its mark at $t$ is an outer endpoint of an ordered three-point subarc in $[t-4\varepsilon,t]$. These three marks form a genuine right-isosceles triangle. The mark between the other two is an acute vertex. The two outer marks are a leg apart, and every such subarc has diameter at least $\sqrt2$ times the distance between its endpoints. At any one such scale the family can be chosen compact and connected with a strictly positive minimum side and strictly positive distance of the missing corner from the curve.

In particular a finite succession of these subarcs, with disjoint label interiors, reaches from $1$ down past $1/2$. Thus in original units the length on that arm between labels $1/2-4\varepsilon$ and $1$ is at least
$$
 (1+\sqrt2)(1/2-2\varepsilon)R .                           \tag{3}
$$
An infinite length satisfies this inequality automatically. The requirement at *every individual mark* still applies even for infinite length.

**Square criterion.** Suppose every point has arbitrarily small qualifying scales with a mark on **each** arm, at a label $t\in[1/2,1]$, from which all earlier marks with labels in $[t-4\varepsilon,t)$ lie in a cone of aperture strictly less than $\pi/4$. Then the curve inscribes a nondegenerate square. Indeed the angle of the triangle at that endpoint would have to be $\pi/4$ or $\pi/2$. One can instead use a strict failure of (3) on both arms. The two arms can use different tests at the same scale. Neither a continuous tangent field nor a global bound on length is required.

### Selecting a point from a global crossing

We now link the test to [the global endpoint argument](crossing-ends.md). The selection below uses the odd winding of the ordered side test under square exclusion, from [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340). It gives the required order and sign on a family spanning the full ordered-pair cylinder.

Write $\gamma$ for the positive period-one parametrization. Fix $0<h<1$ and set
$$
 X=\gamma(s),\qquad Y=\gamma(s+h),\qquad
 Z_*=Y-i(X-Y),\qquad W=X+Z_*-Y.
$$
On a genuine triple $Z=Z_*$ the ordered square is $X,Y,Z,W$. The side predictions at $(X,Y)$ are $(W,Z_*)$. To keep track of cyclic order introduce a variable $u$ and the map
$$
 H_h(s,u)=\frac{\gamma(s+u)-Z_*}{X-Y}.
$$
Use the two cylinders $0\le u\le h$ and $h\le u\le1$, with $s$ on the parameter circle. Their interior roots have respectively the negative and positive cyclic order of $X,Y,Z$. At $u=0,1$ the map is constantly $1+i$, and at $u=h$ it is constantly $i$. Thus its total degree at zero on **each cylinder separately** is zero. Indeed the boundary winding vanishes. Equivalently, deform the map relative to its boundary to the affine interpolation of the two constants, which misses zero.

At a root, $W$ is off the curve by square exclusion. Partition by the sign of $\rho(W)$, with signed distance positive inside. The two sign degrees add to zero for each order. They are individually constant in $h$ by homotopy invariance, since the roots stay compact and separated from the boundaries on closed subintervals of $0<h<1$. One can rescale each $u$ interval affinely to a fixed interval during this homotopy.

The sum over both orders of the **inside** degrees is odd. Eliminating the parameter of $Z$ on the locus $\rho(W)>0$ gives the scalar crossing $\rho(Z_*)=0$. Its mod-two count is the winding modulo two of $(\rho(W),\rho(Z_*))$ through the positive real ray. This winding is odd.

**Details of the elimination.** The scalar zeros of the chosen sign form a proper compact subset of the parameter circle, separated from the other sign. Each lifts uniquely by injectivity. Take a collar $\Psi:S^1\times(-a,a)\to\mathbb C$ with $\Psi(v,0)=\gamma(v)$ and positive second coordinate inside, from Jordan–Schoenflies. Choose finitely many disjoint closed isolating intervals in $s$ covering the selected scalar zeros in their interiors, staying within the preimage of the collar with $\rho(W)>0$, with zero-free endpoints. On each write $Z_*=\Psi(v(s),n(s))$. One can remove the nonzero complex multiplier $1/(X-Y)$ by homotopy on the interval. By excision write the unknown boundary parameter $s+u=v(s)+w$ modulo one with $|w|\le b<1/2$. For small $b$ this covers the selected roots, which have $w=0$ and stay away from $u=0,h,1$.

In the difference
$$
 \Psi(v(s)+w,0)-\Psi(v(s),n(s)),
$$
deform $v(s)$ to a constant on the interval, holding $w,n(s)$ fixed. There are no new boundary zeros by injectivity of the collar. For constant $v$ the difference map in $(w,n)$ has just one zero and local degree one modulo two. The two coordinate arcs cross once in an oriented disk chart, as in [the boundary-mark elimination proof](acute-triples.md#2-localized-degree-without-transversality). Composition with $(s,w)\mapsto(w,n(s))$ gives the scalar degree of $n$ modulo two. Its endpoint signs equal those of $\rho(Z_*)$. Additivity proves the assertion even if the lifted mark travels around the entire boundary during one isolating interval.

**Conclusion.** For one fixed cyclic order **both** sign degrees are odd for every $0<h<1$. For each sign the compact continuation argument of [the exact triple proof](acute-triples.md#4-extraction-of-connected-families-and-a-protected-crossing) produces an increasing union of compact connected root families spanning the full interval of $h$. A relatively clopen part of the compact roots on a closed gap band has constant degree on its slices by excision. A separation of the two end faces would contradict odd degree. Trimming and diagonal compact limits give the nested crossings.

Choose the **inside** family if that order is positive, the **outside** family if it is negative. In the direction of that cyclic order, let the gap from $X$ to $Y$ tend to one. This means $h\to1$ for positive order and $h\to0$ for negative order. Choose any subsequential limiting point $p$. All three marks coalesce there since the side tends to zero. In a short arc about it the three marks occur in order $Y,Z,X$ for positive order or $X,Z,Y$ for negative order. Thus in the notation
$$
 A=Y,\quad B=Z,\quad C=X=A+i(B-A),\quad Q=W=B+C-A
$$
the local order is $ABC$ with $Q$ inside or $CBA$ with $Q$ outside. In both cases $B$ is the acute middle vertex.

Choose a landing parameter at the other end of this same crossing. These two parameters contain one entire landing set of **every opposite-sign global crossing in the same cyclic order**, by the first two comparisons in [the endpoint proof, §6](crossing-ends.md#6-proof-of-the-finite-set-theorem). At least one such opposite-sign crossing exists by the degree argument above. Adding two endpoints of a crossing for the other leg of the chosen sign gives the four-parameter conclusion for all orders. Our point $p$ can therefore be included in that finite set.

At any sufficiently small qualifying scale the displayed subarc has arbitrarily small original parameter diameter by uniform continuity of the inverse embedding. Label $\xi(s)$ by $|s|$, and extend by 6 on the rest of the curve. Take the maximum of this continuous function over the three genuine marks. Choose a triangle of the crossing approaching $p$ with the stated order, at which this maximum is below $1/2$. A compact connected member of the exhaustion contains this triangle and one with $h=1/2$, where the maximum is above 1. In the part with maximum at most 1 the component through the first triangle meets level 1. Otherwise a clopen neighborhood avoiding level 1 in that compact part would disconnect the original continuum. The linear order along the chart stays fixed on this component because no marks collide. Trim once more to a compact connected crossing of $[1/2,1]$ for the maximum. This follows by compact separation, adjoining the two tails to a putative clopen separation of the end faces. We now work on this compact family in the chart.

### A triangle spanning the center has the wrong sign

Suppose the parameter interval between $A$ and $C$ contains zero, including either endpoint. Use $a,b,c$ for their vectors on the ideal rays at the same labels. Opposite-ray distances satisfy
$$
 |s e_- - t e_+|^2=\sigma^2(s+t)^2+(1-\sigma^2)(s-t)^2
 \quad(s,t\ge0).
$$
Since the maximum absolute label is at least $1/2$ and is at an outer mark, we have $L=|C-A|\ge\sigma/2-2\varepsilon\ge\sigma/4$. In particular $L^2\ge256\varepsilon$.

Write $[x,y]=\det(x,y)$, $v=B-A$, and $w=C-B=iv-v$. The ideal middle vector lies on the segment from zero to $a$ or to $c$. Consequently
$$
 |B-\lambda D|\le 2\varepsilon
 \quad\text{for }D=A\text{ or }C,\quad 0\le\lambda\le1.
$$
Since $|D|\le2$, this implies
$$
 |[B,D]|\le10\varepsilon,\qquad B\cdot(D-B)\ge-10\varepsilon .
$$
For instance expand $B=\lambda D+e$ with $|e|\le2\varepsilon$. The principal term in the dot product is $\lambda(1-\lambda)|D|^2\ge0$.

The following identities use the actual vertices, with the origin still at $p$,
$$
 [C,A]=L^2-B\cdot v,\qquad
 [C,Q]=[B,v]-L^2,\qquad
 [A,Q]=[B,v]+B\cdot v-L^2.
$$
For $D=A$ we have $|[B,v]|\le10\varepsilon$ and $B\cdot v\le10\varepsilon$. For $D=C$ use $[B,w]=B\cdot v-[B,v]$ and $B\cdot w=-B\cdot v-[B,v]$ to obtain the same needed upper bounds. In either case
$$
 [C,A]>200\varepsilon,\qquad
 [C,Q]<-200\varepsilon,\qquad [A,Q]<-200\varepsilon.       \tag{4}
$$
These estimates, including both alternatives for the middle mark, are checked in [RayTriangle.lean](../SquarePeg/RayTriangle.lean).

It remains to transfer the local signs to membership in the original domain. Replacing $A,C$ by $a,c$ in (4) changes the determinants by at most $5\varepsilon$ since $|A|,|C|\le1+\varepsilon$ and $|Q|\le3(1+\varepsilon)<4$. Thus the counterclockwise sector from $c$ to $a$ has angle less than $\pi$, and $Q$ lies outside it. Both supporting **lines of the model rays** are more than $\varepsilon$ away from $Q$ since $|a|,|c|\le1$. Choose a test point $Z$ of radius one on the bisector inside this sector. Its distance from either model line is $\sigma>\varepsilon$.

Replace $\xi$ by $V$ by straight interpolation, joining the moving endpoints to the original endpoints by short straight segments. The joins stay outside radius 4 and the interpolation misses $Q$ and $Z$. The remaining arc is unchanged and misses that disk by assumption. This homotopy preserves both winding numbers, even if an intermediate curve is not simple. Inside the disk the final curve consists of just the two oriented radii. For $ABC$ it travels in from $a$ and out toward $c$. The sector from $c$ to $a$ is on its left, so the winding at $Z$ exceeds the winding at $Q$ by one. This follows by crossing the outgoing radius once, away from zero. For $CBA$ the difference is minus one. Since the original positive Jordan curve has winding 0 or 1 at these points, $Q$ is outside for $ABC$ and inside for $CBA$. Both contradict the chosen sign.

### A finite succession on one arm

No triangle on this crossing spans zero. Connectedness keeps all three marks on one fixed arm. Rotate its model direction to the positive real axis. Both imaginary coordinates of $A,B$ have magnitude at most $\varepsilon$, and $\Re(C-A)=-\Im(B-A)$. The two outer labels therefore differ by at most $4\varepsilon$. The maximum absolute label traverses $[1/2,1]$ and is the larger outer label. Compactness of this crossing gives a positive minimum of the side, of the distance of $Q$ to the curve, and of the label difference, by injectivity. At a given scale all six vertex distances are bounded below by the minimum side. This bound can depend on the scale.

Start at label 1. While the current label is at least $1/2$, use a triangle with that larger outer label and move to its smaller one. Each step drops at least the positive minimum on the chosen compact crossing. The process is finite and the final label is at least $1/2-4\varepsilon$. The length along a link is at least $|A-B|+|B-C|=(1+\sqrt2)|A-C|$. Summing and applying the triangle inequality to the outer chords proves (3). No limiting placement is counted as a square.

### Examples of the local test

The following are local models. To use the square criterion the remaining points of the closed curve must pass a test too. At every regular $C^1$ point, for instance, opposite rays and a sufficiently short arc work.

- **Common limiting direction.** On both sides take radius $r$ with angles $\pm (\log(1/r))^{-a}$ for $0<a<1$. At scale $R$ use directions at radius $R$ and labels $|s|=r/R$. Writing $L=\log(1/R)$, the uniform scaled position error is $O(L^{-a-1})$ on $|s|\le6$. This follows from the derivative with respect to $L$ and boundedness of $|s|\,|\log|s||$. The squared angular separation is of order $L^{-2a}$. Thus (2) eventually holds. On each arm the derivative direction varies by a vanishing amount near any fixed positive label such as $3/4$, giving the cone test by integrating the derivative.
- **Neither arm has a limit.** Use the turning example of §2 near the point, with the error term set to zero. The model directions at $R$ have constant positive separation. The scaled approximation error is $O(1/\log(1/R))$ by the same estimate. The two inward chord cones at label $3/4$ again have vanishing widths. The rest of the curve can lie on either side of the lines through the point. No supporting angle is needed in §3.

## 4. What the results leave open

The limitation of §3 can be phrased at an actual endpoint of a global family. At a selected endpoint, either the approximations in (2) eventually fail, or **at every sufficiently small successful approximation** an entire interval of outer marks on one arm must carry the sharp bends described in §3. The arm can change between scales. The finite set theorem restricts the possible ends of other crossings. It does not assert that a common limiting parameter gives a common pair of distinct base marks.

A useful next question is whether a second crossing in the same order and of the opposite sign can maintain a strict ordering of partner marks through those successive subarcs. If the same ordered pair supports the two different predicted contacts at a positive side, the four vertices are genuine at once. Matching just the terminal parameter still permits collapse. Neither the existence of accurate two-ray approximations at every possible endpoint nor an impossibility of repeated sharp bends has been proved.

### Verification

| Ingredient | Status |
|---|---|
| Two acute supports and a common direction | The chain construction, choice of source and window comparisons are [paper arguments](corner-chains.md). [CuspChain.lean](../SquarePeg/CuspChain.lean) verifies the determinant, the existence and growth of positive records, and the final strict inequality under the supplied bounds. |
| Neither direction converges | [AnnularWindow.lean](../SquarePeg/AnnularWindow.lean) checks the sharp radius and angular inequalities. The planar localization and the applications use the paper argument in §2. |
| No supporting corners | [LegOrder.lean](../SquarePeg/LegOrder.lean) checks the normalized boundary values and parity algebra. [RayTriangle.lean](../SquarePeg/RayTriangle.lean) and [ArmShortcuts.lean](../SquarePeg/ArmShortcuts.lean) check the determinant signs, shortcut length, label estimate, cone exclusion and finite descent. Degree, continuation, winding comparison and the [endpoint restrictions](crossing-ends.md) are on paper. |

The [Lean audit](../scripts/lean/CornerChecks.lean) checks the new public theorems. It does not establish the full conjecture. The external winding input is used on the paper side. No claim of priority over the literature is intended.

**Review record.** With four concurrent workers the lead developed the global sign selection, the two-ray proof and the integration. Separate assignments covered chains and variations at cusps, annular geometry and adversarial checks, and winding with endpoint restrictions. The annular reviewer checked the endpoint comparisons and local sector orientation. The winding reviewer checked the independent global selection and two-ray signs. The lead reviewed the chain and annular proofs and verified the Lean modules. Planned roles were grouped across these assignments. Independent replication of all topological steps in Lean has not been performed.
