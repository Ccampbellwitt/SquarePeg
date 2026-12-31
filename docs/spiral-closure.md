# Closing the 216° spiral at positive size

December 29, 2026 · Square Peg research

**Main result.** A Jordan curve with the specified $216^\circ$ spiral tip and a locally graphical joining arc has a compact connected family of centered rhombi with both strict diagonal inequalities and all six pairwise distances bounded away from zero. The joining arc can have other types of roughness as described below. No differentiability of a graph is required.

A separate argument for an exact pair of arms allows an arbitrary Jordan join in a specified region. It gives a lower bound on the side in terms of the distance to the joining arc. The general conjecture and the case of a completely unrestricted join are open.

## 1. Scope and conventions

Use a positively oriented Jordan curve $\Gamma$ with period-one parametrization $\gamma$. Let
$$
 g_{k,\delta}(s)=|s|\exp(i\delta\,\mathbf 1_{s<0}-ik\log|s|),\qquad
 g_{k,\delta}(0)=0,\qquad k=\pm2\pi/\log2 .
$$
The opening $\delta$ is measured counterclockwise from the outgoing ray to the incoming ray after untwisting. In an increasing local parameter a spiral tip has the form
$$
 P+c\,g_{k,\delta}(s)+e(s),\qquad c\ne0,\quad
 e(0)=0,\quad |e'(s)|\longrightarrow0,
$$
where $e$ is continuous and $C^1$ on each punctured side. The allowed openings are $144^\circ,180^\circ,216^\circ$. Choose the global parametrization affine in the given local coordinate on a smaller chart at each of the finitely many tips.

**Theorem A.** Suppose there are finitely many specified spiral tips, including at least one $216^\circ$ tip. At each other point assume at least one of the following in some neighborhood.

* After rotation the curve is the graph of a continuous function.
* For a constant $K<2$, every closed subarc in the neighborhood has diameter at most $K$ times the distance between its endpoints.

The hypotheses allow both types of neighborhoods on the same curve. Then for some $\eta>0$ one compact connected family of rhombi covers every diagonal ratio in $[1-\eta,1+\eta]$. At ratio one we have a square. Four continuously labeled points are retained on the family. Their order on the curve is constant. The proof does not prescribe that this order must be the polygon's order.

**Theorem B.** For any nonempty finite mixture of the three openings the same conclusion holds when the remaining arcs are regular $C^1$, allowing finitely many ordinary corners with distinct outgoing rays and regular one-sided tangents. This includes all exceptional parities of the previous [orientation comparison](collapse-junction.md).

**Theorem C.** For the exact $216^\circ$ model with arms of radius one, let $d$ be the minimum distance from the pivot to the compact remaining arc. Section 6 gives a connected crossing of both diagonal inequalities, with every side greater than $d/5$ unless that arc reaches radius greater than $3/2$ in a particular open sector after untwisting. This conclusion needs no graph or turning assumption.

The local counts in the previous comparison are genuine. In particular $(a,b)=(1,0)$ can persist at the tip. We detect a different obstruction to closing the arms without a square. The crossing obtained here need not contain either of the two preselected shrinking branches.

## 2. A count that forces a connected crossing

For a chord $X=\gamma(s)$, $Y=\gamma(s+h)$ and a positive variable $t$, predict two further points
$$
 U_t=\frac{X+Y+it(Y-X)}2,\qquad V_t=\frac{X+Y-it(Y-X)}2.
$$
Let $G_t=\rho(U_t)$ and $H_t=\rho(V_t)$, where $\rho$ is distance to the boundary with positive sign inside and negative sign outside. Omit the subscript at $t=1$.

At a zero of $G$ put $(A,B,C)=(U_1,X,Y)$, and at a zero of $H$ put $(A,B,C)=(V_1,Y,X)$. Thus $C-A=i(B-A)$ in both cases. Use the label $I$ if $A$ is on the forward open subarc from $X$ to $Y$, and $O$ otherwise. For each vertex $P$ of the triangle take the positively traversed arc joining the other two and avoiding $P$. Close by its return chord and record its winding number about $P$. Write the ordered triple as $n=(n_A,n_B,n_C)$. This extends the [diagonal word test](../research/2026-12-16-c4-diagonal-word.md).

On a gap circle $h=l$ let $GO^+(n)$ be the signed number of $G$ zeros with label $O$, vector $n$ and $H>0$. The convention gives $+1$ for a crossing from negative to positive in increasing $s$. Use the analogous notation for $HI^+,HO^+,GI^+$. A count means the one-dimensional oriented degree near the selected compact zero set. Infinite or nontransverse sets are permitted. We require the selected triangle labels to have no simultaneous zero of the two tests on the end circles. Simultaneous zeros with unrelated labels cause no problem.

For $0<l<1/2$ form
$$
 D_G(n)=GO^+(n)-HI^+(n),\qquad
 D_H(n)=HO^+(n)-GI^+(n)
$$
on the **same** short gap circle. If one of these numbers is nonzero, the crossing conclusion follows.

**Proof.** Use the cylinder $l\le h\le1-l$. At the far end, shifting the first parameter by $1-l$ exchanges the two chord endpoints and preserves the orientation of the parameter circle. This exchanges $G,H$ and $I,O$, keeping the geometric triangle $(A,B,C)$ exactly the same. Thus the two terms in either difference are the lower and upper boundary counts for one designated residual $F$ at its $O$ zeros, where the other residual $J$ is positive.

On $F=0$ all triangle labels remain locally constant even when $J=0$. Indeed the three marks are distinct, the inverse parametrization is continuous and each winding avoids its observer. This works also for nearby $t$ using the same labeling rule, since the triangles stay noncollinear. On this compact cylinder isolate the selected clopen part of $F=0$ by a neighborhood with no $F$ zeros on its relative boundary. One can use a regular level of a smooth separating function. In the isolator, the two-dimensional degree of $(F,J)$ equals the difference of the two boundary counts up to a fixed orientation sign. To verify this, approximate both functions smoothly and transversely, including on the gap boundaries, with errors smaller than the separation margins. Orient the one-manifold $F=0$ by its normal. The boundary of the part with $J\ge0$ consists of the two signed end counts with opposite conventions and the signed interior zeros of $(F,J)$. There are no other ends. Homotopy invariance gives the same identity for continuous data.

The degree remains nonzero for every $t$ in a sufficiently small closed interval about one. Choose $\eta<1/2$. In the compact simultaneous zero set over this interval some component meets both end ratios. Otherwise the two closed end slices are separated by a clopen partition, since components and quasicomponents coincide in a compact metric space. Isolating the piece containing the lower slice would give equal degrees there and at the upper slice, respectively nonzero and zero. This is impossible. Compactness gives a connected crossing without assuming a path or a smooth family.

For every member,
$$
 U_t+V_t=X+Y,\quad U_t-V_t=it(Y-X),\quad
 \text{side}=\frac{\sqrt{1+t^2}}2|Y-X|.
$$
The ratio is $|U_t-V_t|/|Y-X|=t$. With
$$
 m_l=\min_{s,\ l\le h\le1-l}|\gamma(s+h)-\gamma(s)|>0,
$$
all six distances are at least $m_l/2$. Thus the two strict inequalities occur on a single connected family with common midpoint and perpendicular diagonals throughout. No zero-size junction is used.

## 3. Which crossings the tip contributes

Use the winding vector in §2. The table lists every nonzero local signed count for which the other prediction is inside. A vector is written in the order $(A,B,C)$. All $I$ columns vanish. The counts with opposite partner sign are the negatives of those shown.

| Opening | Pitch | $HO^+$ entries, vector and coefficient | $GO^+$ entries, vector and coefficient |
|---|---|---|---|
| $144^\circ$ | negative | $(0,0,1):+1,\ (1,0,0):-1$ | none |
| $144^\circ$ | positive | $(0,1,0):-1,\ (1,0,0):+1$ | none |
| $180^\circ$ | either | $(0,0,1):+1,\ (0,1,0):-1$ | none |
| $216^\circ$ | negative | $(0,0,1):+1,\ (0,1,0):-1$ | $(-1,0,1):+1,\ (0,0,0):-1$ |
| $216^\circ$ | positive | $(0,0,1):+1,\ (0,1,0):-1$ | $(-1,1,0):-1,\ (0,0,0):+1$ |

**Exact interval calculation.** The [new test](../tests/test_spiral_closure.py) uses the integer [root enumeration](../tests/test_spiral_degrees.py) with its [outward-rounded arithmetic](../tests/spiral_intervals.py). For $144^\circ$ it isolates 164 crossings at each pitch, and for $180^\circ$ it isolates 152. It checks each signed table entry and the vanishing of all unlisted sums. Below are the reductions that turn the finite interval results into the counts on the short-gap circle.

Normalize the parameter gap to one by the similarity $z\mapsto r e^{-ik\log r}z$. Rescale again so that the endpoint of larger radius has modulus one. Write $g$ for its parameter sign and $j$ for the sign of the tested arm. Put $\sigma=\operatorname{sign}k$ and $\epsilon=1$ for endpoints on one arm, $-1$ otherwise. The two endpoints in order of decreasing modulus are
$$
 w=e^{i\delta [g<0]},\quad wz,\quad
 z=2^{-v/2}\exp(i(\sigma\pi v+g\delta[\epsilon<0])),\quad v\ge0 .
$$
The tested point is $w(u+v_1 z)$ with $(u,v_1)$ the two coefficients $(1\pm i)/2$ in the order specified by §2. The other point uses the exchanged coefficients. For $T(q)=\arg q+k\log|q|$ a tested hit must have $T=\delta[j<0]$ modulo $2\pi$. The tail $v\ge16$, including the limit with a zero endpoint, is impossible. Already $T(wu)$ is at least $\pi/20$ from either arm phase for these two openings and either pitch. The change is at most $(1+|k|)/255<\pi/20$ by the logarithm series.

On the finite interval the computation isolates hits by an imaginary-part sign change after untwisting and rotating the target arm to phase zero, requiring positive real part. The phase derivative is
$$
 -\sigma\pi(k+1/k)\,\Im(v_1z\overline u)/|u+v_1z|^2.
$$
Its prefactor is negative. The sign of $dv/ds$ is $-g\epsilon$ in the unit-gap parameter. Hence a crossing contributes $jg\epsilon\,\operatorname{sign}\Im(v_1z\overline u)$. The enumeration tests the other predicted point strictly off both arms, checks the arc order by inequalities of radii, excludes equal-radius ties and discards the coincident endpoint limit. See the earlier [diagonal reduction](../research/2026-12-16-c4-diagonal-word.md) for the subdivision details. In particular an exact model has no square in any parameter order. Any square supplies some diagonal, and a diagonal after positive dilation would give two simultaneous hits.

**Computing all three windings.** First close the arms at a sufficiently large radius by the increasing circular arc. For an observer $U$ on an arm with parameter sign $j_U$, write $\theta_U=\delta[j_U<0]-k\log |U|$. Use the following reference for the lifted argument of $V-U$:
$$
 b(U,V)=
 \begin{cases}
 \theta_V & |V|>|U|,\\
 \theta_U+j_U\pi & |V|<|U|.
 \end{cases}
$$
The error is less than $\pi/2$ by positive projection. The choices agree as lifts at the equal-radius mark on the other arm, by the bisector of the two equal-length summands. They also continue through the outer connector. For $(U,V,W)$ cycling through $(A,B,C)$, round
$$
 \frac{b(U,W)-b(U,V)-\omega_U}{2\pi},\qquad
 (\omega_A,\omega_B,\omega_C)=(\pi/2,\pi/4,\pi/4)
$$
to the nearest integer and negate if the triangle is reversed in parameter order. This computes the winding of the appropriate closed arc because the two endpoint errors sum in absolute value to less than $\pi$. The interval check separates the rounding bounds strictly. In the code the acute endpoints are already returned in geometric order for both tests. See the [earlier lift calculation](../research/2026-12-16-c4-spiral-degrees.md).

Changing the positive completion while keeping the oriented germ does not change these windings at sufficiently small gaps. The difference chain is supported away from a disk about the tip and has winding zero there by testing at a common local interior point. For the two short arcs the paths are already identical.

**The reversed opening.** Multiplying $g_{k,\delta}(-s)$ by $e^{-i\delta}$ gives $g_{k,2\pi-\delta}(s)$. Local order reverses, $G,H$ interchange, $I,O$ persist and the sign of the other residual reverses. The crossing exponent stays unchanged because both the traversal and the positive side reverse. The same physical vertices play the roles $A,B,C$ after the exchange. If $M$ is the middle parameter of the three in the local chart, the new vector is
$$
 n'_P=\mathbf 1_{P=M}-n_P.
$$
The two short arcs reverse. At the middle mark the two long closures add to the sum of the two completed positive curves, after the reversed short arcs and chords cancel. That sum is supported away from the tip as a chain and has winding **one** in the common disk. Indeed the two local interiors are complementary. This proves the extra unit and is essential for the $216^\circ$ rows. As a check the code also recovers the same $180^\circ$ table after reversal.

## 4. Why the counts persist, and what a rough arc would have to do

**Localization at a tip.** The radial twist and its inverse are Lipschitz, since the derivative is bounded off zero and segments through zero can be split. Two distinct rays in the untwisted coordinates give a lower bound on chord length by a positive constant times the parameter difference. On small tip charts $e$ has arbitrarily small Lipschitz constant by the derivative assumption, also across zero. Thus replacing $e$ by $v e$ for $0\le v\le1$ gives uniform upper and lower Lipschitz bounds.

One can do this deformation on genuine positive completions. Regard $e$ as a function of the exact arc point, extend its two real coordinates separately with the same small Lipschitz constants by the infimum formula for Lipschitz extension, and call the resulting plane map $E$. Make its Lipschitz constant less than one. Then $z\mapsto z+vE(z)$ is an orientation-preserving homeomorphism by the contraction principle and the isotopy from the identity. Apply it to a model completion. At the end the actual and deformed curves share the desired oriented germ, which suffices as in §3.

At a hit with short gap $l$, all three marks approach each other by inverse continuity. In a tip chart their entire parameter span is $O(l)$ by the two Lipschitz bounds. In fact their distances in parameter from the tip are $O(l)$ too. Otherwise they lie on one arm at distance large compared with that span. The argument variation of the model derivative tends to zero on such an interval, since it is controlled by the logarithm of the ratio of the endpoint radii. The small derivative error leaves all forward chords in a cone too narrow to contain a right triangle. This reasoning is uniform during the deformation and excludes crossings through the chart ends.

A simultaneous zero at gaps tending to zero during the homotopy would give a square on the exact unbounded arms. Indeed divide the translated values by $c\,l e^{-ik\log l}$ in a local coordinate with unit gap factor, taking a subsequence of the bounded parameters divided by $l$. The perturbation vanishes uniformly on bounded rescaled intervals. The base diagonal remains nonzero by the lower chord bound. This contradicts §3. Consequently the labeled degrees for the two ends in §2 persist under this deformation. Exact spiral dilation gives the table at every sufficiently small gap.

**Graph neighborhoods.** On a short gap in a continuous graph chart with increasing horizontal projection, all three triangle marks lie in that chart for sufficiently small gaps locally. If the right vertex $A$ is outside the short arc, its horizontal coordinate is outside the endpoint interval. The short arc and chord therefore wind zero about it. If $A$ is inside, replacing the short arc by the chord makes another positive Jordan loop locally, so the avoiding long arc closed by the chord has winding zero or one. In detail, shrink the chart so that the chord misses the distant compact part of the curve. The remaining graph misses the open chord by projection. The new loop retains winding one about a fixed interior point away from this small change. In particular $n_A=-1$ is impossible in either case. Other squares on such a chart need not be excluded.

**Diameter neighborhoods.** In a sufficiently small chart with the diameter property of Theorem A, the same two labels $GO$ and $HI$ with $n_A=-1$ are impossible. This part uses only geometry and the Jordan winding number. Normalize $A=0$ and $|X|=|Y|=1$, so $X,Y$ are perpendicular and $|X-Y|=\sqrt2$. Write $K$ for the diameter constant.

* For $GO$, let $E$ be the endpoint between $A$ and the other endpoint $F$ in the local parameter order. The short arc closed by the chord winds about $A$, so it meets the ray opposite $E$. The chord misses this ray. Write the hit as $Q=-uE$, $u>0$. The two local subarcs with endpoints $A,Q$ and $A,F$ both contain $E,Q$. Hence $Ku\ge1+u$ and $K\ge1+u$. If $u\le1$ the first gives $K\ge2$ and otherwise the second does.
* For $HI$, take $z(v)=-v(X+Y)/\sqrt2$, $v>0$, on the ray opposite the bisector. The chord misses the ray. Some long-arc hit $z(t)$ must lie strictly closer to $A$ than some short-arc hit $z(u)$. To see this, the long loop of winding $-1$ must meet the ray. If all short hits precede all long hits, choose a point of the ray between them, allowing for no positive short hit. At that point the short loop has winding zero by moving outward, and the long loop has winding $-1$ by moving inward. Their sum contradicts positive Jordan winding. The two sets of hits cannot meet on the ray by injectivity.

  Both hits lie in the original chart for sufficiently small gaps. In unscaled coordinates the short subarc has vanishing diameter and $t<u$, so inverse continuity places the long hit close in parameter as well. The distance from $z(v)$ to either endpoint equals
  $$
  d(v)=\sqrt{1+v^2+\sqrt2\,v}.
  $$
  The local interval from $A$ to $z(t)$ contains an endpoint, as does the interval from $z(u)$ to $z(t)$. The short arc contains $X,Y,z(u)$. Thus
  $$
  Kt\ge d(t),\qquad K(u-t)\ge d(u),\qquad K\sqrt2\ge d(u).
  $$
  But $d(v)>1+0.7v$ and $d(v)>v+0.7$ for $v>0$. If $K\le2$, then $t>10/13$ and $u>2t+0.7$, whence $d(u)>20/13+1.4>2\sqrt2$, a contradiction.

By compactness these local exclusions apply uniformly off smaller tip charts. A sequence violating uniformity would have a limiting parameter at which one of the local arguments applies.

## 5. Adding the contributions

For Theorem A, let $N_-$ and $N_+$ count $216^\circ$ tips with negative and positive pitch. At all sufficiently small gaps §3 and §4 give
$$
 D_G(-1,0,1)=N_-,\qquad D_G(-1,1,0)=-N_+.
$$
At least one is nonzero, including when the two pitches occur equally often. Section 2 proves the theorem. The entire argument uses the same closed boundary, including the return arcs in the winding tests.

For Theorem B, regular points have no sufficiently small right triangles because all forward chords are in a narrow cone. At an ordinary corner deform the two sides locally to their tangent rays and then open the two rays continuously to a straight line through distinct ray pairs. Here are details resolving the boundary issues in this step. Use one-sided arc length and the same small Lipschitz perturbation argument as for a tip. A short-gap right triangle must straddle the corner and lies at scale $O(l)$ by the uniform lower bound for chords on two distinct rays. Any sequence of shrinking simultaneous zeros gives, after rescaling, a square on two rays. Three collinear vertices are impossible. Two adjacent pairs would need parallel lines, and two opposite pairs would need diagonal lines through the common apex, with vertices on both sides of that apex on each line. Neither arrangement fits. For the straightening itself use completions by circular arcs and an opening varying in a compact subinterval of $(0,2\pi)$. No square can appear locally, the ends of the chart are free and the straight line contributes zero. Thus these corner counts vanish.

Let $m,p$ count the negative and positive $144^\circ$ tips and let $q,r$ count all $180^\circ,216^\circ$ tips respectively. The other two entries give
$$
 D_H(0,0,1)=m+q+r,\qquad D_H(0,1,0)=-p-q-r .
$$
Their difference is $m+p+2q+2r>0$, proving Theorem B by §2.

**Necessary condition on an unrestricted join.** Even without these regularity hypotheses, under square exclusion both global differences in the proof of Theorem A must vanish at every sufficiently short gap. After removing the designated tip windows the remaining part must supply exactly $-N_-$ and $+N_+$ in the two respective tests, at each such gap. The windows have free ends by §4, so the subtraction is well-defined. Hence the rest must contain a shrinking sequence of the indicated negatively winding triangle contacts. Some accumulation site has neither a local graph nor any local diameter constant below two. This is stronger than requiring an isolated sharp bend. It does not show that such contributions can never be sustained.

## 6. A restriction on an arbitrary joining arc

Take the exact $216^\circ$ tip, normalize its terminal radius to one and assume the orientation in the model, so the positive boundary runs inward on phase $216^\circ$ and outward on phase zero. First let $k=2\pi/\log 2$ and set $T(z)=\arg z+k\log|z|$ modulo $2\pi$. Let $J$ be the remaining closed Jordan arc from the phase-zero endpoint to the incoming endpoint. Its minimum radius $d$ is strictly positive. No smoothness or radial monotonicity of $J$ is assumed, and it may reenter the unit disk.

**Conclusion.** Either there is a square with side greater than $d/5$ using a point of $J$, or $J$ has a point of radius greater than $3/2$ with $156^\circ<T<183^\circ$. Thus it suffices for the joining arc to have radius at most $3/2$ only in that phase sector. For the negative pitch use the reflected sector $33^\circ<T<60^\circ$ by conjugation, rotation through $216^\circ$ and parameter reversal. All phases in this section are measured after untwisting, so the sector is curved in the physical plane.

**Two forbidden rays.** Denote $\delta=6\pi/5$ and use triangles
$$
 A=e^{-a+i(\alpha+ka)},\qquad B=e^{i\theta},\qquad
 C=A+i(B-A),\qquad Q=B+i(B-A).
$$
Multiplication by $D_r=r e^{-ik\log r}$ preserves $T$ and scales lengths by $r>0$. At $\theta=\delta$ there are two triples on the arms with $T(C)=\delta$. The interval test solves the latter equation in boxes of radius $10^{-9}$ about the centers below, using the intermediate value theorem on the imaginary part of $C\exp(i k\log |C|-i\delta)$ with positive real part.

| $a$ center | $\alpha$ | $T(Q)$ in degrees |
|---|---|---|
| 0.441913583210 | $0$ | $(-28,-27)$ |
| 0.726279356445 | $\delta$ | $(2,3)$ |

Both have $|A|,|C|<1$, $6/5<|Q|<2$ and $|B-A|>2/5$. A point of $J$ on either twisted ray through $Q$ at any radius up to $6/5$ would complete an exact square by scaling all four marks by the same $D_r$, $d/2<r<1$. Thus if there is no such square, travel along $J$ starting at $B=1$. Until the first radius $6/5$, its phase has a continuous lift in $(-28^\circ,3^\circ)$ between the two forbidden angles, by connectedness. The radius must reach $6/5$ because otherwise the opposite endpoint would be in this same sector.

**Moving the outer mark.** For every $-28\le t\le3$, put $\theta=t\pi/180$, $\alpha=\delta$ and solve $T(C)=0$ in
$$
 |a-(1.4871+0.00251t)|\le0.0024.
$$
The accompanying interval test proves strict endpoint signs and positive real part of $C e^{ik\log |C|}$ in the entire tube. The derivative is
$$
 \frac{dT(C)}{da}=-(1+k^2)\frac{\Im((1-i)A\overline C)}{|C|^2}<0.
$$
Hence there is a unique continuous solution in the tube. The test covers the full angular interval by 256 closed cells, subdividing the $a$ range as needed, and verifies on the root set
$$
 |A|<5/6,\quad |C|<1,\quad |Q|>5/4,\quad
 |Q|>3|C|/2,\quad |B-A|>1,\quad 156^\circ<T(Q)<183^\circ.
$$

Write the moving point of $J$ as $D_r B$ using this phase lift. Use $D_r A,D_r C,D_r Q$ from the continuous branch. Stop at the first $r=6/5$ or $r|C|=1$, whichever happens first. Before and at this time the first and third contacts lie on the original arms. At the stop the predicted corner has radius greater than $3/2$ by the two bounds on $|Q|$.

At the starting point the prediction lies inside the Jordan curve unless a square has already been found. Indeed, start at sufficiently small $s>0$ and use $D_s$ times the initial triple. Its prediction has interior phase and radius less than $d$, so lies inside by local untwisting. Increase $s$ to one. A boundary hit can only be on $J$, because the phase misses the arms. At such a hit $s\ge d/|Q|>d/3$ since $|Q|\le |B|+|B-A|<3$. The side is therefore greater than $d/5$.

Continuing along the moving branch keeps the prediction inside unless a boundary hit occurs. A hit would give the desired square with side greater than $r\ge d$. Thus without the square the terminal prediction is interior. Continuing outward to infinity along its constant twisted phase must meet $J$ at a still larger radius. This proves the conclusion.

### Keeping both inequalities in the sector argument

In fact under the sector restriction we get a compact connected crossing of rhombi with **every side greater than $d/5$**. Here we handle possible tangencies to either forbidden ray, since a single tangency need not yield a persistent zero.

We use the interval form of the degree argument in §2. For a continuous real function on a rectangle whose signs are strictly opposite on the two ends of the path coordinate, its zero set has a compact connected subset spanning the other coordinate. Each path slice has degree $+1$ or $-1$. A clopen separation of the end slices of the zero set would contradict continuation of that degree. This applies to arbitrarily irregular parametrized paths.

In the triangle formula replace $i(B-A)$ by $e^{i\phi}(B-A)$ in **both** $C$ and $Q$. The resulting polygon $A,B,Q,C$ is always a rhombus. Its diagonal ratio $|C-B|/|Q-A|$ is $\tan(\phi/2)$. For both fixed rays the [interval test](../tests/test_spiral_join.py) also verifies that $\Im((1-i)A\overline C)$ is strictly negative on the root box. Thus the implicit function theorem continues the two choices of $a$ for $\phi$ near $\pi/2$ while keeping $T(C)=\delta$. The strict bounds $|Q|>6/5$, $|Q|<2$, $|B-A|>2/5$, $|A|,|C|<1$ persist. For the moving branch the positive derivative factor $\Im((1-i)A\overline C)$ and all endpoint inequalities hold uniformly on the compact tube. With $1-e^{i\phi}$ replacing $1-i$ in that factor, a single continuous solution persists jointly in $\theta,\phi$ near the original band.

Travel along $J$ up to its first radius $6/5$, or to its end if that radius is never reached. Take a real phase lift starting at zero. Consider the **closed** interval between the two original ray phases near zero.

1. If the phase leaves this closed interval, it passes strictly beyond one of the ray phases. Use the path up to a point with that strict inequality. At the start and finish the phase minus the continued ray phase has opposite strict signs, uniformly for $\phi$ sufficiently close to $\pi/2$. Its connected zero set crossing gives actual fourth contacts by scaling by $r=|J(s)|/|Q|$ at those zeros. Indeed $d/2<r<1$, and equality of the lifted phases gives $D_r Q=J(s)$. All sides exceed $d/5$.

2. Otherwise the path stays in the closed interval, even if it touches an endpoint. It must reach radius $6/5$. Run the moving branch at $\phi=\pi/2$ to the stopping point described above. The prediction is then strictly outside the closed Jordan region because its radius is greater than $3/2$ in the specified sector and the rest of its outward twisted ray misses the boundary. Stop slightly earlier so that the strict exterior condition still holds and $r|C|<1$ everywhere up to the new stop. For all nearby angles the continued branch now stays on the arms at $D_r A,D_r C$ with $D_r B$ on $J$, and the terminal prediction stays exterior. Prepend the scaled initial branch for $d/3\le s\le1$, using $D_s$ times the initial triple. At $s=d/3$ the prediction has radius less than $d$ and strictly interior phase. It is inside for all these angles. At the join of the two paths the triples coincide. Throughout, $|B-A|>1$ before scaling, and the scale is at least $d/3$ on the first path and $d$ on the second. Apply the rectangle argument to signed distance of the prediction on the combined path. It gives a connected set of fourth contacts across the angle band. Every such contact uses $J$, since the predicted phase is strictly between the two arm phases.

Both constructions are continuous in the path and angle parameters, and the chosen angle band can be kept strictly inside $(0,\pi)$. The common midpoint and perpendicularity are exact. The two diagonals have lengths $2\sin(\phi/2)$ and $2\cos(\phi/2)$ times the side, so all six distances have positive lower bounds. Restricting to a slightly smaller symmetric **ratio** band before applying the rectangle argument gives the formulation of Theorem A.

### A concrete crossing on the circular join

Take $J$ to be the unit circle arc from phase zero to $216^\circ$ in increasing order at positive pitch. Hold $B=1$, $\alpha=\delta$, and solve $T(C)=0$ with $C=A+e^{i\phi}(B-A)$. At each $\phi$ from $85^\circ$ to $100^\circ$ set $Q=B+e^{i\phi}(B-A)$ and scale the four vertices by $D_{1/|Q|}$. This keeps $A,C,B$ on the arms and places $Q$ on $J$.

The last interval test covers all 512 closed angle cells with $v$ measured in degrees and
$$
 |a-(1.48708+0.00123(v-90))|\le0.0003 .
$$
It checks opposite signs at the two $a$ faces, positive real part after untwisting $C$ and a strict derivative sign throughout. It verifies $|A|<|C|<1<|Q|$, $85^\circ<T(Q)<215^\circ$, and $|B-A|/|Q|>3/4$. Thus this is an explicit continuous path of four distinct centered contacts. Its ratio ranges from $\tan(42.5^\circ)$ to $\tan(50^\circ)$. At $90^\circ$ the square has side strictly between $0.81241$ and $0.81243$ in units of the terminal radius. Reflection gives the other pitch. These numbers concern the circular completion only.

## 7. Verification and remaining question

The [Lean module](../SquarePeg/SpiralClosure.lean) proves the compact connected continuation from the hypotheses of a conserved integer count on clopen pieces, the implication for a square, the six distance bounds and the stated elementary turning and scale estimates. It does not construct the degree on arbitrary Jordan curves. The interval calculations and the reductions in this note are separate from Lean. The diagram uses floating point positions for display only.

The degree, angular continuation and winding arguments are paper proofs. Independent work covered an order-based test, a mixed-order calculation, and the moving outer contact. A separate check reproduced the three-winding table, and a second reader checked the initial sector argument. The lead integrated the signed count, the connected crossing extension and the quantitative circular example. This combined four-agent review did not run the full ten-role plan. The final crossing extension has not had independent external review.

**Remaining issue.** A square-free completion of the exact $216^\circ$ tip would need both a distant excursion in the specified twisted sector and compensating signed counts at every sufficiently short gap on the rest of that same curve. The argument has not excluded both phenomena together. These are necessary conditions only.
