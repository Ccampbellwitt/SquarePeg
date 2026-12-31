# What a radial rise on the connected family forces

Square Peg research · December 29, 2026

**Main result.** For the specified 216° spiral tip, start on the incoming arc at the last mark whose lifted angle is 135° above the global minimum. If the radius does not increase at angular differences of **exactly +90° or −90°** in curve order, there is a square of positive side. The angle and radius may reverse arbitrarily often. No bound on pitch or on the growth factor at other angles is assumed. Section 4 gives the proof.

When there is no backward quarter turn, forward comparisons are needed only at starting angles more than 315° above the minimum. A different sufficient test permits backward increases. It requires nonincrease at exactly +90° and a growth factor at most $1+\sqrt2$ on three physical ray offsets. The new starting point differs from the farthest point used in the [earlier theorem](spiral-support-wall.md).

**Why a further condition is needed in this argument.** There is a [simple completion with an explicit family](quarter-rise-example.md) starting arbitrarily near the prescribed tip and reaching a genuine outward rise at exactly 90°. All three marks remain ordered and the fourth prediction stays inside throughout this motion. That completion has a separate square. The example refutes a proposed inference from the motion alone. It gives no counterexample to the conjecture.

**Further conclusion.** If a square-free completion avoids the large factor, it needs the strict quarter-turn rise and also one of the following.

* A specific backward quarter turn with a third mark halfway round that angular interval.
* A family reaching the pivot with equal radii at a quarter turn. On that same connected family there are strict quarter-turn increases and decreases arbitrarily close to the pivot configurations. The square side stays bounded below.

All of the statements concern the indicated spiral model, including its limiting version below. No unrestricted square theorem is asserted.

## 1. Normalization and the angle inside the curve

Write $P=0$ and orient the Jordan curve positively, starting and ending at $P$. Define $\theta_X$ as a continuous lift of the polar argument along the punctured curve. Write $r_X=|X|$ and measure angles in degrees, with conversion in complex exponentials. Assume
$$
 T_X=\theta_X+360^\circ\log_2 r_X
$$
tends to 0° at the outgoing end and 216° at the incoming end. The exact spiral model has constant values on the two terminal arcs. As in the [earlier proof](spiral-support-wall.md), a global rotation and similarity may be used in choosing the model. Both ends have $\theta_X\to+\infty$.

Let $\Omega$ denote the bounded component. The angle extends continuously to $\overline\Omega\setminus\{P\}$. Indeed by Jordan–Schoenflies this set is homeomorphic to a closed disk with one boundary point removed. It is contractible, so the argument lifts and the integer shift is fixed by the boundary lift. At interior points near $P$ the untwisted angle $T$ stays in $(-\epsilon,216^\circ+\epsilon)$ for any fixed small $\epsilon>0$ once the disk is sufficiently small. To see this, apply the radial untwisting homeomorphism. The two ends lie in narrow cones about the limiting directions. Outside the cones the counterclockwise sector from 0° to 216° is inside and the complementary sector is outside, by the cone and winding argument of §4 of the earlier proof. The missing exterior sector provides a single argument branch. A connected relative neighborhood of $P$ in the closed Jordan domain, still connected after removing $P$, can be chosen inside this disk by the closed-disk parametrization. It fixes the lift of this branch, and contains all domain points sufficiently near $P$.

Thus $\theta\to+\infty$ at $P$ also from the interior. It has a minimum $m$ on the punctured closed domain by compactness away from $P$. An interior point cannot minimize the argument since a short circular motion about the origin decreases it. In particular
$$
 \theta_Q>m\qquad(Q\in\Omega).
$$
Choose $E$ to be the last boundary point with angle $m+135^\circ$. Such a point exists by the boundary minimum and the terminal divergence. All comparisons below are on $W$ from $E$ to $P$, excluding the pivot when taking ratios. One may equally well use an earlier minimum if the hypotheses are available on that longer arc.

## 2. A compact family and its choice of lift

For a moving anchor $B$ going from a small incoming mark $B_0$ back to $E$, take forward marks $B<C<A<P$ in curve order. Write
$$
 C-A=i(B-A),\quad Q=B+C-A,\quad
 a=\theta_A-\theta_B,\quad c=\theta_C-\theta_B,\quad w=C/B=s e^{ic}.
$$
Then
$$
 z=A/B=\frac{1-i}{2}(1+iw),\qquad
 q=Q/B=\frac{1+i}{2}(1-iw).
$$
Use the angular window
$$
 -90^\circ\le c\le270^\circ. \tag{1}
$$
When $q\ne0$, the factor $1-iw=1+s e^{i(c-90^\circ)}$ has an argument $\alpha$ continuous in the open window, in $(-180^\circ,180^\circ)$. Use its one-sided values on the two faces. If $s>1$ these are $-180^\circ$ on the left and $180^\circ$ on the right. If $s<1$ both are zero. There is no discontinuity on this closed parameter window away from $q=0$.

Suppose the curve has no square. The triangles of interest have $Q\in\Omega$ with
$$
 \theta_Q=\theta_B-315^\circ+\alpha. \tag{2}
$$
The difference of the two sides is a continuous integer multiple of a turn and stays zero on the connected family once fixed at a starting solution. In particular $\theta_Q\le\theta_B-135^\circ$, so **no such triangle can reach $B=E$**. This replaces comparison of radii at a farthest anchor.

Here are the compactness details used in both continuations. Anchors are in the fixed compact interval from $E$ to $B_0$. The bound on $c$ keeps $C$ a uniform distance from $P$ since the incoming angle diverges. The mark $A$ can be allowed to reach $P$ in the second argument. If any two marks collide, all three coincide by the triangle equation. In that case $Q\to B$ forces $\theta_Q-\theta_B\to0$ by continuity away from $P$, contradicting (2). A noncollapsed limit with $Q$ on the curve gives a square immediately. Hence under square exclusion the inside solutions with the indicated lift form a compact set, and lie relatively open among the roots subject to the same closed angular and order constraints. There is a positive minimum of $|A-B|$ there. Even without square exclusion, up to a boundary hit collapse is impossible by this same lift separation. At a hit the four vertices $A,B,Q,C$ form a square and all six pair distances are at least its side length. No perimeter order on the curve is required.

We also use two integer labels. Close the forward arcs $B\to C$ and $C\to A$ by the straight return chords and take their winding numbers about $Q$. The chords miss $Q$ since the square has positive side. The integers are continuous on the inside solutions, including when $A=P$. Both start at zero in the calculations below.

**Continuation principle.** On an initial slice a nonzero total Brouwer degree in the mark parameters forces a compact connected set meeting the initial slice and one of the allowed exits, provided the initial roots do not lie on the exits. Indeed, if there is no such component, compactness and the characterization of components by clopen neighborhoods give a clopen part containing the initial slice and disjoint from the exits. It is relatively open among all zeros near each of its points by the strict inequalities and the discrete lift. For each anchor its compact slice can be isolated in an open set in the mark parameters with zero-free boundary. Compactness gives the same isolation for nearby anchors, so homotopy invariance and excision make its degree locally constant. This contradicts the empty slice at $E$. This argument works for multiple starting roots and does not require a continuous choice of any individual root.

## 3. What happens at a backward or forward exit

At either face of (1) we have
$$
 C/B=-is,\quad A/B=(1+s)(1-i)/2,\quad Q/B=(1-s)(1+i)/2. \tag{3}
$$
If $s=1$, then $Q=P$ gives the square. Otherwise we obtain an extra actual mark $X$ on the open segment $PQ$ in the following cases.

* When $c=270^\circ$, close $B\to C$ by its chord. Its winding about $P$ is one, since the return chord adds 90°. Its winding about $Q$ is zero. The return chord misses $PQ$. In units of $B$ it lies on $x-y/s=1$, while on $PQ$ this expression is nonpositive. Thus the open arc $B\to C$ meets the open segment $PQ$.
* When $c=-90^\circ$ and $A\ne P$, write $a=-45^\circ+360^\circ j$ by (3). The change on $C\to A$ is $45^\circ+360^\circ j$. Its return chord adds $-45^\circ$, so this loop has winding $j$ about $P$ and zero about $Q$. The chord lies in $x\ge0,y<0$ and misses $PQ$, which goes into either the first or the third quadrant. Consequently for $j\ne0$ the open arc $C\to A$ meets the open segment $PQ$. For $j=0$ the winding difference vanishes and the argument stops.

This uses only constancy of winding along a path avoiding a loop. The relevant loop need not be simple.

### The factor forced by the extra mark

Let $K=1+\sqrt2$, $r=|A/B|$ and $x=|X/B|$. We have
$$
 \sqrt2\,r=1+s,\qquad \sqrt2\,x<|1-s| .
$$
In each case above, **a later radius exceeds an earlier radius by a factor strictly greater than $K$**.

For $s<1$, both $C$ and $X$ precede $A$. Use
$$
 \frac rs=\frac{1+s}{\sqrt2\,s},\qquad
 \frac rx>\frac{1+s}{1-s}.
$$
The first quantity exceeds $K$ when $s<\sqrt2-1$, and the second exceeds $K$ when $s\ge\sqrt2-1$.

For $s>1$ at the forward exit, both $B$ and $X$ precede $C$. If $s>K$ we are done. Otherwise $s/x>\sqrt2\,s/(s-1)\ge K$. At the backward exit $X$ is between $C$ and $A$. If $s>K$ then $r>K$, and otherwise $r/x>(1+s)/(s-1)\ge K$. The estimates include the threshold cases because $X$ is strictly before $Q$ on the radial segment. A large ratio here is an ordered comparison of radii. The argument places no lower bound on the lifted angle of that particular pair.

### The gain test only needs three angular offsets

For the factor $K$ alone the previous comparisons can be restricted to ordered points whose rays differ by **45°, 90° or 270° modulo a turn**. This use of rays is different from the exact lifted advance of 90° in (5).

In (3) the respective ray angles of $B,C,A$ are $0^\circ,270^\circ,315^\circ$ in units of $B$. The extra point $X$ is on the ray at 45° if $s<1$ and at 225° if $s>1$. The following table lists sufficient gain comparisons.

| Exit | Earlier to later pair | Physical angle differences modulo 360° |
|---|---|---|
| Either, $s<1$ | $C\to A$ or $X\to A$ | 45° or 270° |
| Forward, $s>1$ | $B\to C$ or $X\to C$ | 270° or 45° |
| Backward, $s>1$ | $B\to C$ or $X\to A$ | 270° or 90° |

In the last row, use $s>K$ directly for the first pair. For $s\le K$ the estimate $r/x>K$ gives the second. No bound on the radial gain of other pairs enters §3. In particular in the absence of any backward quarter turn only the first two rows matter.


## 4. A strict rise at exactly a quarter turn

First keep
$$
 135^\circ\le a\le495^\circ. \tag{4}
$$
At a sufficiently small model anchor the two real residuals of $C-A=i(B-A)$ in the curve parameters have exactly one initial inside solution. Indeed on the exact arm $z=2^{-a/360}e^{ia}$ and $Z=i+(1-i)z$ is strictly in the upper half-plane throughout (4). Hence the only admissible $c$ lies in the original interval $(0^\circ,180^\circ)$ even in (1). The [two-root computation](spiral-support-wall.md) excludes the first root by its outside sign. At the second, $377.20^\circ<a<377.22^\circ$, the prediction has modulus greater than $|B|$ and its untwisted angle on (2) is strictly between 0° and 216°. The [starting boxes](../tests/test_quarter_rise.py) give $146^\circ<\arg q+360^\circ\log_2|q|<147^\circ$, so the selected untwisted angle is between 2° and 3°. The simple inside zero has degree of magnitude one. Its two return loops lie in the disk of radius $|B|$, hence have zero winding about $Q$.

At a limiting tip the same degree follows by the small-rectangle homotopy of §4 of the earlier proof. The enlarged $c$ window adds no model zero and the strict inside and lift tests are stable on the small inside rectangle. To keep the loop winding argument valid under folds, choose $B_0$ to maximize radius on a sufficiently short closed terminal arc instead. All later points then have radius at most $|B_0|$ and these choices tend to the pivot. The loop argument applies unchanged.

The degree continuation forces one of the four angular faces. An exit in $c$ gives the factor of §3 because the only possible $a$ there is 315°, giving $j=1$. On either $a$ face, setting $r=|A/B|$ gives
$$
 C/B=i(1+\sqrt2 r),\qquad c=90^\circ,\qquad
 |C|=|B|+\sqrt2 |A|,\qquad Q/B=e^{i45^\circ}(\sqrt2+r). \tag{5}
$$
Thus a square-free completion has either the large gain in §3 or an exact quarter-turn rise of this form. In particular the factor test together with nonincrease at exactly +90° implies a square. The [example](quarter-rise-example.md) reaches (5) at 495° while retaining the initial lift and order, so the geometry of the family up to that exit admits a genuine increase.

### A test with no factor bound

There is a simpler obstruction in the same proof. **No numerical bound on radius gain is needed if the radius does not increase at lifted differences of exactly $+90^\circ$ or $-90^\circ$.** There is no comparison hypothesis at intermediate angles. In particular no tests are imposed on all pairs in an interval of angular differences.

Indeed in either row of (3) with the extra hit $X$, we always have $X$ before $A$ and
$$
 |X|<|Q|=\frac{|1-s|}{\sqrt2}\,|B|
      <\frac{1+s}{\sqrt2}\,|B|=|A|.
$$
The rays $PX$ and $PA$ are perpendicular. Thus $\theta_A-\theta_X$ is a nonzero odd multiple of 90°. Split that advance or retreat into steps of the corresponding signed 90°, by taking successive first hits of intermediate levels and retaining the prescribed final endpoint. The intermediate marks are strictly ordered by continuity even if the angle reverses. The strictly positive net radial increase forces a strictly positive increase in at least one step. This excludes both $c$ faces. Equation (5) already supplies a positive increase at a single forward quarter turn on either $a$ face. This proves the test.

There is a further simplification when no ordered pair on $W$ retreats by a full 90°. In that case it suffices to check **forward** 90° comparisons starting at $U$ with $\theta_U>m+315^\circ$. The backward exit is absent. At (5) the lift has $\alpha=0$ so $m<\theta_Q=\theta_B-315^\circ$. For the remaining $c=270^\circ$ exit, $X$ lies between $B$ and $C$. Its lifted angle relative to $B$ is strictly between $-90^\circ$ and $360^\circ$, by the retreat restriction applied on both sides of $X$. It is therefore 45° if $s<1$ and 225° if $s>1$. In the former case $\theta_Q=\theta_B-315^\circ$, and in the latter $\theta_Q=\theta_B-135^\circ$. In both cases $\theta_X>m+360^\circ$. Since $a=315^\circ$, the advance from $X$ to $A$ is respectively 270° or 90°, and each step above starts above the required threshold.

These tests are sufficient. For a square-free completion the forced increase must arise on one of the specified triangles or on a subarc singled out by its segment hit. This does not forbid an arbitrary boundary from having such an increase.


### A family with arbitrarily large actual rises

The last test permits growth that is unbounded across examples even at a forward quarter turn. Here is an explicit construction showing the scope. Parametrize the incoming arm by increasing angle $x\ge0$ in degrees. Let $f=1$ through 720°, decrease it linearly to zero by 810°, and keep it zero thereafter. Let $b$ be the triangular function supported on $[240^\circ,300^\circ]$, with value one at 270° and zero at the endpoints. For any $M>1$ set
$$
 R(x)=2^{-x/360}\exp\!\big(M f(x)\cos^2(2x)+M b(x)\big).
$$
Give the outgoing arm radius $D(x)=2^{0.4}R(x+360^\circ)$ in decreasing angle. Join the arms at angle zero by the radial segment from $D(0)$ to $R(0)$, and include the common limit at the origin. The function $\cos^2(2x)$ has period 90°. Since $b(x+360^\circ)=0$ for $x\ge0$ and $f$ is nonincreasing,
$$
 R(x+360^\circ)\le R(x)/2,\qquad R(x+360^\circ)<D(x)<R(x).
$$
Thus successive strips of radii are disjoint on every ray. This gives a simple closed curve with positive orientation, by the same strip argument as in the [connected example](quarter-rise-example.md). Rotation by 216° and a common choice of lift give the specified limiting phases, in fact exact on both tails. Angular differences are unchanged.

Here $x$ is the lifted angle measured from its minimum, so the shortened arc starts at $x=135^\circ$. Once $x>315^\circ$, $R(x+90^\circ)\le2^{-1/4}R(x)$ and the no-retreat test proves a positive square for every $M$. Yet
$$
 \frac{R(270^\circ)}{R(180^\circ)}=2^{-1/4}e^M,\qquad
 \frac{R(540^\circ)}{R(405^\circ)}=2^{-3/8}e^M .
$$
The first gain is over exactly 90° and the second over 135°. Both can grow without bound. Every farthest point lies in the added bump for $M>1$, since $R(270^\circ)>e^M$ and outside the bump $R\le e^M$. Thus the second comparison violates the earlier 90°–180° nonincrease test even when begun at a farthest point.


## 5. Continuing beyond those two faces

We now remove (4) altogether. Parametrize $C$ on the remaining arc after $B$ and compute both $A$ and $Q$ from §2. Use the scalar residual equal to signed distance of $A$ from the curve, positive inside. At a zero, require that the unique boundary parameter of $A$ lies after $C$ and at or before the pivot. The latter endpoint $A=P$ is an allowed exit. Away from that endpoint the order condition is relatively open by continuity of the inverse Jordan parametrization. We keep (1), the inside condition and (2). This gives an independent continuation with a different initial count.

### Why the initial count is odd

On the model incoming tail put $s=2^{-c/360}$. Use continuous arguments of $1\pm iw$ on the right half-plane for $0<c\le270^\circ$. Write
$$
 F_A=-45^\circ+\arg(1+iw)+360^\circ\log_2|z|,\qquad
 F_Q=45^\circ+\arg(1-iw)+360^\circ\log_2|q|-144^\circ .
$$
The selected inside condition is $0<F_Q<216^\circ$. The incoming condition on $A$ is $F_A\in360^\circ\mathbb Z$. In radians let $\lambda=\log 2/(2\pi)$. Differentiation gives
$$
 F_A'=-(\lambda+\lambda^{-1})\frac{s\cos c}{|1+iw|^2},\qquad
 F_Q'=(\lambda+\lambda^{-1})\frac{s\cos c}{|1-iw|^2}.
$$
Indeed $w'=(-\lambda+i)w$ and the phase derivative of a nonzero complex function is the imaginary part of its logarithmic derivative plus $1/\lambda$ times the real part. The signs reverse at 90°.

The [outward integer enclosures](../tests/test_lifted_seed.py) place the maximum of $F_Q$ between 37° and 38° and its two zeros in $(46.902^\circ,46.903^\circ)$ and $(133.319^\circ,133.320^\circ)$. At those zeros $F_A$ is respectively between $-343^\circ$ and $-342^\circ$, and between $-471^\circ$ and $-470^\circ$. Its minimum lies strictly between $-1180^\circ$ and $-1179^\circ$. Therefore the selected levels are

| Part of the interval | Incoming levels of $F_A$ | Signed contribution |
|---|---|---:|
| Decreasing | $-360^\circ,-720^\circ,-1080^\circ$ | $+3$ |
| Increasing | $-1080^\circ,-720^\circ$ | $-2$ |

Decreasing phase crosses the incoming ray into the interior. Between the two zeros of $F_Q$ one has $|z|<s<1<|q|$ by the same certificate. Every incoming root has the correct order, both winding labels are zero and no outgoing root contributes. Thus the degree on the inside incoming roots is $+1$.

### Stability under folds close to the tip

One can verify this scalar degree at a limiting tip by returning to the two-parameter residual of §4. This avoids assuming the phase graphs are monotone. For the terminal maximizing anchors above, $c\ge-o(1)$ and $s=2^{-c/360}(1+o(1))$ uniformly on (1). The model expressions $1\pm iw$ have positive lower bounds in modulus on $[0,270^\circ]$, including at zero. Hence $|A/B|$ stays bounded away from zero on any initial zero. Subtraction of the lifted $T$ values then bounds $a$ and puts all selected zeros in arbitrarily small rectangles about the five regular model pairs. No endpoint of the inside interval is an incoming zero. Nor can $A=P$ occur on the initial slice.

At each model pair the derivative of the complex residual in the $A$ parameter is a fixed nonzero complex multiple of the nonzero model tangent. In the $C$ parameter the transverse sign after solving for $A$ is the signed distance crossing above. Thus the two-dimensional local signs agree with the displayed signs up to one common orientation factor. Explicitly use $A_{\rm predicted}-A_{\rm actual}$ and columns in the order $(c,a)$. The second column is minus the forward tangent, and the determinant with the first column is positive when the predicted mark crosses to the left of the forward tangent. The roots are regular by the phase derivatives. They have $0<c<a$. On each small rectangle the degree of the actual angle map is $+1$ by deforming both copies of the same lifted angle to linear interpolation on a parameter triangle ending beyond both angular windows. The boundary maps to $c=0$, $c=a$ or the final $a$, missing the rectangle. The actual residual is uniformly close to the model residual at the actual angles. Excision and the zero-free rectangle boundaries give the same signed total. The same two-parameter residual can be used throughout the continuation with $A=P$ a parameter endpoint. This argument does not require the scalar signed distance to be differentiable on a folded arc.


## 6. The remaining two configurations with moderate radial gains

Assume now that the ordered pairs on $W$ at the three offsets of §3 satisfy $r_V\le K r_U$ for $U$ before $V$. By §4 a square-free completion must attain (5). Apply the independent continuation of §5. The only destinations still possible on this second connected set are

1. $c=-90^\circ,\ a=-45^\circ$ and (3), with $s\ne1$, or
2. $A=P$, in which case
   $$
   C=iB,\quad c=90^\circ,\quad Q=(1+i)B,\quad
   \theta_Q=\theta_B-315^\circ,\quad |Q|=\sqrt2\,|B|.
   $$

Indeed the $270^\circ$ destination is impossible by §3. At $-90^\circ$ every integer $j\ne0$ is impossible by the other return loop. At $A=P$ the displayed relations follow from the triangle equation and (1)–(2). The angle $a$ itself is undefined at the pivot. This is a boundary mark of a nonzero triangle, **not a collapse**. The prediction $Q$ is still inside under the square-free hypothesis.

There is an additional restriction in the pivot case. On the component joining the initial slice to that endpoint, $a$ tends to $+\infty$ as $A\to P$ since the anchor angles are bounded. For any high level, truncate $a$ above it and set the value at the pivot equal to the truncation bound. The result is continuous. Connectedness therefore gives all sufficiently high finite levels on the same set. At
$$
 a=135^\circ+360^\circ n\quad\text{and}\quad a=315^\circ+360^\circ n
$$
for large positive integers $n$ we have respectively
$$
 c=90^\circ,\qquad
 r_C-r_B=+\sqrt2\,r_A\quad\text{and}\quad r_C-r_B=-\sqrt2\,r_A .
$$
For the second equality $r_A/r_B\to0$ uniformly as the levels grow, so $1-\sqrt2\,r_A/r_B>0$. The lower bound on $r_B$ follows from the compact anchor interval. The convergence of $r_A$ follows since the lifted angle stays bounded on every compact portion of $W$ away from the pivot. Both sequences approach the set of pivot configurations in parameter space by compactness. They need not converge to the same pair $B,C$ or occur in order on a parametrized path. Neither sequence approaches a zero side.

In the backward case, if the component also reaches the pivot the preceding conclusion applies. Otherwise $a$ is continuous on the component and must pass 315° and 135° on its way down from the initial levels. The initial incoming roots have $a>315^\circ$. For the first root this is the 377° solution, and for the other levels $F_A=-720^\circ,-1080^\circ$ the formula $a=\arg z-F_A$ gives $a>315^\circ$ as well. At 315° a negative value of $1-\sqrt2\,r_A/r_B$ would give a $c$ face with nonzero winding difference, already excluded, and zero would give $C=P$. Hence a quarter-turn decrease and a quarter-turn increase occur on this component too.

**Consequence.** With the factor bound, it suffices to exclude the single backward configuration and the equal-radius pivot configuration with its inside lift. For example the first is absent if no later mark backtracks by 90° or more. The second is absent if the quarter-turn differences near the set of possible pivot configurations are all weakly of one sign. These are conditions on the relevant arc. None follows from Jordan simplicity in this proof.

## 7. Verification and scope

The [Lean module](../SquarePeg/LiftedRise.lean) checks the lift comparison given the angle law, the quarter-turn identities, radial norms, the strict gain from a supplied segment hit, the extraction of an increasing step from a finite sequence, the pivot identity and the intermediate levels on a supplied connected set. The Brouwer degree, the interior angle construction, the loop windings and the complete geometric statements are paper proofs. The [five-root enclosures](../tests/test_lifted_seed.py), [earlier initial brackets](../tests/test_wide_spiral.py) and [moving example](../tests/test_quarter_rise.py) are integer interval computations. The example uses 2,000 closed parameter intervals.

The lead integrated the two window arguments and checked the algebra and code. One collaborator developed the lift and signed seed count. A second checked the endpoint, the backward winding, the factor bound and the aggregate continuation. The lead added the exact signed quarter-turn refinement. A second reader checked that argument, its threshold and its example. A third collaborator built the moving example and its interval checks. This internal review used three additional AI agents with overlapping tasks. A full ten-role review and external peer review did not run.

The next unresolved step is to link the positive and negative quarter-turn comparisons near the pivot to a fourth contact, or to exclude the specific backward case. A gain above $1+\sqrt2$ is a separate possibility. The unrestricted conjecture remains open.
