# A return quadrant without a small relative gain

December 30, 2026

This is a paper deduction for the surviving order on the [marked 216° family](side-passage.md). It removes the upper bound $N/m<\sqrt2$ from the fixed-sector refinement in [PR 282](https://github.com/Ccampbellwitt/SquarePeg/pull/282). The proof gives a connected return over at least 90°. On the 45° ray the moving middle mark stays a definite fraction of the predicted displacement away from that line. Strict separation of the two sets remains open.

## 1. Hypotheses and conclusion

Use the trapped lifted crossings and the unequal nearest barriers of [Interior excursions, §§1–4](interior-excursion.md). In particular the limiting gap has width 45°. Keep the original component and the connected lift constructed **before** clipping. The order is $B<X<C<A$ in the supporting cut. The side is $s=|A-C|>0$, with
$$
 B=C+(1+i)(A-C),\qquad Q=C+i(A-C)\in\operatorname{int}D,\qquad
 X=(1-\ell)A+\ell Q,\quad 0<\ell<1 .
$$
Write $m=\max|C|$, $N=\max|Q|$ on a clipped piece, with the shrinking end at zero. Let a star denote a single configuration attaining $|C_*|=m$. Rotate each piece to $C_*=m>0$. Angles are in degrees. The following inputs are important.

* The maximum side is $O(m)$, $m<N=O(m)$, and the low side and low middle radius are $o(m)$. The low readings $|V_R|<10$ hold uniformly for boundary observers with $|R|\ge m$, where $V_R=\Theta_R(C)-\Theta_R(Q)$.
* The nearest outgoing mark $D^+$ has modulus $o(m)$. The local arc from every $C$ to $D^+$ lies in the closed disk of radius $m$, and $C_*<D^+$. The $C$ projection is an interval. At $D^+$ any two sufficiently near earlier and later boundary marks have earlier minus later reading in $[45-2e,675+2e]$ for each fixed $e>0$ on sufficiently late pieces. This is [the moving sector estimate](diagonal-fibers.md#3-moving-the-interior-sector), unchanged by the rotation.
* Use the [disk lifts](angle-observer.md) and the [three readings at the middle mark](diagonal-fibers.md). Normalize $\Theta_{C_*}(D^+)=180+o(1)$. Put $a=\Theta_{C_*}(A_*)$ and $\psi=\Theta_{C_*}(Q_*)$. Then
$$
 \psi=a-270,\qquad \Theta_{C_*}(B_*)=a+45,\qquad
 \Theta_{C_*}(X_*)=a+\delta,\quad
 \delta=\arctan\frac{\ell_*}{1-\ell_*}.
$$
* By [the moving-level test](interior-excursion.md#2-a-whole-interval-of-directions-on-one-boundary-arc), each closed interval in $(a-270,a)$ is the range of $\Theta_{C_*}(W)$ on a single boundary arc after $A_*$ where $V_W(*)>180$.

On every sufficiently late piece,
$$
 45<a<270,\qquad -225<\psi<0 .
$$
There is a returning boundary arc after $D^+$ and a compact connected set of pairs $(W,k)$ over that entire arc, with $k$ in the given lifted piece, such that
$$
 W=m+r e^{i\theta},\qquad Q(k)=m+\rho e^{i\theta},\qquad
 0<r<\rho\le\frac{N-m}{\cos\theta}.
$$
Here $\theta$ ranges over $[0,45]$ and the exponential denotes the unit vector at that degree angle. In particular on the positive real ray the order is $m<W<Q(k)\le N$. The $C$ at that configuration need not be $C_*$.

## 2. Compare both boundary marks at the same retreat

For any outward mark $T$ with $\operatorname{Re}T\ge m$, $T\ne C_*$ and $|T|=O(m)$ write
$$
 \theta_T=\arg(T-C_*)\in[-90,90],\quad
 \phi_T=\arg T\in(-90,90),\quad
 \Theta_{C_*}(T)=\theta_T+360j_T .
$$
It lies strictly outside the support disk. If later than $C_*$, it is later than $D^+$. On the arc $C_*\to D^+$ the direction viewed at $T$ stays in the inward half-plane, so
$$
 \Theta_T(D^+)-\Theta_T(C_*)=\phi_T-\theta_T+o(1).
$$
The error is uniform even if $|T-C_*|/m\to0$, since the only approximation uses $|D^+|/|T|\to0$.

For either order, the [positive triple identity](diagonal-fibers.md#4-excluding-the-order-c-a-b-for-every-positive-gap) gives
$$
 \Theta_{D^+}(T)-\Theta_{D^+}(C_*)=\phi_T+360(j_T-1)+o(1).                    \tag{1}
$$
Indeed for earlier $T$ use the triple $(T,C_*,D^+)$, and for later $T$ use $(C_*,D^+,T)$. These differ only by a cyclic shift. The sum equal to 180 is
$$
 [\Theta_T(D^+)-\Theta_T(C_*)]+
 [\Theta_{C_*}(T)-\Theta_{C_*}(D^+)]+
 [\Theta_{D^+}(C_*)-\Theta_{D^+}(T)] .
$$

For the outward $W$ in the moving-level test, $|W|>m$ keeps it off the entire $C$ projection. Its low $V_W$ is below 10 and $V_W(*)>180$. At an intermediate configuration $V_W=180$, hence $W\in(C,Q)$ and $|W|<N$. In particular (1) applies. Uniformly for $|\theta_W|\le45$, the absolute polar angle $|\phi_W|$ stays strictly below 45 with a fixed margin. Indeed $W/m=1+u e^{i\theta_W}$ for $0\le u\le1+N/m$, a bounded interval. By compactness the same holds on $|\theta_W|\le45+\eta$ for some $\eta>0$. Choose $e$ small relative to this margin. Since $C_*$ is earlier and $W$ later at $D^+$, (1) forces $j_W=0$ in this enlarged sector. All translates
$$
 [-45-\eta,45+\eta]+360j,\qquad j\in\mathbb Z\setminus\{0\},
$$
are therefore forbidden to the open interval $(a-270,a)$. Every complementary interval away from the one containing zero has length $270-2\eta<270$. Hence $-45\le a\le315$.

Suppose now $a\in[-45,45]$ or $a\in[270,315]$. Both $A_*$ and $B_*$ are outward. Their sheet integers coincide, both zero in the first case and both one in the second. Subtract (1) for the two marks. Since $B_*$ is earlier and $A_*$ later than $D^+$, we get
$$
 \phi_{B_*}-\phi_{A_*}\ge45-2e-o(1).
$$
But $A_*=m+s_* e^{ia}$ and $B_*=m+(1+i)s_*e^{ia}$ imply
$$
 \operatorname{Re}(B_*\overline{A_*})-\operatorname{Im}(B_*\overline{A_*})
   =m^2+ms_*(\cos a-\sin a)\ge m^2 .
$$
Divide by $\sqrt2 |A_*||B_*|=O(m^2)$. The sine of $45-(\phi_{B_*}-\phi_{A_*})$ has a positive uniform lower bound. Both polar angles are in $(-90,90)$, so their difference is bounded strictly below 45 with a fixed margin. Taking $e$ sufficiently small gives the contradiction. In particular no comparison between $N/m$ and $\sqrt2$ is needed.

## 3. The earlier diagonal mark

If $45<a\le90$ then $a+\delta>90$. Otherwise $A_*,X_*$ are outward, both have sheet zero, and the same argument gives $\phi_{X_*}-\phi_{A_*}\ge45-2e-o(1)$. Put $F(u,v)=\arg(1+u e^{iv})$ for $0\le v\le90$ and $u\ge0$. It is nondecreasing in $u$. On $0\le u\le K$ the angular derivative satisfies
$$
 \partial_v F=1-\frac{1+u\cos v}{1+2u\cos v+u^2}
 \le 1-(1+K)^{-2}.
$$
Use $|X_*-C_*|=s_*\sqrt{(1-\ell_*)^2+\ell_*^2}\le s_*$ and take $K$ bounding $s_*/m$. We obtain
$$
 \phi_{X_*}-\phi_{A_*}\le F(s_*/m,a+\delta)-F(s_*/m,a)
 \le(1-(1+K)^{-2})\,45 .
$$
This contradiction proves the assertion. In particular if $a\to45$, then $\liminf\ell_*\ge1/2$ at the maximizing configurations themselves. This uses the earlier mark on the original diagonal fiber.

There is a further restriction on the relative side $t=s_*/m$. Put $d=\sin a-\cos a$. For $45<a\le90$ the following alternatives exhaust the sufficiently late pieces.

* Both $|B_*|,|X_*|<m$ and $t<d$.
* $|B_*|\ge m$ and $td\ge1-o(1)$. In this case $|X_*|\ge m$ also requires
$$
 \ell_*(t^2-1)\ge (1-\ell_*)|A_*/m|^2-o(1).
$$

To see this, extend (1) to either earlier mark $T=B_*,X_*$ with $|T|\ge m$. Its direction $\theta_T$ is now in $(0,180)$, and $0<\phi_T<\theta_T$. The supporting half-plane based at $T$ with outward normal $T$ contains the disk on its inward side. No point on $C_*\to D^+$ equals $T$, by order. Viewed from $T$ the change of argument on that arc is still $\phi_T-\theta_T+o(1)$ since both endpoint directions are in this half-plane and $\phi_T-\theta_T$ lies in $(-90,0)$ by $|T|\ge m$. Thus $\phi_T-\phi_{A_*}\ge45-o(1)$, taking the angular margin arbitrarily small. The difference is below 180, so
$$
 \operatorname{Re}(T\overline{A_*})-\operatorname{Im}(T\overline{A_*})\le o(m^2).
$$
For $B_*$ the left side is $m^2(1-td)$. For $X_*$ it is $(1-\ell_*)|A_*|^2+\ell_*(m^2-s_*^2)$. If $|B_*|<m$, expanding its square gives $t<d$ and
$$
 \operatorname{Im}(X_*\overline{A_*})=\ell_*m^2 t(t-d)<0 .
$$
This would contradict $45-o(1)\le\phi_{X_*}-\phi_{A_*}<180$ if $|X_*|\ge m$. This proves the alternatives. In particular $a\to45$ forces $s_*/m\to0$ as well as the stated bound on $\ell_*$.

At the other end, $225\le a<270$ forces $|A_*|\le m$ and hence $t\le-2\cos a$. Indeed if $|A_*|>m$, it occurs after $D^+$. Use the same supporting half-plane calculation at $A_*$ in the lower half-plane, now with $\theta_{A_*}=a-360\in[-135,-90)$ and $\theta_{A_*}<\phi_{A_*}<0$. The outward $B_*$ is on the same sheet $j=1$. The earlier and later comparison again gives $45-o(1)\le\phi_{B_*}-\phi_{A_*}<135$, impossible by the determinant estimate of §2 since $\cos a-\sin a\ge0$. Thus $a\to270$ also forces $s_*/m\to0$.

## 4. A simultaneous return and prediction

The full closed interval $[0,45]$ lies in $(a-270,a)$. Choose the single returning arc of §1. Every $W$ on it lies outside the support disk and after $D^+$. For this fixed $C_*$ use
$$
 f(k,W)=\Theta_W(C_*)-\Theta_W(Q(k))-180 .
$$
At the starred configuration it is positive. At the low configuration the turn from $C_*$ to the low middle mark seen from $W$ is $\phi_W-\theta_W+o(1)$ by the inward half-plane and the low radius. Its magnitude is at most $45+o(1)$, so the low $V_W$ bound makes $f$ negative. The [crossing lemma](interior-excursion.md#4-a-return-with-a-connected-family-of-near-contacts) gives a compact connected set of zeros projecting onto the entire arc. At a zero, $W$ is strictly between $C_*$ and $Q(k)$. Projecting onto the real axis gives the claimed bound. At $\theta=0$ this also gives $N-m>\sigma(m)$ for the detour modulus in that same reference, since $|D^+|<m/2$ lies on the intervening boundary arc.

The same proof gives **at least a closed quadrant** on one connected set. In the three ranges $a\le90$, $90<a<180$ and $a\ge180$, respectively, use
$$
 [-90,45],\qquad [-90,90],\qquad [0,90].
$$
Each interval still lies inside the open fan, and includes $[0,45]$. On the enlarged interval the low turn bound is $90+o(1)$, which still suffices. The uniform radial bound $\rho\le\sqrt{N^2-m^2}$ follows by squaring, including at the tangent ends. The sharper bound $(N-m)/\cos\theta$ applies when $\cos\theta>0$.

The inequality is strict at each positive scale. Its relative size can still tend to zero. As a check on an attempted shortcut, take $m_j=4^{-j}$ and arbitrary $0<d_j<m_j/4$. The two arcs $m_j+d_j e^{i\theta}$ and $m_j+2d_j e^{i\theta}$ on $[-90,90]$ are disjoint at all these scales and admit the connected radial pairing. They test only the final sector and order conditions. They do not realize the Jordan curve, the marked triangle equations or the observer hypotheses. The [single-curve construction](nested-quadrant.md) also realizes the equations and the winding labels, even with positive local degree. The [outgoing arm argument](outgoing-limit.md) rules it out as a realization of the full crossing.

## 5. The moving triangle cannot point freely beyond the support

The [zero opposite winding](nearest-winding.md#1-trapping-and-the-middle-mark) gives an additional test involving the actual $A,B,C$ associated to a prediction. These marks can differ from the starred ones. Keep the fixed frame $C_*=m$ from §1. We use $|A|\le M<N$, with $M$ as in [the support comparison](interior-excursion.md#1-a-sector-based-at-a-fixed-observer).

Suppose the chord $[A,B]$ misses the whole local arc $\Gamma[C,D^+]$. Here $C\le D^+$ by the clipping. Necessarily $B<C\le D^+<A$, since $A\le D^+$ would already give a meeting at $A$. The positive arc $A\to B$ closed by the chord $BA$ has winding zero at $C$. This stays zero at $D^+$ because the entire arc from $C$ to $D^+$ avoids that loop, by the order and the supposition.

Consequently $\Theta_{D^+}(B)-\Theta_{D^+}(A)$ is the direct turn from $A$ to $B$ on the chord, strictly between $-180$ and $180$. The earlier and later estimate makes it at least $45-o(1)$. For $A'=A-D^+$ and $B'=B-D^+$ this gives
$$
 \operatorname{Re}(B'\overline{A'})-\operatorname{Im}(B'\overline{A'})\le o(m^2)
$$
by the sine comparison of §2 and the upper bounds $|A|,|B|=O(m)$. No lower bound on these lengths is needed. Since $D^+=o(m)$ and $Q-A=(1+i)(B-A)$, we obtain the uniform implication
$$
 [A,B]\cap\Gamma[C,D^+]=\varnothing
 \quad\Longrightarrow\quad
 \operatorname{Re}(Q\overline A)
 =\operatorname{Re}(B\overline A)-\operatorname{Im}(B\overline A)
 \le o(m^2).                                                    \tag{2}
$$
In particular whenever $\operatorname{Re}(Q\overline A)\ge c m^2$ for fixed $c>0$ on late pieces, the chord must meet the **actual boundary arc** from $C$ to the retreat. If $A>D^+$ the meeting is in the open chord.

Suppose now $\operatorname{Re}Q\ge m$ and $\operatorname{Re}A>m$. Then $B=Q+A-C$ gives $\operatorname{Re}B>m$ too. The whole chord lies strictly to the right of the support line, hence cannot meet the indicated arc inside the disk. Thus (2) applies.

If $N/m\le b_0$ for some fixed $b_0<\sqrt2$, the scalar product $\operatorname{Re}(Q\overline A)$ is at least $m^2-(N^2-m^2)\ge(2-b_0^2)m^2$ whenever both real-part hypotheses hold. Thus on **every** sufficiently late piece in this regime,
$$
 \operatorname{Re} Q\ge m\quad\Longrightarrow\quad\operatorname{Re} A\le m .
$$
In particular the entire connected outer prediction family in §4 has its corresponding apex on the other side of the support line or on that line.

There is a strict determinant sign at 45° **without** the small-gain hypothesis. At any pair in §4 on that ray write
$$
 Q=(m+b,b),\qquad C=(m-d,-d-e),\qquad b>0,\quad d\ge0 .
$$
Here $e=\det((1,1),C_*-C)$. If $e\ge0$, then $|C|\le m$ implies $0\le d\le m$ by $(m-d)^2+d^2\le m^2$. We obtain
$$
 A=(m+b+e,-b-2d-e),\qquad
 \operatorname{Re}(Q\overline A)=m^2+2b(m-d)+me\ge m^2 .
$$
Since $\operatorname{Re} A>m$, this violates (2). Hence $e<0$, even when $s_*/m$ tends to zero. The equality cases $d=0$ and $d=m$ were included in the contradiction.

For $a<180$ the connected set in §4 includes the lower tangent and the 45° ray. The continuous determinant $\det(Q-C_*,C_*-C)$ is nonnegative at the lower tangent and strictly negative at 45°. At a zero the order along a line is $C,C_*,W,Q$, allowing $C=C_*$. Indeed $\operatorname{Re}C\le m$ and only $C_*$ attains equality in the support disk. At a tangent zero this forces $C=C_*$. The arc between $C,C_*$ stays in the support disk, so viewed from $W$ the two collinear marks on the same ray have equal readings. In particular $V_W(k)=180$. This extends the collinearity test to the low end of the angular range without requiring a noncollapsing side. The extra mark still falls strictly short of $Q$.

## 6. A quantitative obstruction at the 45° ray

Use the displacement from $C_*$ at the paired configuration as the
unit of comparison. Write
$$
 Q=(m+p,z),\qquad C=(m-d,c),\qquad h=d+c,\qquad 0\le z\le p,\quad p>0 .
$$
The coordinates give
$$
 A=(m+z-h,c-p-d),\qquad B=(m+p+z-c,z-p-d).
$$
If $h\le z$, the chord $[A,B]$ misses the entire support disk. In fact
$A_x\ge m$ and $B_x\ge m+p$. If $A_x=m$ then $A_y=z-p-2d$ is strictly
negative. Equality would require $d=0$ and $z=p$, but $d=0$ forces
$c=0$ by the disk constraint and then $h=z=0$, impossible.

Put $P=m+p+z$. Whenever $h\le z$, (2) therefore gives
$$
  o(m^2)\ \ge\ Q\cdot A
   =m(m+p-z)-Ph+2z(m+c)
   \ \ge\ m(m+p-z)-Ph .
$$
This is uniform over the entire piece. In particular every strictly
outward **radial** prediction has $h>0$ and $A_x<m$. For $0\le z\le p$
either $h>z$ or
$$
 h\ge \frac{m(m+p-z)-o(m^2)}{m+p+z}.
$$
The second alternative requires $z(m+p+z)\ge m(m+p-z)-o(m^2)$.

At $p=z=b$, choose a fixed $K\ge1$ with $b\le K m$ on all late pieces,
possible by §1. Let $\rho=|Q-C_*|=\sqrt2 b$. Then
$$
 h\ge\min\!\left(b,\frac{m^2}{2(m+2b)}\right),\qquad
 -\det(Q-C_*,C_*-C)=b h\ge\frac{\rho^2}{4K(1+2K)} .               \tag{3}
$$
If $b/m\le 1/2-\eta$ for any fixed $0<\eta<1/2$, the second alternative
is impossible on late pieces. Then $h>b$ and the determinant lower bound
improves to $\rho^2/2$ with strict inequality. In particular this applies
when $N/m\to1$.

**What this excludes.** The moving $C$ cannot approach the line through
$C_*,W,Q$ to within $o(\rho)$ at this ray. Its distance from the line
is at least $\rho/(4K(1+2K))$, and exceeds $\rho/2$ in the small-gain
case. The side is at least $b$ from the horizontal displacement of
$C$ to $Q$. This rules out alignment even in the limit measured in
units of $\rho$. It gives no positive absolute lower bound on $\rho$
or $s$ as the pieces shrink, and allows a positive gap $\rho-r$.

At the radial hit take $\Delta$ to be the distance between the compact
prediction image of this clipped piece and $\Gamma$. Under strict
interiority it is positive on this piece. The detour modulus of §4
satisfies
$$
 \sigma(m)+\Delta\le N-m
$$
by adding $W-m\ge\sigma(m)$ and $Q-W\ge\Delta$ on that ray. Both lower
bounds may deteriorate with the clipping.

## 7. Verification and open step

[ReturnSector](../SquarePeg/ReturnSector.lean) records the score identity,
its contradiction with the angular upper bound, and the coordinate estimates
of §6 given the missed-chord bound. The orientation, moving-sector argument,
and application of the positive triple identity to the actual arc remain
on paper. The [coordinate checks](../tests/test_joint_return.py) test the
signs independently on integer data.

The next issue is how the chord intersection on the arc before the retreat
and the later return can coexist with the connected set of predictions.
A solution has to put the predicted corner itself on the boundary while
the side is positive. A different boundary mark on a line through the
prediction does not suffice.

### Review record

Four assignments combined the project roles. The lead checked the degree
and angular arguments and derived §6. The independent geometry assignment
covered the angle comparisons, the marked diagonal and the chord test.
The degree assignment supplied the common collar and the homotopy in
[the degree proof](joint-degree.md). An independent reviewer checked the
angular sheets at the two extreme ranges, the collar choices and the
homotopy. The geometry assignment also gave the outgoing cone proof. The lead constructed the separated blocks and the reviewer checked them and supplied the shifted middle mark for endpoint positivity. The ten separate roles and a separate unrestricted construction
were not run. A full independent check of the earlier model assumptions
remains open.
