# A sign change with one bisection held fixed

December 28, 2026 · Square Peg research

**The common midpoint is still open for arbitrary Jordan curves.** A strict sign reversal is stronger than existence of a square. On a circle the error is identically zero whenever the other three equations hold.

There are three results in this note.

1. **A genuine strict reversal.** Four ordered arcs fitting the explicit elliptic bands in §2 suffice. The arcs may fold. Both signs and zero occur on one compact connected set of actual contacts with one positive lower bound on all six distances.
2. **An alternative for every Jordan curve.** Either a strict reversal occurs, a connected family of squares is invariant under cyclic rotation of labels, or nonpositive configurations of one specified short order persist across every sufficiently small band of parameter spacings. Sections 3–5 prove this by degree. The last alternative is essential to the present argument.
3. **If there is no square**, the two signs occur in the same short order near one point, even at matching positive diagonal lengths. They are connected if the ratio of diagonal lengths may increase. The proof does not keep that ratio equal to one on the connection.

The topological existence arguments are on paper. Section 8 specifies exactly what Lean checks.

## 1. The error in fixed labels

Use a period-one continuous embedding of the circle, with the cyclic order $Y,Z,W,X$. Write
$$
 A=W-Y,\quad B=X-Z,\quad D=X+Z-Y-W,\quad q=Z-Y,\quad k=W-X.
$$
The two diagonal midpoints differ by $D/2$. We keep
$$
 B=\sigma i A,\qquad D=dA,\qquad A\ne0,\qquad \sigma\in\{-1,1\},\ d\in\mathbb R .
$$
The first equation is equality and perpendicularity. The second gives $D\cdot B=0$. We call this an ordered kite, allowing a straight or concave angle. The line through $Y,W$ contains the midpoint of $ZX$. The intersection need not belong to both segments.

**The exact signed test** is
$$
 D\cdot A=d|A|^2=|q|^2-|k|^2 .
$$
Indeed $D=q-k$ and $A-B=q+k$. Thus the longer of the two opposite edges tells us the sign. In the [previous fixed-ray construction](shared-chord.md), the inequality between those lengths was strict by construction. Changing the starting label halfway through a proof would supply no crossing.

On a circle centered at $o$, the vectors $Y+W-2o$ and $Z+X-2o$ have the same length, by the equal chord lengths. The first is perpendicular to $A$ and the second differs from the first by $dA$. Pythagoras gives $d=0$. Thus a universal requirement of **strict** signs would be false even on the unit circle.

### How degree produces one connected set

Let $K$ be a compact region of genuine ordered placements. Suppose the real four-dimensional map
$$
 (D,H)
$$
has nonzero local degree at zero in the region, with no boundary zeros. Here $H$ is complex valued and $H=0$ implies the required diagonal relation there. The same argument works with a compact isolating neighborhood of the roots in a parameter domain. The minimum of the norm of the test on the boundary is positive. As $|A|$ is bounded, there is an $r>0$ such that replacing $D$ by $D-f(b)A$ preserves the degree for **every continuous request** $f$ into $[-r,r]$, by straight interpolation. Thus each request has a witness.

Restrict to the compact set of all witnesses for constant requests in this interval. Every variable request still has a witness in this set. Take an inclusion-minimal compact subset with this property. Intersections of decreasing chains retain it because each request has a closed witness set. If the minimal subset split into disjoint compact parts, a failing request for each part could be pasted using a continuous scalar cutoff and convexity of the interval. That contradicts minimality. Thus there is one compact connected family attaining $-r,0,r$ and all intermediate readings. A uniform positive minimum for the six distances follows from compactness. The orientation $\sigma$ cannot jump on a connected family. All sign comparisons use the labels on the original domain.

## 2. A strict crossing on four possibly irregular arcs

Choose coordinates by a planar similarity and choose $0<e<1$. Define
$$
 M(x,y)=(1+e)x^2+(1-e)y^2,\qquad
 \eta=\frac{e(1-e)}{1+2e-e^2}.
$$
Suppose four subarcs of the Jordan curve, in the cyclic order $Y,Z,W,X$, traverse the respective quadrants III, IV, I, II from one bounding ray to the other, with their interiors in the open quadrants. Suppose they stay in
$$
 |M-1|<\eta .
$$
They may meet at axis endpoints. No graph assumption or derivative is needed. Only the four arcs are constrained. For example, $e=1/2$ permits the entire open band $6/7<M<8/7$. A loop surrounding the origin in that band has the required arcs by taking consecutive angular passages, trimming from the last visit to one ray to the first visit to the next.

**Conclusion.** One family as in §1 realizes both signs strictly. The four marks remain in the interiors of their respective arcs in those same roles.

**Proof.** Use the closed product of the four arc parameter intervals. On each quadrant interpolate the polar angle and the positive radius $\sqrt M$ to the standard ellipse quadrant parametrized at constant angular speed with $\sqrt M=1$. Endpoints stay on their respective rays. This homotopy need only preserve the four individual quadrant and band conditions.

A zero of $(D,B-iA)$ has the form
$$
 W=C+(a,b),\quad Y=C-(a,b),\quad
 X=C+(-b,a),\quad Z=C-(-b,a),\qquad C=(x,y).
$$
Here $a,b\ge0$. All four quadrant restrictions imply $|x|,|y|\le m=\min(a,b)$. On a parameter face at least one coordinate is zero at a mark, so $\max(|x|,|y|)=m$. The case $A=0$ would put all marks at the origin and is excluded. Put $H_0=\operatorname{diag}(1+e,1-e)$ and $R^2=a^2+b^2$. Averaging the four inequalities, comparing opposite pair averages and subtracting within each opposite pair give
$$
 1-\eta<M(C)+R^2,\qquad e|a^2-b^2|<\eta,\qquad
 2|H_0 C|^2 R^2<\eta^2 .
$$
For the last bound the two scalar products of $H_0 C$ with $(a,b)$ and $(-b,a)$ have absolute value less than $\eta/2$. On a face, $|H_0 C|\ge(1-e)m$ and $R^2\ge2m^2$. Thus $2(1-e)m^2<\eta$. We obtain
$$
 1-\eta<M(C)+R^2\le 4m^2+|a^2-b^2|
 <\frac{2\eta}{1-e}+\frac{\eta}{e}=1-\eta ,
$$
a contradiction. This excludes all boundary zeros throughout the homotopy.

On the ellipse the opposite differences force $H_0 C=0$, so $C=0$. The two remaining equations give $a=b=1/\sqrt2$. This is one simple root. Indeed the linearized opposite differences determine the two variations of $C$ by an invertible matrix. The linearized remaining equations then determine the variations of $a,b$ because $a b e\ne0$. Equivalently, the tangent space to the product of the four ellipse arcs intersects the kernel of the linear square test only at zero. The endpoint degree is therefore $\pm1$.

The original degree is the same. Remove a small boundary collar by compactness and excision. Apply §1 on the remaining compact product. This proves strict reversal with all requested equalities and uniform positive separation.

### An explicit crossing for the illustration

For $e=1/2$ and $-2/5\le d\le2/5$, take the first-quadrant unit vector $u=(\cos\varphi,\sin\varphi)$ with
$$
 \cos(2\varphi)=d^2/[e(2-d^2)],\qquad w=i u,\qquad
 b_0=u^T H_0w,\qquad c_0=-d b_0 H_0^{-1}w.
$$
Set $\rho=(M(u)+M(c_0))^{-1/2}$ and $C=\rho c_0$. Use
$$
 Y=C-\rho u,\quad W=C+\rho u,\quad
 Z=C+\rho(du-w),\quad X=C+\rho(du+w).
$$
The two opposite differences of $M$ vanish since $u^TH_0 c_0=w^T H_0(c_0+du)=0$. The averages agree since $(1-d^2)M(u)=M(w)$. Thus all four marks are on $M=1$. The diagonals are $2\rho u$ and $2\rho w$, and $D=2\rho d u$. Adjacent distances are at least $\rho$, continuously bounded away from zero. The labels start in cyclic order at $d=0$ and cannot change order without a collision. The diagram displays three members of this exact family. Its numerical checks are illustrative.

## 3. A three-way alternative for arbitrary Jordan curves

Parameterize the four marks by the first parameter $y$ modulo one and the nonnegative forward gaps $\alpha,\beta,\delta,\epsilon$, summing to one, beginning with $Y\to Z$. Put $s=\alpha+\delta$. The full domain is a compact oriented four-manifold with corners. Let $R$ advance the labels once. This is used to compute an index. In the sign-changing family no label is reassigned.

**At least one of the following holds.**

- There is a compact connected strict signed crossing as in §1.
- A compact connected set of genuine squares is invariant under $R$. In particular every point of the curve occurs in the first role of some square. Indeed, if one point were missed in this role it would be missed in every role. Cutting the parameter circle there, the index of the first of the four marks in the cut order would be locally constant, contrary to invariance and connectedness.
- For **every** $0<a<b$ sufficiently small a compact connected family of kites with $d\le0$, $\epsilon>3/4$, and $a\le s\le b$ meets both spacing levels $a$ and $b$. It has a uniform positive lower bound on all distances on that band. In particular the short arc contains $Y,Z,W,X$ in that linear order. The sign is strict under square exclusion.

For example, on a curve locally strictly monotone in some linear projection at each point, the third case is impossible. Every kite in that case is arbitrarily small in parameter span for sufficiently small upper spacing, as shown below. Take a single increasing projection $\ell$ on that short arc. Then
$$
 \ell(D)=\ell(Z)-\ell(Y)+\ell(X)-\ell(W)>0,\qquad \ell(A)>0.
$$
This contradicts $D=dA$ with $d\le0$. Thus in this class there is a strict crossing unless there is already an invariant continuum of squares.

### Selecting a diagonal orientation

On $u<v<u+1$ choose a real argument $\chi(u,v)$ of $\gamma(v)-\gamma(u)$, possible on this convex strip. The difference $\chi(v,u+1)-\chi(u,v)$ is one constant odd multiple $c$ of $\pi$. It follows by applying the formula twice that a simultaneous parameter translation by one adds $2c$. Use successive real lifts $y,z,w,x$ of the marks. Where both diagonals are nonzero set
$$
 \theta=\chi(z,x)-\chi(y,w),\qquad
 F=|B|^2-|A|^2 + i |A||B|\arctan(\theta-c/2).
$$
This descends to the domain and extends continuously by taking the imaginary term to be zero at a zero diagonal. Under $R$ one has $\theta\mapsto c-\theta$ and $F\mapsto-F$. Also $D\mapsto-D$. Put $\sigma i=\exp(ic/2)$. At nonzero diagonals, $F=0$ implies $B=\sigma i A$. The selected lift of the angle is part of this test. It need not detect every square.

For a real continuous reading $P$, negative near $s=0$ and positive near $s=1$, define
$$
 I(P)=\deg\big((D,P,F/|F|),(0,0,1)\big)
$$
when $F\ne0$ on $D=P=0$. This is local oriented degree on the open set where $F\ne0$. The preimage is compact in the interior. On $D=0$ any collision forces $s=0$ or $1$. Indeed equality of the two chord vectors makes an adjacent coincidence force its opposite coincidence, and an opposite coincidence in cyclic order includes an adjacent one.

### The odd winding calculation

If $P(Rb)=-P(b)$, then $I(P)=2$ modulo $4$. Here the argument $b$ denotes a configuration in the parameter domain.

Perturb $(D,P)$ slightly and equivariantly near its compact interior zero set to be smooth and transverse to zero, keeping all new zeros away from $F=0$ and from the boundary. One can do this by ordinary local smooth transverse approximation of sections of the associated three-dimensional real bundle on the free finite quotient, then pulling back. The action is free on the interior since all marks are distinct. For a direct construction use finitely many interior charts disjoint from their own nontrivial translates, and transport a local perturbation to the other three charts with the prescribed sign. Relative transverse approximation on successively smaller compact chart cores retains transversality on the earlier cores. Only the neighborhood of the zeros needs smoothing.

The oriented zero circles give $I(P)$ as the total winding of $F/|F|$, up to an overall sign. The action preserves their orientation since it reverses orientation both in the four-dimensional domain and in the three-dimensional target. The mean $m=(y+z+w+x)/4$ modulo one advances by $1/4$. Thus $(F/|F|)\exp(-4\pi i m)$ descends to the quotient of the circles, and its total winding is divisible by four.

The total winding of $m$ is odd. Compute it as the degree of $(D,P,\exp(2\pi i m))$ at $(0,0,1)$. Deform the perturbation back and then $P$ to $s-1/2$ by straight interpolation. For this calculation $F$ is absent. There is no boundary root. Replace $m$ by $y$ by removing a continuous function of the gaps. At $s=1/2$ and fixed $y$, the gap square has coordinates $\alpha,\beta\in[0,1/2]$. Its boundary under $D$ consists of two constant edges and the two halves, up to direction and an overall minus sign, of the antipodal chord $J(v)=\gamma(v+1/2)-\gamma(v)$. This follows by substituting $\delta=1/2-\alpha$ and $\epsilon=1/2-\beta$. Since $J(v+1/2)=-J(v)$ and $J$ never vanishes, its winding is odd. This proves the claim about $m$ and hence about $I(P)$.

## 4. How failure of the small negative branch gives index zero

Suppose the last alternative in §3 fails for some band $[a,b]$ with $b$ sufficiently small. We give the construction to specify the needed smallness.

Use the auxiliary relation $D=\lambda A$ with $\lambda$ real and $F$ real nonnegative. If $A\ne0$, this implies $B=\sigma i t A$, $t\ge1$. Then
$$
 |A|^2+|B|^2=|q+k|^2\le4\omega(s)^2,\qquad |D|=|q-k|\le2\omega(s),
$$
where $\omega$ is the modulus of continuity of the parametrization. If $A=0$ the relation gives $D=0$ and forces $s=0$ or $1$. Thus for $0<s\le b$ all four marks of an auxiliary solution cluster uniformly in a short parameter arc by inverse continuity. Choose $b$ small enough that the unique long gap is either $\epsilon>3/4$ or $\beta>3/4$. There are no collisions. An adjacent collision implies $D=\pm A\pm B$, contradicting $D\cdot B=0$. The bounds hold for all $\lambda$ and $t$ in the indicated ranges.

On a fixed closed band away from $0,1$, all these auxiliary solutions have bounded $|\lambda|,t$ and uniform positive separation. Otherwise along a subsequence $A\to0$. In the limit $Y=W$ forces $Z=Y$ or $X=Y$ by cyclic order. Then $D=\pm B$ and $D\cdot B=0$ force full collapse, impossible on the band. Compactness gives the assertion.

In $a\le s\le b$ take the compact set of $F=0$, $D=dA$, $d\le0$, $\epsilon>3/4$ solutions and its $R^2$ image, which has $d\ge0$ and $\beta>3/4$. No connected component of this union meets both end faces by the failure assumed above. Split it into two disjoint compact pieces separating the two faces. This uses the compact Hausdorff fact that a component is the intersection of its clopen neighborhoods, followed by finite subcovers. The pieces may be made $R^2$ invariant by taking the union of the lower piece and its translate and using the complement as upper piece. Extend the values $-1,+1$ on the pieces and respectively on $s\le a,s\ge b$ to a continuous function $L$ taking values in $[-1,1]$. Average with its half-turn translate. Then $L=0$ avoids both chosen sign sets. In particular $F\ne0$ wherever $D=L=0$.

Choose a continuous $h$ equal to $-1$ for $\epsilon\ge3/4$ and $+1$ for $\beta\ge3/4$. In $I(L)$ deform $D$ to $D-T h A$ for $T\ge0$. At a possible phase singularity with the first two readings zero, the clustering argument would force $h$ to be exactly the sign excluded on $L=0$. The same clustering applies at target phase $+1$ and excludes every boundary preimage. At large $T$ no preimage remains, since $|Th|=T$ there and the auxiliary offsets are bounded. Homotopy invariance therefore gives **$I(L)=0$**.

## 5. From the two indices to a strict reversal

Suppose there is no invariant connected family of squares. On the compact invariant region $L\ge0$, $L\circ R\ge0$, consider the compact selected square set $D=F=0$. It misses both cutting faces. Its components cannot equal their own odd translates. There is a continuous sign function on it negated by $R$. Here are details of this point. A component and its half-turn translate form a compact union disjoint from its odd translates. By clopen separation, take a clopen neighborhood of this union disjoint from the odd translates of the component. Enlarge by its half-turn and subtract its odd translate. This leaves a half-turn invariant clopen neighborhood disjoint from its odd translate. Its four translates cover an invariant clopen piece on which the sign is defined. A finite subcover and successive subtraction of earlier invariant pieces gives the desired sign.

Prescribe also $P=-1$ on $L\le0$ and $P=1$ on $L\circ R\le0$. These two closed sets are disjoint since $b<1/2$ and $s\circ R=1-s$. Extend the prescriptions by Tietze and average over the cyclic group with alternating signs. Thus $P\circ R=-P$ and $F\ne0$ on $D=P=0$. We have $I(P)=2\bmod 4$ and $I(L)=0$.

It follows that $(D,F)$ has nonzero ordinary degree on the open part $L>0,\ P<0$ of the parameter interior. For clarity, perturb the readings and the map slightly in a compact neighborhood of the relevant zeros to make the intersections transverse. The oriented locus
$$
 D=0,\qquad \operatorname{Im}F=0,\qquad \operatorname{Re}F\ge0,
 \qquad L\ge0,\quad P\le0
$$
is then a compact one-manifold with boundary. Its oriented endpoints on $P=0$ and $L=0$ count the two indices up to signs, since $F$ there lies on the positive real ray at every endpoint. There are no common cut endpoints. Its remaining endpoints count the ordinary degree at $D=F=0$, also up to sign. Compactness, absence of boundary zeros and excision allow the perturbations to be removed. In particular the ordinary degree is $2$ modulo $4$ up to sign.

Now use §1 with $H=F$ inside this region. All roots lie in a compact subset of its interior. Take an isolating neighborhood with compact closure there and no boundary roots. On it the ordered parameter tuples describe distinct genuine marks. A positive interval of adaptive signed requests preserves the degree. This yields a **strict crossing on one connected family**, completing the alternative. The calculation uses relabeling in the degree count only. Both signs are taken in the same coordinate system on the selected family.

## 6. What can be matched under square exclusion

Assume from here through §7 that there is no square. The following analysis is useful precisely when the last alternative in §3 has not been excluded.

**The two signs can be forced in the same short order, with matching positive diagonal length, arbitrarily close to one point.** More precisely, there is a point $p$ such that in every neighborhood of $p$ the following holds for some $r_*>0$. In every closed interval $[r_1,r_2]\subset(0,r_*)$, there is a compact connected family of *pairs* of ordered configurations covering the interval of common diagonal lengths. The first configuration has $d<0$, the second $d>0$. Both have $\epsilon>3/4$, the same choice of $\sigma$, the same three exact equations and one common positive lower bound on their six distances. The two configurations need not coincide or be joined inside that exact locus.

### The local signed degrees

Fix small $s>0$. Write $\Omega_s$ for the solid torus with coordinates $y,\alpha,\beta$ and $\delta=s-\alpha,\epsilon=1-s-\beta$. Since $D=0$ implies genuine distinct marks there, $F$ is nonzero on those roots. The degree of $(D,F/|F|)$ at $(0,1)$ on $\Omega_s$ is $2$ modulo $4$. This is the calculation of §3 with reading $s-1/2$, followed by moving the level to the chosen spacing. No selected square can obstruct that motion.

On this slice put
$$
 J=(F,\operatorname{Im}(D/A)).
$$
Consider its ordinary degrees separately at $d=\operatorname{Re}(D/A)>0$ and $d<0$. These are defined by excision near the compact roots. There is no root with $d=0$.

The degree on the positive branch, before separating long gaps, is $2$ modulo $4$ up to sign. To see this, on $\Omega_s\times[0,T]$ take the degree at zero of
$$
 (D-\lambda A,F).
$$
At $\lambda=0$ the boundary index is the phase degree just computed. At the other faces there is no preimage of the nonnegative real ray of $F$ with $D=\lambda A$, for large $T$, by §4. The oriented endpoint argument of §5 therefore gives the asserted value. Near the roots divide the first complex coordinate by $A$, an orientation-preserving multiplication. This preserves degree even for a variable multiplier, by regular approximation on the compact isolating neighborhood: at a regular root its derivative contribution from differentiating the multiplier vanishes. The equation $\operatorname{Re}(D/A)-\lambda=0$ now eliminates $\lambda$ by a change of coordinates and product degree, leaving the positive-branch degree of $J$ up to sign.

Within $\epsilon>3/4$, let $p_+$ and $p_-$ be the two branch degrees of $J$. The half-turn on $\Omega_s$ preserves orientation and negates the third coordinate of $J$, so the total positive-branch degree equals $p_+-p_-$. Also $p_++p_-=0$. Indeed replace the real part of $F$ by $|B|^2-t^2|A|^2$ for $t\ge1$, retaining the angle test and the last coordinate of $J$. The roots then have $B=\sigma i t A$ and $D=\lambda A$ for real $\lambda$. The estimates of §4 apply. All roots stay in the same long-gap class, with no collisions, and at large $t$ none remain. Here it is essential to use the **sum** of the two degrees, since $\lambda=0$ can occur for $t>1$. Consequently $p_+$ and $p_-$ are opposite odd integers.

There is a connected compact set in this enlarged locus joining the two signs at $t=1$. Otherwise separate the compact root set into clopen parts containing the two sign sets on the initial face. Degree continuation on the part containing the positive roots would carry its nonzero index to the empty terminal face. Concretely, take a relatively open isolating neighborhood of this part in the parameter cylinder with no zeros on its relative boundary. The slice degree is locally constant by excision and compactness, including at the end slices. This gives the contradiction. On the connection $D\cdot B=0$ and $A\cdot B=0$ throughout. A zero of $D$ there is centered, but $t$ can exceed one.

### A second connection and a continuous choice of which equality to relax

There is also a connection keeping the lengths equal and the first bisection exact, while relaxing perpendicularity. More generally fix the same small spacing and let
$$
 t\ge 1,\qquad \theta=c/2+\operatorname{sign}(c)\,v,\quad v\ge0,\qquad
 |B|=t|A|,\quad D\cdot B=0.
$$
Allow $(t-1,v)$ to move along any continuous path from $(0,0)$ to outside a sufficiently large box in the nonnegative quadrant. At the start the roots are exactly the two original sign classes. Use the three readings
$$
 |B|^2-t^2|A|^2,\quad
 \theta-c/2-\operatorname{sign}(c)\,v,\quad \operatorname{Re}(D/B).
$$
At the initial roots their local degrees differ from the degrees of $J$ by at most a common orientation sign. Indeed the second reading in $J$ is a positive multiple of the new one locally, with the multiplier extended at zero. When the first two readings vanish the old third coordinate is $\sigma$ times the new one. Interpolating after that sign adjustment leaves the local zeros unchanged.

There are uniform bounds on $t$ and $v$ at this fixed spacing. If $A\to0$, the argument of §4 forces full collapse since $D\cdot B=0$. If $B\to0$, so does $A$. This bounds $t$ and keeps the lifted angles on a compact part of the chord charts. An adjacent collision would give $D=\pm A\pm B$, hence $|A\cdot B|=|B|^2$. Since $|B|\ge|A|$, equality forces $D=0$ and then $s=0$ or $1$. For small spacings the marks again cluster uniformly. Otherwise, in a sequence with $s\to0$, the equations $q,k\to0$ imply $A,B$ tend along a subsequence to the same nonzero vector. Both chord charts then have the same limit, so $\theta\to0$, contradicting $|\theta|\ge |c|/2$. The long gap stays in its original class.

Consequently the same degree continuation gives a connected sign crossing for every such path. At the endpoints the signs refer to $d$ as before. In between, the continuous signed coordinate is $\sigma\operatorname{Im}(-D/B)$, which equals $d$ at the start and vanishes precisely when $D=0$ on $D\cdot B=0$. Taking the two coordinate rays gives the two separate relaxed connections. Neither argument guarantees that its centered point has $(t-1,v)=(0,0)$. The relaxed connections need not use a particular pair later chosen at matching physical length.

### Localization and matching the physical size

For the long gap from $X$ to $Y$ follow the change of argument about $Z$ along that arc. In the coordinates
$$
 Y=(-1,0),\quad Z=(d,-\sigma t),\quad W=(1,0),\quad X=(d,\sigma t)
$$
the sight product at $Z$ is $(X-Z)\cdot(Y-Z)=2t^2>0$. The argument change therefore lies within $\pi/2$ of a unique $2\pi n$, with $n$ locally constant on the full auxiliary root locus. Per such integer the sum of the two sign degrees is still zero, by the same $t$ continuation. At least one integer has odd positive-branch degree. Fix it. The two sign degrees for this integer persist as $s$ decreases through positive values, using compactness on each closed spacing band and square exclusion at $t=1$.

Here are the cut details. Choose $\ell\in\{0,1\}$ different from $n$ for a positively oriented parametrization. Parameters where the curve touches an open disk disjoint from it, with center of winding $\ell$, are dense. Take centers on the specified side arbitrarily close to any boundary point and nearest points on the curve. At a fixed such tangency $Z$, sufficiently small configurations cannot have this integer $n$. Indeed the short arc lies in a ball about $Z$ smaller than the disk radius. Both endpoint rays from $Z$ are in a sector of width $4\pi/3$ opposite the center by the squared distance inequality. Close the long arc inside that sector and that ball avoiding $Z$. This closure misses the segment to the center. Its winding about $Z$ therefore equals that about the center, namely $\ell$, by deforming the replacement back inside the ball for the latter winding. The long-arc change is within $4\pi/3$ of $2\pi\ell$, incompatible with being within $\pi/2$ of $2\pi n$. See also [the earlier disk argument](connected-contacts.md).

Take successively finer nested finite sets of such cuts in the $Z$ coordinate. At each stage all sufficiently small $s$ avoid the finitely many cuts uniformly over the chosen integer class of the enlarged locus. By additivity and continuation choose a nested sequence of closed cells, each with odd positive degree and opposite negative degree for all sufficiently small $s$. Their diameters tend to zero. The common parameter gives $p$. In any neighborhood of $p$ choose one such cell and an upper spacing $s_+$ small enough that all four marks of the selected roots lie in the neighborhood throughout $0<s\le s_+$.

On $s=s_+$ the minimum of $|A|$ on the selected $t=1$ roots is positive. Take $r_*$ below this minimum. For given $[r_1,r_2]$ choose $0<s_-<s_+$ so small that all these roots at $s_-$ have $|A|<r_1$. For either sign the four-dimensional degree of
$$
 (J, |A|-r)
$$
over the selected band is nonzero for every $r$ in the interval. On the ends the last reading has the same strict signs as $s-(s_-+s_+)/2$. Straight interpolation and slicing therefore give the already nonzero degree. Take the product of the two signed tests at the same $r$. Its degree is nonzero by the product rule. The compact clopen continuation argument gives a connected subset spanning the $r$ interval in the space of pairs. The sign and cell restrictions here only localize open neighborhoods of compact zero sets. There is no assertion of a continuous choice of one solution per $r$.

## 7. Restrictions on the remaining small-scale alternative

This section uses only the last alternative in §3. In particular it allows $d=0$. Fix a sufficiently small upper spacing $b$. Take compact connected nonpositive crossings down to spacings $a_j\downarrow0$. A subsequence of their lower endpoints clusters at a point $p_0$ of the curve by §4. This point need not be the $p$ of §6.

For every sufficiently small $R>0$ there is a compact connected subset of these kites on which the maximum distance of the marks from $p_0$ spans $[R/2,R]$ while staying in that interval. Indeed the upper endpoints have uniformly positive diameter by compactness at $s=b$, whereas the lower endpoints approach $p_0$. Trim a crossing at the two levels. The trimming fact follows by taking the component of the closed upper truncation through the high point, which must reach the cutting level by clopen separation, then doing the reverse truncation. The same method permits any pair of positive levels below the upper bound.

### Distinct ordered ray limits are impossible at this point

Suppose along scales $R_j\to0$ the two arms, in units of $R_j$ about $p_0$, have increasing outward labels $v\in[0,6]$ with positions $v e_\pm+o(1)$ uniformly, for two distinct unit vectors $e_\pm$. Suppose the rest of the curve misses the disk of radius 4 in these units. See [the ordered approximation test](bend-barrier.md). We show a contradiction.

On the trimmed sets at these scales the diameters in rescaled coordinates must tend uniformly to zero. Otherwise pass to a nonconstant ordered limit. If $A$ vanishes in the limit, so does $B$, giving two alternating repeated positions. This is impossible on the injective parametrized pair of rays, where coincidences in a weakly ordered list can only occur consecutively. Thus $A\ne0$ in the limit and we have an actual nonpositive kite in the normalized frame of §6 with $t=1$. All four points are distinct. Three consecutive marks on one ray are impossible. The triple $Y,Z,W$ is noncollinear, and $Z,W,X$ could be collinear only for $d=1$. Thus each ray contains two marks in order. The tip must have the forms
$$
 Y+v(Z-Y)=W+u(X-W),\qquad v\ge1,\quad u\le0.
$$
The two coordinates imply $u=-v$ and $vd=1$, impossible for $d\le0$. This proves uniform relative collapse.

The marks must then all lie on the same arm on each connected crossing, since they stay away from the tip and the two limiting rays are separated there. Their labels are uniformly close to one another. The $Z$ labels consequently cover $[0.6,0.9]$ for large $j$. Rotate the arm to the positive real axis and close it by the upper rectangular return in [the two-center proof](bend-barrier.md). The two points $3/4\pm i/8$ have different winding numbers about them for this closed arm. Their nearest points on the arm have labels in $[0.6,0.9]$ for large $j$ by comparison with the mark at $3/4$.

For each kite replace the short subarc from $Y$ through $Z$ to $X$ by its chord. The winding about $Z$ is constant on the connected set, since the sight product at $Z$ is positive. At either nearest-point occurrence this winding equals the winding about the corresponding center. Indeed the chord misses the segment from $Z$ to that center by the empty-disk argument in §2 of the two-center proof. The rest of the arm and the return also miss the segment. The short subarc and chord lie in a vanishingly narrow strip, so the replacement does not affect winding about the center. The two different values contradict constancy.

### A common direction with two graph arms

The same $p_0$ cannot have a neighborhood consisting of two graphs on one depth interval $[0,r]$, meeting at depth zero and of Lipschitz constants at most $m<\sqrt2-1$. The slopes need not have limits. Reflect coordinates if necessary so that the incoming graph $f$ is above the outgoing graph $g$, with $f(0)=g(0)=0$.

Every sufficiently small nonpositive kite in this order has $Y,Z$ on $f$ and $W,X$ on $g$, with no mark at the tip. Indeed the middle angles of $Y,Z,W$ and $Z,W,X$ are nonobtuse, by the normalized dot products $d^2$ and $d^2-2d$. A triple in order on a single graph would have an obtuse middle angle. A mark at the tip also gives three consecutive marks on one graph. Thus $q$ and $k$ both point to decreasing depth with slopes of absolute value at most $m$. The possibility $B=-iA$ would give $A=(q+k)/(1+i)$ with positive vertical component at least $(1-m)/(1+m)$ times the absolute horizontal component. This contradicts the order of the graphs and $(1-m)/(1+m)>m$. Therefore $B=iA$ in this frame.

Reflect the [area-preserving graph map](graph-cap.md) of §4 across the horizontal axis, using the upper graph $f$ extended constantly at both ends. Thus for each $X$ there are unique $Y^*,Z^*$ on that extended graph with
$$
 X=Y^*+i(Z^*-Y^*),\qquad H(X)=X+(Z^*-Y^*).
$$
The map $H$ is a bi-Lipschitz area-preserving homeomorphism, fixes the graph, preserves its lower side, and strictly decreases depth there.

**Comparison.** $H(X)$ lies on or above the lower graph $g$, also extended by constants. For $d=0$ it is exactly $W$. For $d<0$ write
$$
 L=X-Y-iq=d(q+k)/2=\ell(1+iz),\qquad \ell>0,\quad |z|\le m.
$$
Write $Y^*-Y=u(1+ib')$ and $Z^*-Z=v(1+ia')$ with $|a'|,|b'|\le m$. Subtracting the two expressions for $X$ and using $D=dA$ gives
$$
 J_0=1-a'+b'+a'b'>0,\quad u=\ell(1+a'z)/J_0,\qquad
 H(X)-W=(\ell-b'u)+i(\ell z+u).
$$
The vertical increment exceeds $m$ times the absolute horizontal increment. After multiplication by $J_0/\ell$ the two tests are
$$
 (1\pm mb')(1+a'z)+(z\mp m)J_0>0.
$$
Both are increasing in $z$ since $1+b'+a'b'(1\pm m)>0$. At $z=-m$ one is a positive product. The other is
$1-2m+a'm-b'm-a'b'(2m+m^2)$, minimized at $a'=-m,b'=m$, with value $(1-2m-m^2)(1-m^2)>0$. This proves the comparison.

Every sufficiently small positive depth of $X$ is attained on some such kite. To see this, fix an upper radius inside the chart, trim from a sequence of lower radii tending to zero, and use connectedness of the depth coordinate. At that fixed upper radius the $X$ depths have a positive lower bound. Otherwise compactness would give a kite with a mark at the tip. Here collapse at a non-tip point is excluded because the contacts straddle the tip and the two closed graph pieces meet only there.

It follows that $H$ sends the lower graph near the tip on or above itself. It sends all sufficiently near points on or above $g$ to that same side. Indeed in a small open rectangle about zero the region strictly below $g$ is connected and avoids the image of the extended lower graph. This follows from the comparison, the fixed negative ray and continuity of the inverse at zero. Its inverse image is below $g$, as checked at $(-3h/2,-h/2)$ for small $h>0$, whose inverse is $(-h,-h/2)$ by the flat extensions. Take the contrapositive.

The cap $0\le x\le h,\ g(x)\le y\le f(x)$ now maps into itself for sufficiently small $h$. Negative depths are impossible because the extensions there agree and the open lower side of $f$ is preserved. The compact image misses the middle of the face $x=h$, since all points below $f$ strictly decrease in depth. Thus it loses positive area, contradicting area preservation.

**Consequence.** If every point meets at least one of the local strict projection, distinct ordered ray approximation, or two graph tests, there is a strict crossing or an invariant continuum of squares. These tests are sufficient. A general Jordan curve is not assumed to pass them.

## 8. What has been checked and what remains

[SignedMidpoint](../SquarePeg/SignedMidpoint.lean) uses the original ordered tuple and the minimum of all six pairwise distances. Its seventeen declarations are covered by the [audit](../scripts/lean/ContactChecks.lean).

| Item | Status |
|---|---|
| The side-length identity, exact projections, circle rigidity and the square implication | Lean |
| Connected strict crossing with a uniform positive separation bound given adaptive requests on a compact protected region | Lean, including sign selection on the same set |
| Elliptic band inequalities and impossibility of the parameter-face equality under the stated scalar constraints | Lean |
| Linear projection obstruction, ray intersection equations and acute sight product | Lean |
| The local degree supplying adaptive requests, the general alternative, matched sign degrees, localization, both relaxed connections and the graph argument | Paper proofs |
| Common midpoint on the exact three-equation locus for every Jordan curve | **Open** |

**Next question.** Can the negative and positive branches in one localized cell be joined without either relaxation? A proof must exclude separated components of that exact locus, or separately exclude the sustained nonpositive branch. Having a connected family of *pairs* does not make the union of its two projections connected. A strict crossing cannot be required on a curve where all the tested configurations are already squares.

Research assignments combined the planned roles into four simultaneous lines and a separate review. The lead integrated the variable cut, degree comparison, formalization and tests. The degree analysis supplied the lifted angle and the two signed branches. The independent geometric analysis supplied the elliptic bands and the graph comparison. The small-scale analysis supplied the ray and winding exclusions. A separate adversarial review checked the proof through the graph comparison. The separate alternative and review roles were consolidated. No claim of a complete formalization of the degree arguments is intended.
