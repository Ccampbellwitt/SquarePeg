# Inscribed squares with two continuous graph arms at a tip

27 December 2026 · Square Peg research · Follow-up to the gradient index argument

**Scope.** This note gives a paper proof under the geometric hypotheses below. It addresses the multiple minimizing shifts in the previous argument by retaining the shift as a third coordinate. The unrestricted Square Peg Conjecture and the repository's C4 target remain open. The accompanying Lean audit covers component results. The topological proof still calls for independent review.

## 1. Result

Let $\Gamma$ be a Jordan curve with bounded complementary domain $\Omega$. Choose $O\in\Omega$ and finitely many distinct rays from $O$ with successive angular gaps at most $\pi$. Each selected ray must meet $\Gamma$ in exactly one point $E$, and the perpendicular through $E$ must support $\Gamma$. Two opposite rays suffice. For example, one can use the ends of a diameter whose open segment lies in $\Omega$.

At each such $E$ measure depth $s$ toward $O$ and unsigned height perpendicular to that axis. Call $E$ a **candidate** if the local arms are on opposite sides of the axis and both satisfy $0<\mathrm{height}<s$ on short punctured initial arcs.

**Theorem.** Suppose at each candidate the two arms are graphs of continuous heights over depth. One may name the two heights $f,g$ in either order, independently at each candidate. If at each candidate some choice satisfies at least one of the following four tests on a sufficiently short interval $[0,L]$, then $\Gamma$ contains the four vertices of a nondegenerate square.

| Test | Required of the chosen arm $f$ |
| --- | --- |
| Two-sided bound | $\lvert f(z)-f(y)\rvert\le \lvert z-y\rvert$ |
| One-sided bound | $f(z)-f(y)\le 2(z-y)/3$ whenever $z>y$ |
| Heights between rays | $\alpha z\le f(z)\le\beta z$ for $0<\alpha\le\beta$ with $27\beta/50\le\alpha$ |
| Two nearby heights | For every $0<y<s\le L$, either $f(s)-f(y)\le0.23(s-y)$ or $f(y)>0.502 f(s)$ |

Only continuity and the strict cone inequalities are required of $g$. Away from the candidates the curve need not be a graph. The tests may differ from tip to tip. The constants are sufficient bounds, with no claim of optimality.

The first test reaches the full Lipschitz constant $1$ in the problem left by the previous note. The second permits arbitrarily steep falls. The third permits arbitrarily steep slopes of both signs. For example, extend $f(s)=s(0.30+0.05\sin(1/s^2))$ by $f(0)=0$. The third test holds with $\alpha=0.25,\ \beta=0.35$, while the derivative oscillates without bound in both directions. More generally a positive limit of $f(s)/s$ at zero suffices for this test.

**What survives without the four tests.** Under just the ray, support and candidate graph hypotheses, a square-free curve would have an active tip with integer $k=1$ in §3. At every sufficiently small positive depth, at least one placement with three genuine boundary vertices there must fail the positivity test of §5. At arbitrarily small support depths it must violate two explicit mean height bounds simultaneously (§7). These conclusions apply with the arms in either order at the same tip. The placements for the two orders can differ.


## 2. A nonzero local degree is forced

Assume throughout the proof that there is no square. Give $\Gamma$ its positive orientation, parametrized with period one. Write $\rho$ for signed distance, positive in the interior. For two distinct ordered boundary points put
$$
  Y=U+i(V-U),\qquad Q=V+i(V-U),\qquad
  H=\frac{\rho(Y)+i\rho(Q)}{|\rho(Y)+i\rho(Q)|}.
$$
The denominator cannot vanish. We use the [Jordan winding theorem](https://www.math.ntnu.no/emner/TMA4175/2011v/continuousLogs2.pdf), [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340), and standard [degree properties](https://encyclopediaofmath.org/wiki/Brouwer_degree) including excision, products and homotopy invariance. For circle factors one can use the degree on oriented manifolds or take local angle coordinates at the target. A local degree at a compact set of zeros is taken in an open isolating neighborhood with no zeros on its boundary. No regularity of individual zeros is required.

### From the whole curve to a sector

Use coordinates $(u,d)\in(\mathbb R/\mathbb Z)\times(0,1)$ for the first boundary parameter and forward gap. Let $G(u,d)$ be the actual turn of $\gamma-O$ on that arc. It tends uniformly to $0$ and $2\pi$ at the two ends. For $0<\beta\le\pi$ consider the degree of
$$
          (G,H)\quad\text{at}\quad(2\pi-\beta,e^{i\pi/4}).
$$
It is nonzero. Indeed restrict to a compact gap band with $G$ strictly on opposite sides of the target at its ends. Deform $G$ linearly to $2\pi d$, and $H(u,d)$ to $H(u,1/2)$ by interpolation of the gap in its argument. The product degree is, up to orientation, the odd winding of the latter loop by Hugelmeyer. Hugelmeyer uses the opposite convention for signed distance. Negating both coordinates rotates the target by a half-turn and preserves the winding. A common band works for any closed $\beta$ interval bounded away from zero.

At a preimage, both translated points $Y,Q$ are interior. The bearings of $U,V$ differ by $\beta$, with $U$ counterclockwise from $V$. The projections of the common translation onto the outward radial directions at $U,V$ are $|V-O|\sin\beta$ and $|U-O|\sin\beta$. Neither mark can lie on a selected ray, by support. This includes $\beta=\pi$ since an interior point cannot lie on a supporting line.

Split the degree by the ordered pair of open sectors containing the two marks. At $\pi$ they are different sectors, as no open sector contains two opposite directions. At least one ordered pair has nonzero degree. It keeps that degree down to arbitrarily small positive $\beta$ because no solution can cross a sector boundary. By compactness the sectors must be adjacent, and for $\beta\downarrow0$ the marks converge uniformly to the same selected tip $E$. Even for two sectors the direction of the small angular separation singles out one common edge. Uniqueness of the boundary intersection on that ray is used here.

### Why this tip is a candidate

Take positively oriented coordinates $E=(0,0)$ and $O=(-R,0)$. For small angles write
$$
 U=(-s,u),\quad V=(-t,-v),\quad h=u+v,\quad D=t-s,
 \quad Y=(-s+h,u-D),\quad Q=(-t+h,-v-D).
$$
The bearing order gives $u,v>0$ and support gives $s,t>h$. The two local arms have opposite signs of height since the axis meets the local boundary only at $E$ and both signs occur.

Every sufficiently near punctured mark of each arm is attained. To see this, fix a small $\beta_0$ confining all the solutions under consideration to a tip chart for $0<\beta\le\beta_0$. At $\beta_0$ the compact solution set stays away from $E$. Choose any mark closer to $E$ in boundary order than that projection. If the mark were never attained, restrict the degree to the open subarc between $E$ and the mark in the corresponding variable. No preimage crosses its endpoints. The degree would be zero at $\beta_0$ and the full nonzero degree for small positive $\beta$, a contradiction. Thus the strict inequalities just proved give the cone test for the entire short arcs.

We may now use the graphs. Reflection in the axis followed by exchange of $U,V$ conjugates and exchanges the two translated points, preserving the chosen $45^\circ$ residual direction and nonvanishing of the degree. Choose $f$ to be upper. In local graph coordinates turn both coordinate axes around, so that depth increases to the right, height increases downwards, and
$$
 U=(s,-f(s)),\qquad V=(t,g(t)),\qquad
 Y=(s-h,-f(s)+D),\qquad Q=(t-h,g(t)+D).
$$
After this exchange the original bearing test is read on the original ordered pair. Its offset is still the sum of the two positive offsets. The local interior is between the graphs. Indeed it contains the axis and there are no other boundary pieces in a sufficiently small chart.

### A cut at a running maximum

Use a sufficiently small box $0<s,t<L$ containing all solutions of our sector pair for small $\beta$. In the original unrotated chart let $b_0(s,t)$ denote the sum of the two positive angular offsets from the ray. The true turn is $2\pi-b_0$ throughout this box. Its difference from $-b_0$ is an integer multiple of $2\pi$, constant by connectedness and determined by the solutions already found.

First rotate the residual target from $45^\circ$ to $90^\circ$ at fixed sufficiently small $\beta$. The angular equation confines the roots to this chart and keeps them away from the origin. Throughout the rotation $Y\in\overline\Omega$, $Q\in\Omega$. For $0<\beta<\pi$ both radial projections are strictly positive, excluding roots on the selected rays even at the endpoint of the rotation. Equivalently this rotation can be performed in the sector before restricting to the box.

At the new target $Y\in\Gamma$, $Q\in\Omega$. Call these north contacts. Replace the equation $b_0-\beta=0$ by $t-\tau=0$ through linear interpolation. Here $\tau$ is any sufficiently small positive number. To justify the boundary conditions, take the box small enough that both predicted corners stay in the local chart. On the far edges $b_0$ has positive minimum. Along the north contacts there $t$ is also bounded away from zero. In fact on $s=L$ one has $t\ge h\ge f(L)>0$ and on $t=L$ this is immediate. On the axes away from zero there are no such contacts since $s\ge h$ and $t>h$. Remove a tiny neighborhood of the origin where both scalar tests are negative. This proves the homotopy is admissible.

Choose $\tau$ at a running maximum of $g$, so $g(z)\le g(\tau)$ for $0\le z\le\tau$. Such positive depths occur arbitrarily near zero by compactness and positivity. At a contact $x=t-h$ is positive, and $g(t)+D<g(x)$ gives $D<0$. Thus $Y$ has strictly negative displayed height and lies on the upper arm.

Extend $f,g$ by zero to the left and constantly past the local interval. For each fixed small $t>0$ define
$$
 \begin{aligned}
 h&=f(s)+g(t),& r&=s-h,& x&=t-h,\\
 L_t(s)&=s+f(s)-f(r)-t, &
 B_t(s)&=g(t)+t-s-g(x).
 \end{aligned} \tag{1}
$$
### Removing extraneous roots without a slope bound

Use $S=L$ inside the graph neighborhood, and restrict $s$ to $[0,S]$. Take $t$ small. At $L_t=0$ write $D=t-s=f(s)-f(r)$ and $w=g(t)+D=h-f(r)$. If $B_t\le0$, then $x,r>0$. Indeed $s>0$ by the equation. If $r\le0$ then $x=r+D\le f(s)<s\le h=w\le g(x)$, impossible by the cone and the zero extension. For $r>0$ we get $x=r-f(r)+f(s)>0$. Hence $Y$ is on the upper arm. Either $B_t=0$ or $w=-f(x)$ would put $Q$ on the boundary as well and give a square. The same reasoning holds for all $0<t\le S$ with $0\le s\le S$, since the positive output depths are at most the input depths.

At the running maximum cut the true north contacts are exactly the roots of $L_t=0$ with $B_t<0$ and $w>-f(x)$. Near each such contact $\rho(Y)$ has the sign of $-L_t$, while $\rho(Q)>0$. Thus the angular difference from north has the sign of $L_t$. Excise to the compact contact set, deform that angular difference to $L_t$ by sign and freeze $t$ at $\tau$ in this coordinate while keeping $t-\tau$ as the first coordinate. Product degree gives a nonzero one-dimensional degree on the indicated roots, up to overall sign.

The extra roots with $B_t<0$ and $w<-f(x)$ contribute zero degree for all small $t$. Choose a running maximum depth $0<S_0<S$ of $f$. At $t=0$ one has $L_0(s)>0$ for every $s>0$, by the cone. For small $t$ all roots on $[0,S]$ therefore have $s<S_0$. Continue the extra roots in $0<s<S_0$ up to $t=S_0$. Their inequalities force $D<0$, thus $s>t$. At $s=S_0$ the equation forces $D=f(S_0)-f(r)\ge0$. Neither of the two strict height inequalities can turn into equality at a root without a square. The degree on this open part is constant and at $t=S_0$ the part is empty.

Here and below, homotopy invariance on varying open sets only requires that the selected zero set on each closed parameter band be compact and avoid its relative boundary. One can isolate a slice of that set in a fixed open neighborhood for nearby parameter values, apply excision and ordinary invariance there, and cover the band by such neighborhoods.

## 3. The local integer must equal one

For $0<t\le\sigma$ with $\sigma$ small, the vector $(L_t,B_t)$ never vanishes on $[0,S]$. It starts in quadrant II and ends in quadrant IV by $L_0(S)>0$ and $t+g(t)<S$. Lift its angle continuously on this contractible strip to $\phi(t,s)$ with initial angle in $(\pi/2,\pi)$. Its terminal angle belongs to
$$
                       (-\pi/2,0)+2\pi k
$$
for one integer $k$. This integer equals the degree of $L_t$ on $B_t<0$ in increasing $s$. At a south level $-\pi/2+2\pi j$ of the lift, the sign of $L_t$ locally agrees with that of the angle minus this level. The one-dimensional degree there is the terminal indicator of being above the level minus the initial one. Summing gives $k$, even for infinite sets of roots, since each cut meets only finitely many lifted levels. By §2 and a running maximum cut below $\sigma$, $k\ne0$.

Suppose $k<0$ or $k\ge2$. In the triangle $0<s_1<s_2<S$ count the joint degree of
$$
           (\phi(t,s_1),\phi(t,s_2))
$$
at $(-\pi/2,-3\pi/2)$ in the first case or $(3\pi/2,5\pi/2)$ in the second. In either case its degree is $+1$. Interpolate $\phi$ to the chord between its endpoints. The endpoints exclude boundary roots and the two levels differ, excluding the diagonal. The affine map has one interior preimage and the two slopes have the same sign.

At a joint root, $L_i=0$ for both marks and $B_1<0<B_2$. Use subscripts for the data in (1). In particular $x_1,r_1>0$. Set $d=s_2-s_1>0$ and $e=f(s_2)-f(s_1)$. Subtracting the equations gives
$$
 e=x_1-x_2,\quad r_2-r_1=d-e,\quad
 f(r_2)-f(r_1)=d+e,\quad g(x_1)-g(x_2)>d.
$$
Consequently $e=0$ and $e=d$ are both impossible. The three remaining open parts have separate constant degrees for $0<t\le\sigma$. At least one has nonzero degree.

Call $z>0$ a record of a function if its value at $z$ is maximal on $[0,z]$. In each part there is a positive coordinate forbidden to be a record.

| Part | Coordinate and function | Reason |
| --- | --- | --- |
| $e<0$ | $x_2$ for $g$ | $0<x_1<x_2$ and $g(x_1)>g(x_2)$ |
| $0<e<d$ | $x_1$ for $z\mapsto z-g(z)$ | $x_2-g(x_2)>x_1-g(x_1)>0$, so $0<x_2<x_1$ |
| $d<e$ | $r_1$ for $f$ | $f(r_2)>f(r_1)>0$ forces $0<r_2<r_1$ |

All three functions have records arbitrarily close to zero, by continuity, vanishing at zero and strict positivity to the right. The designated coordinate tends to zero uniformly over its part as $t\downarrow0$. Indeed $x_i\le t$, $r_i\le s_i$ and $L_0$ is strictly positive away from zero. On the part of nonzero degree at $t=\sigma$ this coordinate has positive minimum by compactness. Choose a positive record below this minimum. Restrict that part further to the open condition that its coordinate is below the chosen record. No joint root can cross the new boundary. The restricted degree is zero at $\sigma$ and the full nonzero degree of that part for small $t$, a contradiction. This proves
$$
                                k=1. \tag{2}
$$

No control of secant slopes has been used. In particular the joint degree allows the individual roots to appear, disappear or exchange their order with other roots of the same level.

## 4. Keep the shift as a variable

Use independent variables $(t,x,D)$, and set $s=t-D,\ r=x-D,\ h=t-x$. Until the equation $p=0$ is imposed, $h$ can differ from the sum of the two input heights. Define
$$
 W(t,x,D)=\int_x^t g(z)\,dz+\int_{x-D}^{t-D} f(z)\,dz
                      -\frac{(t-x)^2-D^2}{2}.
$$
This is $C^1$ even for continuous graphs. Its three partial derivatives, in the indicated order, are
$$
 p=g(t)+f(s)-h,\qquad q=h-f(r)-g(x),\qquad C=D-f(s)+f(r).
$$
For $t>0$, $C=0$ forces $s>0$, since otherwise $D\le0$. At $C=0$ one has $x=r+f(s)-f(r)$. Hence $x\le0$ implies $r\le0,\ D=f(s)$ and $q=h$. More generally for $h>0$, $C=0,\ q\le0$ force $r,x>0$. If $r\le0$ then $g(x)\ge h$ while $x\le f(s)<s\le h$, impossible. At $p=q=C=0$ with $t,h>0$ we therefore have a genuine square whenever all positive depths are in the chart. Its side vector has components $D,h$.

Let $\omega_f$ be a uniform modulus of continuity of the extended $f$, tending to zero at zero. Fix a sufficiently small $T>0$ and put $M=6T+3\omega_f(2T)$ so $T+M<S$. Work in the box
$$
 P=[0,T]\times[0,2T]\times[-M,M],\qquad
 U(t,h,D)=W(t,t-h,D),\qquad \nabla U=(p+q,-q,C).                 \tag{3}
$$
The symbol $U$ now denotes a scalar function. All positive depths in the box are in the chart. For $|D|\ge M/2$, $C$ has the strict sign of $D$ and $U\ge(D^2-h^2)/2>0$. The following checks describe the other faces when $C=0$.

* At $h=0$ we have $D=0$ and $U=0$.
* At $h=2T$ the preceding left-extension check (or the next face check at $t=0$) gives $q=h>0$, hence the gradient points back into the box in the $h$ coordinate.
* At $t=0$ we have $D=0$ and $q=h$. Indeed $D>0$ would give $D=0$ by the extension, and for $D<0$ one has $f(-h-D)<-D$, inconsistent with $C=0$.

In the interior the gradient cannot vanish. Thus, apart from the two end faces $D=\pm M$, the only points with $U>0$ at which no available coordinate direction increases $U$ to first order must lie in the set
$$
 K=\{(T,h,D)\in P: 0<h<2T,\ q=C=0,\ p>0\}.
$$
This is compact in the relative interior of the top face. There is no limit point at $p=0$ by the no-square assumption, and at $h=0,C=0$ we have $q=-g(T)-f(T)<0$. The other faces are excluded above. On $K$ one has $0<x=T-h<T$. For now $K$ includes points of any value of $U$.

### Two degrees on the top face

In the open rectangle $-T<x<T,\ |D|<M$, with coordinates $(x,D)$ and $t=T$, we claim
$$
   \deg((p,C),\ q<0)=k,\qquad \deg((q,C),\ p>0)=k-1.          \tag{4}
$$
Here and below the target is zero and the inequality restricts the domain.

For the first identity use variables $(s,h)$ and outputs
$$
       P_1=s+f(s)-f(s-h)-T,\qquad N=h-f(s)-g(T).
$$
At a zero, $h=f(s)+g(T)$, $P_1=L_T(s)$ and $q=B_T(s)$. All roots selected by $B_T<0$ have $0<h<T$, $|D|\le\omega_f(2T)$ by (1) and $x,r>0$. Conversely every selected zero in the rectangle comes from these roots since $0<s<S$. In isolating neighborhoods replace $h$ by $f(s)+g(T)$ in $P_1$ by interpolation, preserving the joint zeros. The second equation is increasing in $h$ with coefficient one. Product degree after the orientation-preserving shear $(s,h)\mapsto(s,N)$ gives $k$. Both changes $(s,h)\mapsto(x,D)=(T-h,T-s)$ and $(P_1,N)\mapsto(p,C)=(-N,-P_1)$ have determinant $-1$, so the signs cancel.

For the second identity attach the strip $x=T+z,\ 0\le z\le T$ with continuous data
$$
 p=g(T)+f(T-D)>0,\quad C=D,\quad q=(2z/T-1)p .
$$
On the enlarged rectangle count $(p\cos\theta+q\sin\theta,C)=0$ where $p\sin\theta-q\cos\theta>0$ as $\theta$ varies from $0$ to $\pi/2$. Equality in the last test would give a simultaneous zero, excluded also on the added strip. On the left at $C=0$ one has $q=2T$ and $p<0$ because $D=f(s)$ and $s=T-D>0$. The right has $p,q>0$ and the two $D$ edges have $C\ne0$. Thus no boundary zero interferes. At the start the added strip contributes zero. At the finish it contributes $+1$ at $(z,D)=(T/2,0)$ by the positive factor $p$. Subtracting this contribution proves (4).

## 5. A failed shortening is necessary at every small cut

We prove that for every sufficiently small $T>0$ there exist $(T,h,D)\in K$ and $0<u\le h$ with
$$
                              U(T,u,D)\le0.                     \tag{5}
$$
The argument uses the whole box even if several shifts solve the same equation. Suppose instead that every indicated path is positive, including at its initial point $u=h$. This supposition includes the possibility $K=\varnothing$.

Choose $0<\ell<T$ smaller than every $h$ on $K$ and smaller than $g(T)/2$, so $g(z)\ge g(T)/2$ on $[T-\ell,T]$. Then $U(T,\ell,D)>0$ for all $D$ by the integral of $g$ alone. Choose $c>0$ strictly below the minimum on each of the following compact sets, ignoring any empty set.

* The two regions $|D|\ge M/2$ in the box.
* The segment $(T,\ell,D)$ across the entire box.
* All points $(T,u,D)$ with $(T,h,D)\in K$ and $\ell\le u\le h$.

Set $A=\{z\in P: U(z)\ge c\}$. We show that its Euler characteristic is both at most one and equal to $1+k$.

### An explicit neighborhood retraction

Let $\Pi$ be coordinatewise clamping to $P$. Use a continuous vector field $V$ equal to $\nabla U$ for $|D|\le M/2$. Keep its third component $C$ and blend the first two components linearly in $|D|$ into $(T/2-t,T-h)$ at $|D|=M$. Define $H_\lambda(z)=\Pi(z+\lambda V(z))$ for $\lambda\ge0$.

Near $U=c$ this field is the gradient, and at each point of the level some nonzero gradient component has room to move in its own direction by the face checks and the strict choice of $c$. On a neighborhood of that point both its magnitude and the available distance stay bounded below by positive constants. A finite cover gives, for all sufficiently small $\lambda$, a uniform bound
$$
        \nabla U(z)\cdot(H_\lambda(z)-z)\ge b\lambda,\qquad b>0,
$$
on a neighborhood of the level in the box. Every other component contributes a nonnegative amount by clamping. The uniform first-order estimate for a $C^1$ function on the compact box gives $U(H_\lambda(z))\ge U(z)+a\lambda$ there with $a>0$. Away from the level on $A$ the uniform convergence $H_\lambda\to\mathrm{id}$ suffices to keep its image in $A$. Hence the restrictions to $A$ form a homotopy from the identity for all small nonnegative steps.

For points in a sufficiently small open neighborhood of $A$ in $\mathbb R^3$, first put $z=\Pi(y)$ and then send $y$ to $H_{(c-U(z))_+/a}(z)$, where $w_+=\max(w,0)$. The preceding estimate sends this into $A$ and it fixes $A$. This proves directly that $A$ is a compact Euclidean neighborhood retract (ENR).

### Connectivity and absence of cavities

A compact ENR is locally contractible, so its components are relatively open. On each component the maximum of $U$ is attained and is strictly above $c$, since the clamped step increases $U$ on the level and its homotopy stays in the component. This gives a local maximum relative to the box. It lies on an end face or in $K$ by (3) and the boundary checks. Both end faces meet the segment at gap $\ell$, and every point of $K$ joins that segment by one of the shortening paths. Hence all components coincide.

The complement in $\mathbb R^3$ is connected. A bounded complementary component could meet neither the exterior nor the boundary of the box, since any boundary point outside $A$ can move straight out. On its closure $U$ would attain a minimum strictly below $c$ in the interior, as its boundary belongs to $A$. This contradicts the absence of an interior critical point. There is only one unbounded complementary component because $A$ is compact.

By [Alexander duality](https://metaphor.ethz.ch/x/2024/fs/401-3002-12L/notes/all_notes.pdf#page=94) applied in $S^3$ to this compact locally contractible set, its second and higher rational cohomology vanishes. For the higher degrees one may also retract from an open neighborhood in $\mathbb R^3$ with no compact manifold components. The Betti numbers are finite since the retraction restricts to a finite union of small closed cubes in its domain covering $A$. Therefore
$$
                              \chi(A)=1-b_1(A)\le1.              \tag{6}
$$

### Index of the clamped step

Use [Lefschetz–Hopf for compact ENRs and the fixed point index](https://www.tmna.ncu.pl/static/published/2017/v50n2-10.pdf) for a fixed sufficiently small $\lambda>0$. The sum of the fixed point indices on $A$ equals $\chi(A)$ by the homotopy to the identity. The fixed set consists of two points $(T/2,T,\pm M)$ and $K$. Indeed the $D$ component excludes any other fixed point in the modified regions. Elsewhere one applies the face checks. All fixed points have $U>c$, so in their neighborhoods the ambient retraction above is just $\Pi$.

Each end point contributes $+1$. Its normal coordinate is clamped to the face on a neighborhood and the tangential map on the face is a contraction toward $(T/2,T)$. Concretely, in the ambient degree of identity minus the map composed with the retraction, the normal equation is the signed distance coordinate from the face with coefficient $+1$. Freeze the normal coordinate at the face in the remaining equations, which preserves the zeros. This gives the positive product sign.

On $K$ the first component points strictly outward since $p+q=p>0$. The normal map is therefore constant $T$ locally for this fixed step, and the tangential coordinates remain unclamped near $K$ by compactness. Freezing the normal variable as before leaves the degree of $(q,-C)$ in $(h,D)$, after dropping positive factors. The change $x=T-h$ reverses the sign, cancelling the sign from $-C$. Thus the entire compact fixed set on the top face contributes the second degree in (4). No individual fixed point has to be isolated there. Consequently
$$
                      \chi(A)=2+(k-1)=1+k=2,
$$
contradicting (6). This proves (5).

## 6. A single cut with estimates for all shifts

Given any small $S'>0$, take
$$
 m=\inf_{0<z\le S'}\frac{g(z)}z+\frac{1}{250}
$$
and minimize $g(z)-mz$ on $[0,S']$. Some value is negative by the definition of the infimum, so a minimizing depth $T$ is positive. This gives arbitrarily small cuts with
$$
  0\le m\le\frac{g(T)}T+\frac1{250},\qquad
  g(T-u)\ge g(T)-mu\quad(0\le u\le T).                    \tag{7}
$$
All the estimates below work at the same cut for every point of $K$. For such a point write
$$
 a=\frac{f(s)}h,\quad b=\frac{f(r)}h,\quad d=\frac Dh=a-b,\quad
 v=\frac{g(T)}h,\quad \tau=\frac Th,\quad e=\max(-d,0).
$$
Here $s=T-D,\ x=T-h,\ r=s-h$. We have $0<b<1$ by $q=0$, $a>0$, $d>-1$, $0\le e<1$ and $v\ge 1-a$ by $p>0$. Because $x=r-f(r)+f(s)>f(s)$ and $x>g(x)=h-f(r)$,
$$
 \tau>\max(1+a,2-b)\ge (3+d)/2 .
$$
Set $\lambda=u/h\in(0,1]$. By (7),
$$
 \frac{U(T,u,D)}{h^2}\ge
 \frac{d^2}{2}+\lambda v-\frac{1+m}{2}\lambda^2
            +\int_0^\lambda \frac{f(s-hz)}h\,dz .           \tag{8}
$$
Each of the first three tests supplies a lower bound for the right side that is concave as a function of $\lambda$ and nonnegative at zero. Thus a lower bound $c_0$ at one for that expression gives $U(T,u,D)\ge c_0uh$. Concavity of the actual potential is unnecessary.

### Test 1. Two-sided slopes

Replace the integrand by its lower bound $\max(0,a-z,b-1+z)$ using the Lipschitz assumption. This maximum is itself 1-Lipschitz, so the derivative of the resulting lower bound in (8) is nonincreasing. We have $|d|\le1$. Integrating the two affine pieces where positive, with switch at $(1+d)/2$, gives at full length
$$
             \frac{a^2+b^2}{2}-\frac{(a+b-1)_+^2}{4}.
$$
The inequalities $\tau>2-b$ and $1/(4-2b)\le(1+b)/4$ give
$$
 v-m/2\ge (1-a)(3-b)/4-1/100 .
$$
Here the slack was enlarged to allow $1/50$ in (7) for this test alone. Write $z=a+b-1$. The value at one plus $1/100$ is bounded below by
$$
 \frac{5z^2+2z-4(z_+)^2+11d^2-4d+1}{16}
 \ \ge\ \frac{-1/5-4/11+1}{16}=\frac3{110}.
$$
The last inequality follows by completing squares for $z\le0$ and using $z^2+2z\ge0$ for $z\ge0$. Thus $c_0=19/1100$ works. The formal proof uses the same endpoint integrals and the concavity obtained directly using the original $f$ in (8).

### Test 2. One-sided rises

For this and the next test, use
$$
 \frac m2\le v\left(\frac13+\frac e6\right)+\frac1{500},
 \qquad c_*=\frac23-\frac e6\in[1/2,2/3].
                                                               \tag{9}
$$
Indeed $1/(3+d)\le1/3+e/6$ for $d\ge-1$. Integrating $a-2z/3$ only up to $2\lambda/3$, and using nonnegativity on the rest, bounds the integral in (8) below by
$$
                      2a\lambda/3-4\lambda^2/27.
$$
The resulting quadratic is concave. At one the bound is at least
$$
 \frac{d^2}{2}+\frac{2a}3-\frac4{27}-\frac12+c_*v-\frac1{500}
 \ \ge\ \frac{d^2}{2}+\frac1{54}-\frac e6-\frac1{500}
 \ \ge\ \frac1{216}-\frac1{500}>\frac1{400},
$$
using $v\ge1-a$, $a\ge0$ and $d^2/2-e/6\ge-1/72$. No upper bound on the magnitude of a fall enters the estimate.

### Test 3. Heights between two rays

Put $\kappa=27/50$. The average depth of the interval $[s-u,s]$ is at least $(s+r)/2$. The lower height bound on the interval and the upper bounds at its two original endpoints yield
$$
    \int_0^\lambda\frac{f(s-hz)}h\,dz
    \ge \frac{\alpha\lambda(s+r)}{2h}
    \ge \kappa\lambda(a+b)/2 .
$$
The resulting lower bound at one is at least
$$
        \frac{d^2}{2}-\frac12+\kappa(a-d/2)+c_*v-\frac1{500}.
$$
When $d\ge0$, use $c_*=2/3\ge\kappa$ and $a+v\ge1$ to get at least
$\kappa-1/2-\kappa^2/8-1/500=0.00155$.
When $d<0$, use $\kappa a+c_*v\ge\min(\kappa,c_*)\ge\kappa-e/6$. This gives at least
$\kappa-1/2+e(\kappa/2-1/6)-1/500$.
Both give $c_0=1/1000$.

These three tests each contradict (5). The fourth test follows from the quantitative obstruction below.

## 7. What a square-free curve would have to do

Fix any small cut satisfying (7). By §5 there must be a single $(T,h,D)\in K$ and $u\in(0,h]$ satisfying (5). Put
$$
 A_0=f(s),\qquad B_0=f(r),\qquad
 \overline f=\frac1u\int_{s-u}^s f(z)\,dz,\qquad R=\frac{\overline f}h .
$$
We necessarily have $|D|<u$ by strict positivity of the integral of $g$ and the definition of $U$. The points
$$
 (s,-A_0),\quad(r,-B_0),\quad(x,g(x)),\quad(T,h-A_0)
$$
are the vertices of a square in cyclic order. Indeed the first two side vectors are $(-h,D)$ and $(D,h)$ by $C=q=0$. Its first three vertices lie on the curve. The last has height coordinate $h-A_0<g(T)$ by $p>0$. Its relation to $-f(T)$ is not specified.

The same interval must simultaneously satisfy
$$
 \overline f < \min\left(\frac{2A_0}3-\frac{4u}{27},\
                          \frac{27}{100}(A_0+B_0)\right).         \tag{10}
$$
Indeed if either bound failed, the corresponding quadratic lower estimate of §6 would apply at this particular $\lambda$ and would be strictly positive. The quadratic itself stays above its chord, even when the integral comparison is only known at the one value being tested. In particular, somewhere in $0<z\le 2u/3$ we must have $f(s)-f(s-z)>2z/3$ by the integration in Test 2.

A second constraint follows by dividing (8) by $\lambda$, using $\lambda\le1$ in the quadratic term and $1/\lambda\ge1$ on the shift term, then applying (9). It is
$$
             R+c_*v+\frac{d^2}2\le\frac{251}{500}.              \tag{11}
$$
For any $w\ge0$, completing the square gives $c_* w+d^2/2\ge 2w/3-w^2/72$. If $R+v\ge0.77$, the left side of (11) is at least $2(0.77)/3-(0.77)^2/72>0.502$. Therefore $R+v<0.77$. Since $a+v\ge1$ we get $R+0.23<a$.

Also $c_*v+d^2/2\ge0.502v$. When $c_*\ge0.502$ this is immediate. Otherwise use $v<1$ to bound $(c_*-0.502)v+d^2/2$ below by $c_*-0.502+d^2/2\ge 2/3-1/72-0.502>0$. Substitution into (11) gives $R\le0.502(1-v)\le0.502a$. In original units,
$$
 \boxed{\quad \overline f+g(T)<0.77h,\qquad
 \overline f+0.23h<f(s),\qquad \overline f\le0.502 f(s).\quad}  \tag{12}
$$

### Test 4. Two heights at nearby depths

Choose a minimum point $y$ of $f$ on $[s-u,s]$. It satisfies $y\ge r>0$ and $f(y)\le\overline f$. Thus (12) forces $y<s$ with
$$
       f(y)\le0.502 f(s),\qquad f(s)-f(y)>0.23h\ge0.23(s-y).
$$
The fourth test in §1 rules this out, completing the proof of the theorem. For this test alone one can also assume the corresponding disjunction for the interval mean in place of $f(y)$ on every $[y,s]$. Both options preclude the required failed shortening.

For an example that separates the fourth test from the other three, let
$$
        f(s)=s^2\big(1+0.2\sin(1/s^3)\big),\qquad f(0)=0 .
$$
Here $f(s)/s\to0$ and $f'$ takes unbounded values of both signs. If $0<y<s\le 1/100$ and the first inequality of Test 4 fails, then $s-y<(100/23)f(s)\le(120/23)s^2$, so $y>0.9s$. Consequently $f(y)/f(s)\ge(2/3)(y/s)^2>0.54$, proving the second alternative. This is an example of local arm data. The ray and graph hypotheses on the full curve still apply.

### Further consequence for the mean

The construction of (7) allows any positive slack $\delta\le1/250$. Repeating the proof at such cuts replaces $251/500$ in (11) by $(1+\delta)/2$. The proof of $R+v<0.77$ is unchanged, and the same comparison with $c_*v+d^2/2$ gives $R\le(1+\delta)a/2$. Taking $S'\downarrow0$ and $\delta\downarrow0$ gives a sequence with $s\to0$, $0<u\le h<(100/23)f(s)$ and
$$
             \limsup \frac{1}{u f(s)}\int_{s-u}^{s} f(z)\,dz
                  \ \le\ \frac12 .                              \tag{13}
$$
Indeed $s=T-D\le T+M\to0$. This is a limiting statement. It need not give an individual ratio at most $1/2$. The fixed numerical version (12) is the one checked in Lean.

## 8. Status and next objective

The paper proof gives four sufficient tests. The necessary conditions (5), (10), (12) and (13) for a square-free curve under the ray and candidate graph hypotheses require no slope bound on either arm. It leaves three issues.

1. For general continuous graph arms, the area bounds can fail on individual intervals. The next objective is to determine whether the three boundary vertices and the deficits can persist at **every** small supporting cut for **both** choices of arm without a fourth boundary contact. The witnesses for different cuts or different orders need not agree. A proof comparing them must justify any such identification.
2. A candidate can have arms that double back in depth. These do not admit the two graph coordinates used in (1).
3. The localization uses a finite set of supporting rays with the stated gap and uniqueness properties. The proof supplies no construction of them for an arbitrary Jordan curve.

The proof does not assume continuous selection of a minimizing shift or cancellation of its averages. It also supplies no argument that all Jordan curves satisfy one of the four tests. The initial motivation and the failure of the previous averaging shortcut are recorded in the preceding gradient index note.

**Verification boundary.** The Lean supplement proves the scalar placement equations, the algebra behind the three record exclusions, the support construction, bounds along the entire shortening interval under Tests 1–3, the fixed-constant mean deficit, and the pointwise implication and positivity for Test 4. The Lean theorems use primitives of the continuous functions as inputs, available in the paper by the fundamental theorem of calculus. For local tests we shorten the graph interval before extending by zero on the left and by a constant on the right. This preserves the first two slope bounds. For the other tests the constant tail is used only to localize the relevant depths.

The global sector argument, lifted degrees, degree transfer (4), neighborhood retraction, index proof of (5), and limiting refinement (13) are paper arguments. The final integer contradiction in Lean receives the index identities as hypotheses. The bundle contains no formal theorem asserting the full result for Jordan curves. The mathematical checks here are internal reviews, with no claim of external peer review or priority.

For context, [Tao's integration approach](https://arxiv.org/abs/1611.07441) and [Greene and Lobb on two graphs](https://arxiv.org/abs/2407.07798) concern global graph hypotheses. The present tests concern one arm locally at each candidate under a separate supporting-ray assumption. The proofs above use the winding, degree and index results linked in §§2 and 5.
