# A gradient index test for inscribed squares

27 December 2026 · Square Peg research · Follow-up to Signed Area

**Status.** This is a paper proof of a sufficient criterion. Selected parts have been checked in Lean 4.20.0. The unrestricted Square Peg Conjecture and C4 remain open. I know of no external review of this argument and make no priority claim.

## 1. Result

Let $\Gamma$ be a Jordan curve with bounded complementary domain $\Omega$. Choose $O\in\Omega$ and finitely many distinct rays from $O$ with successive angular gaps at most $\pi$. Each selected ray must meet $\Gamma$ in exactly one point $E$, and the perpendicular through $E$ must support $\Gamma$. Two opposite rays suffice. For example, one can use the ends of a diameter whose open segment lies in $\Omega$.

At such a tip use depth $s$ from $E$ toward $O$ and unsigned perpendicular height $u$. Call the tip a candidate when the two arms near $E$ lie on opposite sides of the axis and satisfy $0<u<s$ on sufficiently short punctured initial arcs.

**Theorem.** Suppose at every candidate the arms are graphs of continuous heights over depth. At each candidate one may choose either arm as $f$. Suppose all secant slopes of that arm near zero lie in $[-a,b]$ for some $a,b\ge0$ with
$$
                     a+b\le1.
$$
Then $\Gamma$ inscribes a nondegenerate square. The opposite graph $g$ needs no slope or variation bound. The choice of arm and the numbers $a,b$ may vary among candidates. In particular a Lipschitz bound of $1/2$ on the chosen arm suffices. No graph assumption is used away from the candidate tips.

The local proof also works after an independent rotation of the depth axis at a candidate, provided the two arms remain on opposite sides, are graphs in the new coordinates, and still satisfy $0<u<s$ there. The axis between the graphs must be the interior side. The original supporting directions are still used in the global part.

The earlier signed-area attempt kept only some preimages of a map, with signs $+,-,+,\ldots$. Section 7 gives two simple arcs with no square on their union for which the retained signs are $+,+$ throughout an open rectangle. The theorem bypasses this obstruction. It proves that a certain integer would have to be nonzero, nonnegative and nonpositive. The arguments giving these three conclusions are different.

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
The local interior is between the graphs. Indeed it contains the axis and there are no other boundary pieces in a sufficiently small chart. For the optional rotated coordinates one uses the same local order and the original bearing function in the following step.

### A cut at a running maximum

Use a sufficiently small box $0<s,t<L$ containing all solutions of our sector pair for small $\beta$. In the original unrotated chart let $b_0(s,t)$ denote the sum of the two positive angular offsets from the ray. The true turn is $2\pi-b_0$ throughout this box. Its difference from $-b_0$ is an integer multiple of $2\pi$, constant by connectedness and determined by the solutions already found. With rotated graph coordinates use the original offsets of the two points as functions of the new depths. They are positive off the tip.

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
At the cut $t=\tau$ the signed number of roots of $L_t=0$ with $B_t<0$, counted by one-dimensional degree in increasing $s$, is **nonzero**. To finish justifying this statement we check the correspondence, including the other side of the lower corner.

At such a root $D=t-s=f(s)-f(r)$ and $g(t)+D=h-f(r)$. If $r\le0$ then $D=f(s)$ and $x=r+D\le f(s)<s\le h$, contradicting $h<g(x)$, with the zero extension understood. Also $x\le0$ is impossible when $r>0$ since $x=r+f(s)-f(r)>0$. Hence $x,r>0$. The height of $Q$ exceeds $-f(x)$, since
$$
 h-f(r)+f(x)\ \ge\ h-|D|\ \ge\ 0
$$
under the weaker assumption $\operatorname{Lip}(f)\le1$. Equality would itself give a square. Thus every counted root is a true north contact. Near each such root the sign of $\rho(Y)$ is that of $-L_t(s)$, while $\rho(Q)>0$. The angular difference from north has the sign of $L_t$. Use excision to these contacts, deform the angular difference to $L_t$ by sign, and freeze $t$ at $\tau$ in this second coordinate while keeping $t-\tau$ as the first coordinate. The product degree proves the assertion up to an irrelevant overall sign.

This establishes the required nonzero integer using only the graph assumption and $\operatorname{Lip}(f)\le1$ after sector localization.

## 3. The integer cannot be negative, even with a 1-Lipschitz arm

This part allows $f$ to be any 1-Lipschitz graph in the cone. Set $S=L$ with the box size of section 2, and take $0<t\le\sigma$ with $2\sigma<S$, shrinking $\sigma$ further as needed. On $0\le s\le S$ the vector
$$
                       (L_t(s), B_t(s))
$$
is nonzero. Simultaneous zeros would give the square by the same check as in section 2, now using $B_t\le0$ to show the depths are genuine. At $s=0$ it is in quadrant II. At $s=S$ it is in quadrant IV for small $t$, since $S+f(S)-f(S-f(S))>0$ and $t+g(t)-S<0$.

Lift the angle of this new planar vector continuously to $\phi(t,s)$, starting in $(\pi/2,\pi)$ at $s=0$. The parameter strip is contractible. The terminal angle is in
$$
             (-\pi/2,0)+2\pi k
$$
for one fixed integer $k$. This is exactly the degree in section 2. The local degree at the downward direction is the signed crossing count of the lifts $-\pi/2+2\pi j$ as $s$ increases. Near each such lift increasing the angle takes the first component from negative to positive. Equivalently, the one-dimensional degree at each level is the difference of the indicators that the terminal and initial angles exceed it. Summing over levels gives $k$, including when the crossing sets are infinite. Only finitely many levels meet a compact cut. The directions here refer to the vector in (1), so south for (1) corresponds to the north residual direction of section 2 at the running maximum cut. We can take a running maximum $\tau\le\sigma$ in section 2 with this same box, so $k\ne0$.

Suppose $k<0$. For each $t$ the lifted angle must pass through $-3\pi/2$ (north). At every such $s_2$ there is an earlier $s_1<s_2$ with angle $-\pi/2$ (south). Both satisfy $L_t=0$. Write $x_i=t-f(s_i)-g(t)$ and use $r_i$ from (1). Then
$$
 g(x_1)>g(t)+t-s_1>g(t)+t-s_2>g(x_2).
$$
In fact $x_1<x_2$. If $x_1>x_2$, put $d=s_2-s_1>0$ and $e=f(s_2)-f(s_1)=x_1-x_2>0$. The two root equations give
$$
 f(r_2)-f(r_1)=d+e,\qquad r_2-r_1=d-e,
$$
contradicting the Lipschitz bound. Equality of the $x_i$ contradicts the strict height comparison. The south root is genuine, so $0<x_1<x_2$. It follows that **no north root at this lifted level can have $x_2$ a running maximum depth of $g$**.

Such a north root is nevertheless forced. At $t=\sigma$ the compact set of these north roots has a strictly positive minimum output depth. Choose a running maximum depth $z$ below that minimum and a small $\epsilon<z$. On $[\epsilon,\sigma]$ restrict the degree of $\phi(t,s)+3\pi/2$ to the open portion $0<s<S$ where $x(t,s)<z$. Under the preceding exclusion there are no zeros on the moving boundary $x=z$ or the fixed sides. At $t=\epsilon$ every root is included because $x\le t<z$, so the degree is $-1$ by the endpoint signs. At $t=\sigma$ the degree is zero. Homotopy invariance on the varying open set gives a contradiction.

Thus $k\ge0$. In particular, under square exclusion the localized integer would have to be **strictly positive**. This argument applies through Lipschitz constant one. It does not yet rule out a positive integer for all such slopes.

## 4. A differentiable function for the other sign

Suppose first that $a+b<1$. Put $h=t-x$. The shift $D$ is now an independent variable. Use
$$
 \mathcal W(t,x,D)=\int_x^t g(z)\,dz+
          \int_{x-D}^{t-D} f(z)\,dz-\frac{(t-x)^2-D^2}{2}.
$$
It is $C^1$ by continuity of the two graphs. For $s=t-D$, $r=x-D$, its three partial derivatives, in that order, are
$$
 p=g(t)+f(s)-h,\qquad q=h-f(r)-g(x),\qquad
 C=D-f(s)+f(r). \tag{2}
$$
These formulas explain why it matters that the arms are graphs. No derivative of a height has entered the calculation.

For fixed $t,x$ the difference of two values of $C$ for increasing shifts is at least $1-a-b$ times the increment of $D$. The extensions preserve the secant bounds. Since $f$ is bounded, $C$ has a unique root $D(t,x)$. This gives the unique minimizing shift. It is continuous by strict crossing, using any two nearby bracketing shifts. Thus
$$
        W(t,x)=\min_D\mathcal W(t,x,D)
         \quad\text{has}\quad \nabla W=(p,q)
$$
evaluated at that shift. For clarity, bound a difference of minima from above by holding the old minimizer fixed and from below by holding the new minimizer fixed. The mean value theorem and continuity of the minimizer and the two partial derivatives give the asserted partial derivatives in either direction, and they are continuous. The proof works without a derivative of the minimizer. The file Reduction.lean proves the two partial derivative statements from differentiable primitives, continuous heights and the strict secant bound.

### The wedge and its boundaries

Consider $0<t\le\sigma$, $-t\le x\le t$. At every stationary shift $|D|\le h$ by the 1-Lipschitz bound, hence all arguments are uniformly small as $\sigma$ decreases.

* If $x\le0$, then $s>0$. Otherwise $D=-f(r)\le0$ is incompatible with $s=t-D\le0$. Also $r\le0$, since $r>0$ would imply $x=r+f(s)-f(r)>0$. Thus $D=f(s)>0$, $q=h>0$, and $p<0$ at $x=-t$ since $f(s)<s<t$ and $g(t)<t$.
* At $x=t$ one has $D=0$, $W=0$, and $(p,q)=(f(t)+g(t))(1,-1)$.
* If $q\le0$ then $x,r>0$. Indeed, $r\le0$ would give $x\le f(s)<s\le h$ and $h\le g(x)$, impossible. If $p=q=0$ then the four actual points $(s,-f(s)),(t,g(t)),(x,g(x)),(r,-f(r))$ form a square. Its adjacent side vectors at the first point are $(D,h)$ and $(-h,D)$, with $h>0$.

Consequently the gradient does not vanish on the punctured wedge. The same checks for simultaneous zeros apply to **every** stationary shift when $a+b=1$, even if it is not unique. Extending the wedge to the negative $x$ side supplies uniform boundary signs without a thin-cone condition.

### Matching the integer exactly

Lift the gradient angle on the wedge from quadrant II at $x=-t$ to $-\pi/4+2\pi j$ at $x=t$. We claim $j=k$, including the sign. At fixed small $t$, compute the degree of the following two functions in variables $(s,h)$, in the displayed order. Retain only common zeros with $h-f(s-h)-g(t-h)<0$.
$$
 M=s+f(s)-f(s-h)-t,\qquad N=h-f(s)-g(t).
$$
The open set can be cut by $0<s<S$, $0<h<2t$ and that strict inequality. At a common zero the inequality is exactly $B_t(s)<0$, and $x,r>0$ were proved above. Hence $0<h<t$ and $s\le t+h\le2t<S$. No common zero is on the boundary, including the diagonal, by positivity and square exclusion.

Eliminating $h$ first gives $h=f(s)+g(t)$ and the remaining function is $L_t(s)$. Its selected degree is $k$. Eliminating $s$ first gives $s=t-D(t,t-h)$, since $M$ increases strictly in $s$ with slope bound $1-a-b$. The remaining function $N$ is $-p(t,t-h)$ and the selection is $q<0$. Both the change $h\mapsto x=t-h$ and the sign on $p$ reverse orientation, so the result is the signed south degree $j$ of $\nabla W$.

For either elimination, one can substitute the unique root of the eliminated equation into the other function by linear interpolation. Common zeros stay fixed throughout. Deform the strictly increasing equation to its variable minus its root, and use translation in that variable, excision and the product property. This explains the orientation without assuming isolated simple roots.

## 5. Why a positive integer is impossible

Use $0\le y\le t$ and set
$$
               U(t,y)=W(t,2y^2/t-t).
$$
On the open octant this change of variables has positive Jacobian. With $z=y/t$ the gradient becomes
$$
             \big(p-(1+2z^2)q,\;4zq\big).
$$
At $y=0$ it points left. At $y=t$ it is a positive multiple of $(1,-1)$, and $U=0$ there. The lifted change across the octant is
$$
                     -5\pi/4+2\pi j.
$$
To check the lift, interpolate the inner coordinate from $2y-t$ to $2y^2/t-t$. The derivative in $y$ stays positive inside, the initial angle moves in quadrant II to $\pi$, and the terminal direction stays fixed. The first affine change transforms covectors by $(p,q)\mapsto(p-q,2q)$, homotopic to the identity through $(p-\lambda q,(1+\lambda)q)$, preserving the terminal ray and initial quadrant. The sweep on a circular arc has the same change as on a cut $t=\mathrm{constant}$ since the two boundary directions are fixed and the lift is continuous.

Reflect $U$ evenly across $y=0$ and oddly across $y=t$, continuing around all eight octants. The reflections generate the dihedral group with their product a quarter-turn. Four such turns restore the sign. Even reflection matches first derivatives because the normal derivative vanishes. Odd reflection does so because the function and its tangential derivative vanish. Since $U=O(t^2)$ and $\nabla U=O(t)$, the resulting function on a small disk is $C^1$ at the origin with an isolated critical point there. Every octant contributes the same angle change. Reflection reverses both the order of traversal and the target orientation, and a minus sign only adds a constant angle.

The index of the gradient is therefore
$$
                 \frac8{2\pi}(-5\pi/4+2\pi j)=-5+8j.
$$
By [Fontenele and Xavier, Lemma 3.1](https://arxiv.org/pdf/1404.2577), an isolated critical point of a $C^1$ function on the plane has gradient index at most one. Thus $j\le0$. Since $j=k$, sections 2 and 3 give a contradiction.


## 6. Equality in the slope bound

Now let $a+b=1$. A minimizing shift may cease to be unique. We retain the integer of section 3 and regularize the action before computing the gradient index. A single fixed approximation over every scale would require a uniform separation that square exclusion does not supply.

In $\mathcal W$ multiply the $f$ integral by a smooth function $\lambda(t)$, $0<\lambda(t)<1$. For each $t>0$ the new stationary equation is strictly increasing in $D$ with margin $1-\lambda(t)$. Its root is continuous by local bracketing. The reduced gradient becomes
$$
 \left(
   g(t)+\lambda(t)f(s)-h+\lambda'(t)\int_r^s f(z)\,dz,\quad
   h-\lambda(t)f(r)-g(x)
 \right).
$$
This follows by the same two-sided difference estimate. At the diagonal its direction is still $(1,-1)$. At $x=-t$ it stays in quadrant II if the perturbation is small enough.

Here is a precise choice. On each compact depth interval away from zero, there is a positive tolerance for $|1-\lambda|+|\lambda'|$ ensuring both nonvanishing and the left-edge signs. Otherwise take violating points with perturbations tending to zero and pass to a limit of $(t,x,D)$. The bound $|D|\le h$ gives compactness. The limit would violate one of the checks in section 4 at an original stationary shift. This argument uses every stationary shift and needs no selection at equality.

Cover $(0,\sigma]$ by the closed bands $[\sigma 2^{-n-1},\sigma 2^{-n}]$ for $n\ge0$. Take a smooth locally finite partition of unity on this half-open interval with supports bounded away from zero. Arrange that only one member is active near $\sigma$, where it is one. For instance use slightly enlarged bands with overlaps only between neighbors. Set $1-\lambda$ equal to the sum of these functions multiplied by individual positive constants. On each band bound the contribution of each term and its first derivative by less than the smaller of the tolerance and $1/2$, divided by twice the number of intersecting supports. This is possible since each support meets finitely many bands. The resulting function has the required smallness, $|\lambda'|\le1$, and is constant near $\sigma$. Its top value $c$ can be made as close to one as desired. One can take the functions constant or smoothly extended just past the top edge.

The bounds $U=O(t^2)$ and $\nabla U=O(t)$ in section 5 persist, since the extra derivative term is $O(t^2)$. Thus the reflection proof gives $j\le0$ for the regularized gradient. At $t=\sigma$ it agrees with the constant replacement $f\mapsto cf$ including the derivative in $t$. On this single compact cut the original vector in (1) has positive minimum norm and strict endpoint quadrants. Both persist under $f\mapsto c'f$ for every $c'\in[c,1]$ if $c$ is close enough to one. Hence the signed south count there stays $k$. For $cf$ the increasing elimination in section 4 works on this cut and gives $j=k$. It only uses the nonvanishing of (1) on the cut and the cone and slope bounds. No assumption of square exclusion for an approximating closed curve is being made.

We have now obtained $k\ne0$, $k\ge0$ and $k\le0$ also at equality. This proves the theorem.

### A more general condition on ordered intervals

It even suffices that the chosen graph be 1-Lipschitz and, on the extended graph, that for each $h>0$
$$
                 z\longmapsto z+f(z+h)-f(z)
                 \quad\text{be nondecreasing}. \tag{3}
$$
Here one may first shorten the graph interval and then use the constant extensions above. Indeed (3) is the monotonicity of $M$ in section 4 with $z=s-h$. Replacing $f$ by $\lambda f$ makes this increase strict with margin $1-\lambda$, since the result is a convex combination with the identity. The same holds for the shift equation because $C=-M$ at $s=t-D$, $h=t-x$. Only $h\ge0$ is needed. The minimizing construction needs only a one-sided derivative at $h=0$. More explicitly, the two difference bounds give the continuous interior gradient up to this edge, where the value is zero and the limiting gradient is normal. Integrate the interior gradient along segments approaching the edge to obtain the one-sided first-order expansion there. All remaining steps are unchanged. This extension is on paper.

For example take the baseline $.005s$ and, on each interval $[3.98,4.02]10^{-n}$ for positive integers $n$, replace it by two linear pieces of successive slopes $1/2,-1/2$, keeping both endpoint values. Then add $.01s^2$ on the whole interval $[0,1]$. The first rising piece has length $.0202\cdot10^{-n}$. The heights stay strictly between zero and depth for positive arguments. The slopes have magnitude less than one. At any two ordered differentiability points the earlier slope minus the later slope is at most one, because the added derivative is increasing. The constant extensions preserve this bound. Thus the Lipschitz function in (3) has nonnegative derivative almost everywhere for each fixed $h$ and is nondecreasing. On every initial interval the infimum of slopes is $-1/2$ and the supremum exceeds $1/2$. This illustrates why the ordered formulation is more flexible.

## 7. What goes wrong with pointwise cancellation

Here is an explicit local obstruction for the previous area approach. Use coordinates $(z,y)$ for depth $4+z/10^4$ and downward height $y/10^4$. Join the knots in the following table linearly using absolute heights. The actual upper and lower graphs are $(z,-f(z))$ and $(z,g(z))$ in the scaled chart.

| Upper depth | Upper height | Lower depth | Lower height |
| ---: | ---: | ---: | ---: |
| $-680$ | $196.6$ | $-680$ | $386.925$ |
| $-200$ | $199$ | $126.5$ | $24$ |
| $0$ | $299$ | $152$ | $76.02$ |
| $200$ | $201$ | | |
| $300$ | $201.5$ | | |

The upper slopes are $.005,.5,-.49,.005$. The lower graph is the maximum of the lines $24+.45(126.5-t)$ and $24+2.04(t-126.5)$. Both arms fit the thin cone of height at most one hundredth of depth in the original coordinates. For $s>r$ put $h=s-r$, $D=f(s)-f(r)$ and
$$
     P=(s+D,h-f(s))=(t,v),\qquad T=(r+D,h-f(r))=(x,w).
$$
These complete the square on the two upper points toward the lower arm. For $v\le g(t)$, $t\le152$, use $x=t-h$ to get
$$
 \begin{aligned}
 g(x)-w &\ge 24+.45(126.5-t)-.55v-.55f(s)+f(r)\\
        &\ge 196-.55\cdot299+.45\cdot24-1.572\cdot25.5\\
        &=283/125>0 .
 \end{aligned}
$$
The second inequality uses the two affine pieces of $g$. Both arguments must be in the respective domains when invoking a real boundary.

There is no square anywhere on these two arcs. Three vertices on one graph would give perpendicular secants, excluded by $.45\cdot2.04<1$ and $.5^2<1$. Two opposite vertices on each are impossible because their midpoints have opposite height signs. For adjacent pairs only the downward translation can reach the lower arm, and the strict gap rules it out.

Moreover for every $-130\le t\le152$ and $-f(t)<v\le g(t)$ there is a placement with this $P$, and every such placement has $T$ strictly between the graphs. Extend $f$ constantly to evaluate $s+f(s)-f(s-f(s)-v)-t$ on $[t-103,t+103]$. Since $196\le f\le299$ it brackets zero. At a root the side identity $v+f(t)=(1+mn)h$ for two secants $m,n$ gives $h>0$. The corresponding identity for $T$ gives $w>-f(x)$. The bounds $r\ge-26857/40$, $s\le255$ and $x\ge-22737/40$ keep the actual points in range. The upper bound on $w$ follows from the preceding gap.

At the target $(x,w)=(-123.5,1)$ order the inverse placements of $T$ by $r$. The row derivative is $J=1+f'(s)-f'(r)+f'(s)f'(r)$. Select an input when $-130\le t\le152$ and $-f(t)<v\le g(t)$.

| $r$ | $J$ | $g(t)-v$ | Retained |
| ---: | ---: | ---: | --- |
| $-129200/599$ | $599/400$ | $1649983/11980$ | yes |
| $-100$ | $-47/200$ | $-1/2$ | no |
| $-10400/203$ | $203/400$ | $193/406$ | yes |

The signed sum is two throughout the open box $|x+123.5|<.01$, $|w-1|<.01$. The bundled script solves all 16 affine pairs exactly. Each pair is excluded by an interval bound valid on the entire box or lies in the strict interior of its pieces. The script checks the affine inequalities at all four corners, using a single valid lower line throughout each retained sheet and checking both lines for the excluded sheet. Thus the overcount occurs on positive area. This finite local example does not realize a square-free closed curve or all scales of a tip.

For a direct link to the theorem, repeat the motif near a tip with scale factors $\lambda_n=1000^{-n}$, $n\ge1$, in actual depth and height. Use the baseline $.005s$ on each side. On the upper arm the replacement already matches it at both ends. On the lower arm join the endpoints of the motif to the baseline at $3.9\lambda_n$ and $4.03\lambda_n$ respectively. These continuous graphs stay in the cone by linear interpolation. The upper arm has $a+b=.99$ while the opposite slopes violate the previous product test since $.5\cdot2.04>1$.

The three roots persist at every copy. Divide coordinates by $\lambda_n$ near one copy. For $|x-3.98765|<10^{-6}$ and $|w-.0001|<10^{-6}$ every inverse pair has $h=w+f(r)>0$, $|r-x|\le h/2$ and $h\le.000101+.01r$ once $r>0$ (a nonpositive $r$ is impossible by the same bound with $f(r)=0$). Hence $3.96<r<4.01$ and $3.96<s<4.06$. There $f(r)\le.0299$ and $f(s)\ge.0198$, whence $r=x+f(r)-f(s)<3.998$ and $s=r+f(r)+w<4.029$. These points lie in the certified upper motif. The script's strict lower tests therefore still apply. One can install these arms at each end of an open horizontal segment, with the axis between the arms and the two tips supported, joining the corresponding upper and lower ends by disjoint arcs on their own sides within the intervening strip. The new test ensures a square in any such completion. It gives no location for that square.

## 8. A necessary condition when stationary shifts are multiple

Here we allow the chosen arm to be **1-Lipschitz** with no additional bound on the range of slopes. Suppose a candidate has the nonzero degree from section 2 under square exclusion. Keep (2) and minimize only with respect to $D$. A stationary shift has $C=0$. A minimizing shift achieves the global minimum in that variable and is necessarily stationary.

**Necessary condition.** At arbitrarily small $t>0$ there is an $x$ with $0<x<t$ and two or three distinct stationary shifts $D_i$ at these same depths with positive weights $w_i$ summing to one. All but at most one of the shifts are global minimizers. They satisfy
$$
 \sum_i w_i(p_i,q_i)=(0,0),\qquad
 \sum_i w_iD_i=g(x)-g(t),
$$
$$
 \sum_i w_i f(t-D_i)=t-x-g(t),\qquad
 \sum_i w_i f(x-D_i)=t-x-g(x). \tag{4}
$$
The stationary shifts use the extension of $f$. Individual shifts need not give four true boundary points. The last three identities follow from (2) and $p_i+q_i=D_i+g(t)-g(x)$. Both components are nondecreasing in the order of the stationary shifts. For $D_1<D_2$ their increments sum to $D_2-D_1$ and each increment is at most that amount by the Lipschitz bound.

### Proof by a smooth approximation of the minimum

Suppose the condition fails throughout a sufficiently small wedge. At $x\le0$ and at $x=t$ the earlier sign checks already rule out cancellation. A single zero vector is impossible by square exclusion. Write $K(t,x)$ for the convex hull of the planar vectors $(p,q)$ at all global minimizing shifts. This set is compact. It excludes zero, and every segment joining a stationary vector to any point of $K$ avoids zero. Indeed any finite convex combination in the plane reduces to a combination of at most three of the original points by eliminating affine dependence. This also proves compactness for the hull of a compact set. A zero on such a segment would consequently be a combination of at most three vectors including at most one nonminimizing vector. Remove duplicates and zero weights.

Take $\sigma<1/4$. All stationary shifts have $|D|\le h\le2t$ so are strictly inside $[-1,1]$. The potential is coercive in $D$ since the heights are bounded. Let $\eta(t)=\epsilon(t)^2$ for a smooth positive function on $(0,\sigma]$, chosen small below. Consider
$$
 W_*(t,x)=-\eta\log
 \frac{\int_{-1}^1\exp(-\mathcal W(t,x,D)/\eta)\,dD}
      {\int_{-1}^1\exp(-D^2/(2\eta))\,dD}.
$$
It is $C^1$ off the tip and $W_*(t,t)=0$. For fixed $\eta$ the gradient equals the weighted average of the planar vectors in (2), with the numerator's normalized weights.

To bound the derivative due to varying $\eta$, use either potential $A$ in this ratio. Write $m=\min A$ and $J=\int\exp(-(A-m)/\eta)$. Uniformly on our wedge both potentials are Lipschitz in $D$ with a common bound. For small $\eta$ one has $c\eta\le J\le2$ with a fixed $c>0$, by using an interval of length $\eta$ next to a minimizer. With $w=\exp(-(A-m)/\eta)/J$, differentiation gives
$$
 \partial_\eta\left(-\eta\log\int e^{-A/\eta}\right)=\int w\log w .
$$
This last quantity is between $-\log2$ by convexity and $\log(1/(c\eta))$ by the pointwise bound. Thus the extra $t$ derivative is $O(|\epsilon'|\epsilon(1+|\log\epsilon|))$.

As $\epsilon\to0$ with $|\epsilon'|\le1$, on any compact band every limit of gradients at converging base points belongs to $K$ at the limiting point. Indeed outside any neighborhood of the limiting minimizers the excess of the limiting potential above the minimum has a positive lower bound. This persists with half the bound nearby by compactness. The normalized mass there vanishes by the estimate for $J$. Continuity of (2) and compactness of the convex hull give the claim.

On each compact band impose a sufficiently small positive upper bound on $\epsilon$ with $|\epsilon'|\le1$ to guarantee the following.

* The gradient is nonzero. Every straight segment joining it to a stationary planar vector at the same base point avoids zero.
* At $x=-t$ the gradient is in quadrant II. At $x=t$ it is a positive multiple of $(1,-1)$, using the exact diagonal identity.
* Its norm is at most $30t$. At any stationary shift $|D|\le2t$, both graph arguments have absolute value at most $3t$ and both components in (2) have absolute value at most $6t$.

Each failure would contradict the limiting statements on a compact band, taking also a subsequential limit of the stationary shifts and segment parameters when needed. Use the partition construction of section 6 for $\epsilon$ to satisfy these bounds on all bands. The diagonal identity and gradient bound imply $W_*=O(t^2)$. The reflected index argument of section 5 gives $j_*\le0$ for the gradient of $W_*$.

### The comparison still counts all stationary shifts

For fixed small $t$ compute the degree of $(p,C)$ in $(x,D)\in(-t,t)\times(-1,1)$ on the open portion where $q<0$. This is $k$. To see the sign, start with the joint system $(M,N)$ of section 4 and eliminate $h$ only, which needs no slope restriction. The coordinate change $(s,h)\mapsto(x,D)=(t-h,t-s)$ and the equation change $(M,N)\mapsto(p,C)=(-N,-M)$ both have determinant $-1$. The selected zeros correspond exactly by the cone checks, and one can excise to their common neighborhoods. In particular any zero in the new box with $q<0$ satisfies $x,r>0$ and $0<s<2t<S$.

Linearly interpolate $(p,q)$ to $\nabla W_*$ while leaving $C$ fixed. Use the moving open portion $q_\theta<0$ of the same box. No zero of $(p_\theta,C)$ crosses $q_\theta=0$ by the segment property on stationary shifts. Neither vertical edge allows a crossing by the endpoint signs there. On $D=\pm1$ one has $|C-D|\le2t<1$. At the end of this interpolation the planar gradient is independent of $D$. One may then deform $C$ to $D$ without a boundary crossing, using the same bounds and nonvanishing of the planar gradient. The product degree is $j_*\cdot1$. Thus $k=j_*\le0$, contrary to sections 2 and 3. This proves (4).

This identifies a more specific obstruction than the existence of extra roots alone. For example, if at each depth pair all the stationary planar vectors lie in some open half-plane through zero, then (4) is impossible. No continuous choice of that half-plane is required. It suffices to rule out just the combinations in (4), including their minimizer requirement, at all sufficiently small depth pairs.

## 9. A check on the remaining gap

Even the minimizer requirement in (4) does not turn the average into a square **at that same depth pair**. Here is an example using exact terminating decimals.

Start both graphs on the baseline $.05s$. On $[.8,1.1]$ replace the upper height by the polyline through
$$
 (.8,.04),\quad (.89,.045),\quad (.91,.055),\quad
 (.99,.055),\quad (1,.0525),\quad (1.01,.045),\quad (1.1,.055).
$$
For the lower height join $(.8,.04),(.9,.05),(1,.05),(1.1,.055)$ linearly. Both graphs satisfy the cone bounds. The upper graph is $3/4$-Lipschitz.

Take $t=1$, $x=.9$. All stationary shifts obey $|D|\le.1$. On $|D|\le.01$ direct substitution gives
$$
 C(D)=-.0025(1-|D|/.01).
$$
On $[-.1,-.01)$ one has $f(t-D)\ge.045$ and $f(x-D)\le.055$ so $C<0$. On $(.01,.1]$ one has $f(t-D)\le.055$ and $f(x-D)=.045-(D-.01)/18$ so $C>0$. Thus the only stationary shifts are $-.01$ and $.01$, with the latter the unique global minimizer. Their planar vectors are $(-.005,-.005)$ and $(.005,.005)$. The half weights satisfy (4) exactly. A true zero would require $D=g(x)-g(t)=0$, where $C(0)=-.0025$.

The construction can be repeated on disjoint scaled bands $10^{-n}[.8,1.1]$ for all positive integers $n$. All stationary shifts at the scaled pairs stay within the corresponding test band in the two graph arguments. The Lipschitz bound is preserved. Consequently averages can cancel at arbitrarily small scales without giving actual zeros at those specified pairs. This example makes no assertion of square exclusion at other pairs. In particular it does not have the nonzero-degree conclusion of section 2 as a hypothesis.

## 10. Verification and roadmap

**What was checked.** The bundled audit records 39 Lean theorems. The proofs include shift growth and uniqueness, the actual square equations, ordered contacts, a running-maximum obstruction, the mean-value argument for differentiating a minimum, the partial derivatives of the reduced function under the strict slope bound, and the identities for averaged shifts. The index obstruction in Lean has explicit angle and index hypotheses. The Python certificate checks the finite configuration in section 7 with rational arithmetic.

**Paper steps.** The whole-curve degree, localization to a candidate, the degree eliminations and their signs, the reflected gradient and its index, the variable regularization at equality, the extension (3), and the existence of combinations in section 8 are mathematical arguments outside the Lean audit. The second Python script checks the affine pieces and the exact two-shift cancellation in section 9. The separate nested-cap appendix in the bundle gives a further sufficient test for some arms which double back in depth, using the preceding Signed Area note.

**Next objective.** Under a 1-Lipschitz graph hypothesis, section 3 already forbids negative degree. The remaining local target is to exclude positive degree when the stationary shifts of (2) cannot be reduced to a single continuous branch. A pointwise replacement of (4) by a single exact shift fails by section 9. The needed information must couple different depth pairs, for example by tracking how the minimizing shift changes across neighboring pairs. More generally the argument does not handle arbitrary nongraph arms, and no construction of the required supporting rays for every Jordan curve is given. These are independent restrictions on the route to the unrestricted conjecture.

