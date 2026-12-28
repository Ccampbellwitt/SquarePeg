# Two signs at one mean depth

December 28, 2026 · Research note based on main at `1a4f818`

**Status.** This is a paper argument for a necessary local condition, pending further review. Its input is the nonvanishing outer field with normalized index one on two conical graph arms. The argument does not derive that input for arbitrary Jordan curves. The mixed degree continuation, mountain pass and multiplicity argument below have not been formalized in Lean.

## 1. Statement and conventions

Let $L>0$ and let $f,g$ be continuous, zero for nonpositive arguments, with $0<f(y),g(y)<y$ for $0<y\le L$. They may be extended constantly past $L$. The lower and upper arms are $(y,-f(y))$ and $(y,g(y))$. Use
$$
D=t-s,\quad r=s-h,\quad x=t-h,\quad H_o=f(s)+g(t),\quad H_i=f(r)+g(x),
$$
$$
A=f(s)-f(r)-D,\quad B=g(t)-g(x)+D,\quad p=H_o-h,\quad q=h-H_i .
$$
Assume the vector $(A,B)$ evaluated at $h=H_o$ is nonzero on $[0,L]^2\setminus\{(0,0)\}$ and has a continuous argument with values in $(\pi/2,\pi)$ on the positive vertical axis and $(3\pi/2,2\pi)$ on the positive horizontal axis. This is the index-one case of `IndexedLift` in `SquarePeg/PairedDepthsIndex.lean`. The repo's `outer_index_one` in `SquarePeg/PairedDepthsOuterIndex.lean` handles a nonzero normalized index. Nonvanishing alone also allows index zero.

For $0<z<L/4$, introduce
$$
s=z+u,\quad x=z-u,\quad t=z+v,\quad r=z-v,\quad h=u+v,
$$
$$
F_z(u)=\tfrac12[f(z+u)+g(z-u)],\qquad
G_z(v)=\tfrac12[f(z-v)+g(z+v)] .
$$
Call $(u,v)$ a mixed root when $v=F_z(u)$ and $u=G_z(v)$. We consider $0\le u,v\le3z$. The cone gives $0<F_z(w),G_z(w)<z$ on $[0,z]$ and $0<F_z(w),G_z(w)<w$ for $z<w\le3z$. Applying this to the larger coordinate shows every root has $0<u,v<z$. All four arms' marks therefore have positive depths, $0<h<\min(s,t)$, and a common mean $z=(s+x)/2=(t+r)/2$.

Write $J=H_o-H_i$. At a mixed root direct substitution gives
$$
                       A=B=p=q=J/2.                         \tag{1}
$$
In particular $J=0$ would give a nondegenerate square, by the algebra of `graph_square` in `SquarePeg/PairedDepthsLift.lean`. Our outer nonvanishing assumption excludes this equality.

**Claim.** At arbitrarily small positive means $z$ there are at least two distinct mixed roots with $J>0$ and at least one with $J<0$. The negative root may be required to lie on a compact connected family of negative mixed roots reaching a diagonal equal-drop witness. The diagonal witness can have a different mean. This argument uses neither an inner angle lift nor the smooth failure premises of `three_at_cut`.

## 2. Signed count on each mean slice

Use the output order
$$
              (N,M)=(u-G_z(v),\ v-F_z(u)).
$$
Its total Brouwer degree on $(0,z)^2$ is $+1$ by straight-line deformation of the self-map $(G_z(v),F_z(u))$ to the center. We show that the degree on $J<0$ is $+1$, leaving degree zero on $J>0$.

In positive coordinates $(s,t,h)$ deform the following three outputs, in the displayed order, for $0\le\lambda\le1$:
$$
\left(A-B,\ h-(1-\lambda/2)H_o-(\lambda/2)H_i,\
                    s+t-\lambda h-2z\right).                 \tag{2}
$$
Work in $(0,L)^3$ on $A+B<0$. At a limiting selected zero, $A=B\le0$, $s+t\ge2z$ and $h\ge H_o/2>0$. If $s\le h$, then $f(r)=0$ and $D\ge f(s)\ge0$. Now $x\le D$, so $B=g(t)-g(x)+D>0$ whenever $t>0$. If $t=0$ then $D=-s<0$. Both alternatives are impossible. Exchange the arms to get $t>h$ too. Thus $s+t=2z+\lambda h<2z+(s+t)/2$, so $s+t<4z<L$. Finally $A+B=0$ would give $H_o=H_i=h$ and a forbidden outer zero. The selected zero set is compact in the open domain throughout the homotopy. These estimates apply uniformly on any closed mean band inside $(0,L/4)$.

At $\lambda=0$, the last two equations set $t=2z-s$ and $h=H_o$. The elimination sign is $-1$, since replacing $(s,t,h)$ by $(s,h-H_o,s+t-2z)$ swaps the last two coordinates after triangular translations. On the resulting segment in increasing $s$ the selected zeros of $A-B$ are the southwest crossings of the outer argument. Locally $\cos\theta-\sin\theta$ has the sign of $\theta-(5\pi/4+2k\pi)$ there. The argument starts in $(\pi/2,\pi)$ and ends in $(3\pi/2,2\pi)$. Summing the one-dimensional degree at the finitely many relevant lifted levels gives $+1$, including nonisolated crossings. Hence (2) has degree $-1$.

At $\lambda=1$, first eliminate $h=s+t-2z$ with sign $-1$. Setting $u=s-z$, $v=t-z$ then gives the first two outputs as $(2N-2M,N+M)$, an output transformation of determinant $4$. All selected roots here satisfy $u,v>0$ by the two equations and positive outer depths. They satisfy $u,v<z$ by $x,r>0$. Conversely each negative mixed root gives one selected root. The eliminations use ordinary product degree, since in an isolating neighborhood one can replace the eliminated variable in the other outputs by its specified value through linear interpolation while leaving the last equations unchanged. This proves the two signed counts. See also the [basic properties of Brouwer degree](https://encyclopediaofmath.org/wiki/Brouwer_degree).

## 3. A connected family through the diagonal

On any band $0<z_0<z_1<L/4$ the set of negative mixed roots in $(z,u,v)$ is compact by the strict depth bounds and (1). One connected component reaches both end faces. Otherwise compactness and equality of components and quasicomponents in compact metric spaces give a clopen partition separating the two faces. Isolate the part containing the lower face's roots from the other part by open neighborhoods. Its localized degree is constant across the band by excision and homotopy invariance, using coordinates $(u/z,v/z)$ to fix the domain. Yet its degree is one below and zero above. This proves the assertion.

Choose past records $a$ of $f$ and $b$ of $g$ in $(2z_0,z_1)$. To arrange this for any prescribed small mean, first choose $z_1$ above the mean, then choose records below $z_1$ by taking positive maxima on short initial intervals, and finally take $z_0$ below both half-record depths and the prescribed mean. On the chosen component put $X=s-a$ and $Y=t-b$. At $X=0$, $A<0$ and the record at $a$ force $D>0$. At $Y=0$ similarly $D<0$. The continuous function
$$
               \max\{\min(X,Y),\min(X,-D),\min(Y,D)\}
$$
is negative at the lower face and positive at the upper face. Neither wall permits equality to zero, as on $X=0$ the expression has the sign of $Y$ and on $Y=0$ it has the sign of $X$. Thus at some point $XY<0$ and $D=0$. Here $s=t$ lies strictly between the records, $r=x$, and
$$
 f(r)-f(s)=g(r)-g(s)>0,\qquad
 s-r=f(s)+g(r)=f(r)+g(s).
$$
This is the diagonal mixed equality from `PairedDepthsDiagonal.lean`. The same component has a negative mixed root at every mean in the band. No identification with a particular previously chosen component is needed.

## 4. A rising minimax value

Define the action
$$
 W(z,u,v)=\int_{z-v}^{z+u} f(y)\,dy+
          \int_{z-u}^{z+v} g(y)\,dy-2uv .
$$
Continuity of the profiles suffices for the fundamental theorem of calculus. The action is $C^1$ and
$$
 W_u=2(F_z(u)-v),\qquad W_v=2(G_z(v)-u),\qquad W_z=J .
$$
Use the fixed square $P=[0,3]^2$ and $V(z,a,b)=W(z,za,zb)$. Its spatial critical points are precisely the mixed roots. There $V_z=J$ because the two extra chain-rule terms vanish. The spatial gradient equals $-2z(M,N)$, so its local degree is the negative of the local degree of $(N,M)$.

Let $c(z)$ be the infimum, over all continuous paths in $P$ from $(0,0)$ to $(3,3)$, of the maximum of $V(z,\cdot)$ on the path. At $(0,0)$ the value is zero and both spatial derivatives are positive. Any path crosses a sufficiently small quarter-circle on which $V$ has a strictly positive minimum. At $(3,3)$ the value is strictly below $16z^2-18z^2<0$ by the cone and zero extension. Thus $0<c(z)\le16z^2$. At every other boundary point a feasible direction strictly decreases $V$. On $a=0$ reduce $b$, and on $a=3$ increase $b$, since $V_b$ has the respective strict signs. Use the symmetric directions on the other sides.

On closed mean bands $V_z$ is bounded, so using the same paths at two means shows $c$ is Lipschitz there. There are arbitrarily small positive $z$ with $c'(z)>0$, by absolute continuity on closed bands, strict positivity and $c(z)\to0$. Fix one such $z$ and write $c=c(z)$.

Here is the deformation argument used twice below. Suppose paths of maximum at most $c+e^2$ can, for every sufficiently small $e>0$, be chosen in a fixed closed subset $Q\subseteq P$ such that every spatial critical point in $Q$ at level $c$ has $V_z<0$. At each point of $Q$ at level $c$, choose a constant vector $w$ with
$$
                    V_z+\nabla_{a,b} V\cdot w<0 .
$$
At critical points take zero. Elsewhere take a large multiple of a feasible descent direction. The endpoints are outside the level. Each choice works in a neighborhood with a strict margin. At a boundary point keep the direction tangent or inward on every incident face and avoid other faces by shrinking the neighborhood. Use a finite cover and continuous partition of unity, with an additional zero vector off the level neighborhood, to obtain a bounded continuous field on $P$ vanishing near the endpoints. The displacement $y\mapsto y+e w(y)$ stays in $P$ for all small $e$ by taking the supports compactly inside the chosen neighborhoods and using convexity. The strict inequality holds uniformly on the compact level in $Q$, hence in a relative neighborhood of that level. A uniform first-order estimate now decreases $V$ there on replacing $(z,y)$ by $(z+e,y+e w(y))$. The rest of the original path is uniformly below $c$ for small $e$, by compactness of $Q$ and the bound $c+e^2$. It stays below $c$ after displacement. This gives $c(z+e)\le c+e^2$, a contradiction. If the compact level in $Q$ is empty, the same conclusion follows directly by compactness.

Taking $Q=P$ forces a positive mixed root at level $c$, since $J=0$ is excluded.

## 5. Why one positive root cannot suffice

Suppose there were only one positive mixed root on this entire slice. By compactness and continuity it is an isolated spatial critical point, and by section 2 its local gradient index is zero. The planar critical-point classification of [Alessandrini and Magnanini, Lemma 3.1, p. 577](https://www.numdam.org/article/ASNSP_1992_4_19_4_567_0.pdf#page=12) applies to $C^1$ functions. In the index-zero case the critical level is locally a single simple arc. Only that local conclusion is used here.

Choose a small closed Jordan disk in the interior of $P$ containing that point in its interior, with boundary meeting level $c$ in two regular transverse crossings. Indeed a planar simple arc is locally straightenable at an interior point by the Jordan–Schoenflies theorem. Take a disk in straightened coordinates and adjust its two boundary crossings in disjoint regular level charts, using the implicit function theorem away from the critical point. The rest of the boundary stays a positive distance in value from $c$ after excluding short open crossing segments. On those segments $V$ can be taken strictly monotone. Consequently the boundary portion $V\le c+\delta$ is a single connected arc for every sufficiently small $\delta\ge0$.

Replace the part of a near-optimal path from first to last contact with this disk by an arc of that boundary sublevel, taking $\delta=e^2$. If the path misses the disk, keep it unchanged. The resulting paths avoid the disk interior without increasing the bound. Apply the preceding deformation with $Q$ the complement of that interior in $P$. Every remaining critical point at level $c$ has negative $J$, contradicting $c'(z)>0$. This proves the multiplicity assertion. The same argument with finitely many disjoint disks shows that if the positive root set is finite, some positive root has nonzero gradient index. Since the positive group has total index zero, both index signs then occur.

## 6. A reflected secant obstruction

Write $[k]_{a,b}=(k(b)-k(a))/(b-a)$ for $a\ne b$. For the two different positive roots, $u_1\ne u_2$ and $v_1\ne v_2$. Subtracting the two mixed equations gives
$$
 \big([f]_{s_1,s_2}-[g]_{x_1,x_2}\big)
 \big([g]_{t_1,t_2}-[f]_{r_1,r_2}\big)=4 .                 \tag{3}
$$
There is also a strict inequality exceeding $4$ at the same mean on a pair satisfying only $v=F_z(u)$. Indeed $R(u)=u-G_z(F_z(u))$ has zeros of opposite $J$ signs. It cannot vanish throughout the interval between them by (1) and continuity. Since both endpoint values are zero, some $a<b$ in that interval have $R(a)>R(b)$. Take $u_1=a$, $u_2=b$, $v_i=F_z(u_i)$. Then $v_1\ne v_2$, and the left side of (3) is
$$
              4\,\frac{G_z(F_z(b))-G_z(F_z(a))}{b-a}>4 .
$$
In particular a bound at most $4$ throughout these reflected tests for all small means excludes the assumed outer index-one obstruction. The strict test alone needs only the existence of one root of each sign.

## 7. Scope and remaining problem

Each root gives four genuine graph marks. The equations in (1) make the four residuals agree at a single configuration, while leaving their common value free. The argument ties a negative diagonal witness to a negative member at a mean with two positive members. An additional geometric argument is needed to make a connected set of mixed roots span both signs at positive depth, or otherwise force a zero. The condition on supporting rays and graph arms in the existing paper route and the global C4 problem also remain open.

The one-dimensional integral of $G_z(F_z(u))-u$ generally lacks a justified derivative in $z$ under continuity alone. The two-dimensional action above avoids that derivative. Signed sums of critical values would also need control of the orientation of each summand before any monotonicity inference. Neither shortcut is used here.

## 8. The stronger secant test verified in Lean

The statement `Mixed.square_or_steep` in `SquarePeg/PairedDepthsSecant.lean` starts with two mixed roots at $a<b$ with opposite signs of $J$. It does not assume that the mountain pass has been formalized. Set $P(u)=G_z(F_z(u))$, evaluating $J(u)$ at $v=F_z(u)$. By continuity there is $w$ strictly between the two roots with $J(w)=0$.

If $P(w)=w$, the four marks make a genuine square by `Mixed.square_of_balance`. If $P(w)>w$, then $(P(w)-P(a))/(w-a)>1$. If $P(w)<w$, then $(P(b)-P(w))/(b-w)>1$. The identity `Mixed.secant_identity` converts each slope to one quarter of the reflected product. Consequently, in the absence of a square, **every** such balanced point has product strictly above four to at least one of the original two roots. To certify a square it suffices to control the two secants from just one balanced point. When the two values of $F_z$ coincide the return slope is zero and no secant of $G_z$ is required.

### A test of the proposed upper bound

There is no automatic upper bound of four from the cone and the two opposite signs. Take $z=1$ and $f=g=H$. On $1/5\le u\le2/5$ put
$$
 b(u)=\tfrac12\min(u-1/5,2/5-u),\qquad
 H(1-u)=3/10+b(u),\qquad H(1+u)=2u-3/10+b(u).
$$
Join the remaining gaps linearly through $(0,0)$ and extend constantly past $7/5$, with zero values on negative arguments. Every positive knot satisfies $0<H(y)<y$, hence so do all intervening positive points. Both $F_1(u)$ and $G_1(u)$ equal $u+b(u)$. The two endpoints are fixed by the return with opposite balance signs. In the interior the return strictly exceeds $u$. The unique balance is $w=7/25$, where $F_1(w)=8/25$ and $P(w)=9/25$. Indeed $J(u)=2(u+F_1(u)-3/5)$ is strictly increasing there. The product to the left root is eight. This tests only the proposed inference from the cone and opposite roots. The equal profiles have simultaneous records and do not satisfy the index-one obstruction. Nothing here excludes other squares on the graphs.
