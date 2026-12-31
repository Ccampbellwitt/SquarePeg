# Signed rays exclude both angular boundaries

This is the geometric step of [the marked diagonal proof](angle-passage.md). We assume only the [spiral tip limits](pivot-passage.md) and the following angular bounds. Let $V$ run from the tip $P$ to the last angular minimum $M$, and $W$ from $M$ back to $P$, omitting the tip. For any ordered pair $S,T$ on one arm assume
$$
 \theta_T-\theta_S\le L\quad\text{on }V,\qquad
 \theta_S-\theta_T\le L\quad\text{on }W.
$$
All angles are in degrees. Take $L=45$, or more generally $45\le L<90$ with $L<\min(\beta,180-\beta)$ at the proposed exit, where $\beta$ is defined in §2. Let $Q$ be interior, $C-A=i(B-A)$, $Q=B+C-A$, and let the boundary order be $B,X,C,A$, where $X$ is strictly between $A$ and $Q$ on their segment. We use the labels
$$
 W_B=90,\quad W_C=270,\quad
 \operatorname{wind}_Q\ell_{BC}=\operatorname{wind}_Q\ell_{CA}=0 .
$$
Here $W_R$ is the change of argument about $R$ from $Q$ to $A$ through the closed Jordan domain with $R$ deleted. The loop $\ell_{ST}$ closes the positive boundary arc from $S$ to $T$ by the chord from $T$ to $S$.

**Claim.** Neither $w=\theta_A-\theta_Q=-180$ nor $x=\theta_X-\theta_Q=180$ is possible. We use no radial growth or ordering hypothesis. The first exclusion needs only the reading at $C$ and the ray formula. The second also uses the cyclic order and loop windings.

## 1. Signed outward rays in the lifted disk

Use lifted coordinates $(\theta,\log r)$ on the closed Jordan domain with $P$ removed. For a nonzero observer $R$ and an integer $h$, let $p=\theta_R+360h$. Count oriented intersections with the upward ray
$$
 \theta=p,\qquad \log r>\log r_R ,
$$
positive for increasing angle. For the endpoint formula below assume that both endpoint angles differ from $p$ by more than $L$. When $h\ne0$ the ray origin misses the whole lifted domain by uniqueness of its angle lift. For $h=0$ the observer itself must be avoided.

These are signed counts for continuous paths. One can use the change of argument in the lifted plane about the ray origin and a branch cut along the upward ray, taking the sign positive for increasing angle. Equivalently use sufficiently close transverse polygonal approximations of compact lifted paths. The count is invariant under homotopies avoiding the origin and keeping the endpoints off the ray. Under projection the sum over $h$ gives the signed crossing number of the physical ray outward from $R$ in direction $\theta_R$. Indeed, near a crossing the transverse coordinate has the sign of $\sin(\theta-\theta_R)$. One can use a single close polygonal approximation in the lifted plane since only finitely many lifted rays can meet a compact path. Thus the change in physical argument about $R$ is the endpoint difference on the branch $(\theta_R,\theta_R+360)$ plus 360 times this sum. For a loop closed by a chord missing the physical ray the sum gives its winding about $R$.

For $h\ne0$, and also for $h=0$ with a boundary observer, the signed count on a path from $S$ to $T$ is
$$
 \big(\mathbf{1}_{\theta_T>p}-\mathbf{1}_{\theta_S>p}\big) e_h(R),
 \qquad
 e_h(R)=
 \begin{cases}
 1 & h<0,\\
 0 & h>0,\\
 1 & h=0,\ R\in V,\\
 0 & h=0,\ R\in W.
 \end{cases} \tag{1}
$$
The arm choice at $M$ is immaterial since $p=m$ at $h=0$ cannot lie between the endpoints.

To prove (1), the lifted domain is simply connected, and remains so after deleting a boundary observer, by the disk parametrization. An endpoint below $p-L$ can be joined to $M$ below $p$. First move radially, if needed, to a boundary mark at the same angle, then follow its arm to $M$. An endpoint above $p+L$ can similarly be joined toward the tip above $p$. The radial step may be made outward until first boundary contact. Two sufficiently late tails can be joined above $p$ through a small connected punctured tip neighborhood using the disk parametrization and divergence of the angle. These connections prove the zero count for endpoints on the same side.

For endpoints straddling $p$, reverse the path if needed to start below. The same connections reduce the count to that of a full arm traversed from $M$ toward the tip. At $h=0$ choose the arm opposite the boundary observer. At $h\ne0$ either arm works. Move a boundary observer toward the tip on its own arm. For $h\ne0$ an interior observer may first be moved radially to a boundary mark. Throughout this motion $p$ stays above $m$, since initially $p>m+L$ and the arm can reverse by at most $L$. The ray origin misses the reference arm. Any compact part of the motion uses one sufficiently late truncation. For a sufficiently late observer, all reference marks $Z$ with $\theta_Z=\theta_R+360h$ are near the tip and satisfy
$$
 r_Z/r_R=2^{(T_Z-T_R)/360-h},\qquad T_Y=\theta_Y+360\log_2 r_Y .
$$
The limiting phases are 0 on $V$ and 216 on $W$. This puts every such mark above the ray origin for $h<0$ and below it for $h>0$. For $h=0$ the marks lie above it if the observer is on $V$, below it if on $W$. When all lie above, the count is the signed crossing of the full vertical line, namely one by endpoint signs. This proves (1).

We will also need the full-arm counts at $h=0$ for the **interior** observer $Q$. Traversed from $M$ toward the tip, the count is one on $W$ and zero on $V$. Move $Q$ within the open interior to a sufficiently small point in the phase-108 sector, which is inside by the tip sector argument. The moving ray always has angle above $m$ and origin off both boundary arms. At the final point all $W$ crossings have larger radius and all $V$ crossings smaller radius by the same phase comparison. We use these counts directly, since deleting an interior observer need not leave a simply connected domain.

If an arc used to compute a winding about $Q$ passes through $P$, truncate its two ends near $P$ and join them inside a sufficiently small punctured tip neighborhood. This preserves the winding and adds no crossings of the physical outward ray from $Q$, since all replaced points and the connecting path have radius less than $r_Q$. The resulting compact lifted path may be used in (1) for $h\ne0$.

## 2. The observer counts

Subtract $\theta_Q$ from the angle coordinates and divide positions by $Q$. Thus $Q=1$ has angle zero. The phase comparisons use only differences, unchanged by this normalization. At $w=-180$ the mark $A$ lies on the negative real axis. At $x=180$ the same conclusion holds because $X\in(A,Q)$ lies on that axis. Write $A=-t$ with $t>0$. Then
$$
 B=\tfrac12(1-t-i(1+t)),\qquad C=\tfrac12(1-t+i(1+t)).
$$
Since $|1-t|<1+t$, there are $45<\beta<135$ and integers $i,j,k$ with
$$
 b=\theta_B=-\beta+360i,\qquad c=\theta_C=\beta+360j,\qquad
 a=\theta_A=180+360k .
$$
In particular all lifted cuts of $B,C$ differ from the endpoint angles $0,a$ by **strictly more** than $L$, even with the weak reversal bounds.

At observer $C$ the arguments of $Q-C,A-C$ in the branch $(\beta,\beta+360)$ are $315,225$. The required change $270$ therefore needs one positive net crossing. At $k=-1$ there is no ray of $C$ between $-180$ and zero. This contradicts (1) and excludes the lower boundary. More generally all contributions would be nonpositive when $k<0$.

It remains to consider $x=180$ and $k\ge0$. At $B$ the arguments of $Q-B,A-B$ in the branch $(-\beta,360-\beta)$ are $45,135$. The required change $90$ needs zero net crossings. Formula (1) applied to the rays between $0$ and $a$ now gives
$$
 \sum_{n=1}^k e_{n-i}(B)=0,\qquad
 \sum_{n=0}^k e_{n-j}(C)=1. \tag{2}
$$
Each term is zero or one. The second equation implies $j\ge0$ and $c>L$. When $j=0$, $C$ is outgoing. For $k\ge1$, the first two terms of the second sum exclude $j\ge2$, and the first term of the first sum forces $i\le0$ or $i=1$ with $B$ incoming.

## 3. Two winding bounds at the prediction

If $b<-L$ and $c>L$, then $\operatorname{wind}_Q\ell_{BC}\ge1$. Indeed, the positive arc from $B$ to $C$ contains all crossings of the incoming arm at angle zero. If it starts on the incoming arm, the portion before $B$ is below zero by the reversal bound. If it ends on that arm, the portion after $C$ is above zero. Any outgoing portions run from $B$ to $M$ below zero or from $P$ to $C$ above zero. When both endpoints are on one arm, the reversal bound forces their order on that arm. Thus the $h=0$ count is one by §1. Every shifted count is nonnegative by (1), since $b<0<c$ and both endpoint gaps from every shifted cut exceed $L$. The closing chord misses the physical outward ray, having real part $(1-t)/2<1$. This proves the bound. It contradicts the seed label. Consequently $i\ge1$ and $b>180+L$.

We will also use the following case at $k=0$. If $C$ is outgoing with $L<c<180-L$ and $A$ incoming at 180, the arc $C\to A$ through $M$ includes all crossings at zero of both arms. Its signed count there is one, from the difference of the two full-arm counts. Both endpoints lie strictly on the same side of each other cut with more than $L$ clearance. Formula (1) gives zero for every such count. The chord $A\to C$ has real part less than one throughout. Hence $\operatorname{wind}_Q\ell_{CA}=1$, also forbidden.

## 4. Order leaves no case

Use a linear parameter increasing from $P$ back to $P$ and assign $M$ to $V$ if needed. All four marks differ from $P$ at the observer boundary. The four possible linear orders are rotations of $A,B,X,C$.

**Higher turns, $k\ge1$.** By (2) and §3, $i=1$ with $B$ incoming. Also $a\ge540$, $180+L<b<360-L$, and $c<540-L$. If $B<X$, the incoming angle drops from $b>180+L$ to $180$, impossible. The only remaining rotation is $X<C<A<B$. If $A$ is outgoing, the angle rises from $c$ to $a$ by more than $L$ on departure. If $A$ is incoming, it drops from $a$ to $b$ by more than $L$ on arrival. Both are excluded.

**Same turn, $k=0$.** Here $a=x=180$. Either $A<B<X$ or $X<C<A$. In the first case $b>180+L$ contradicts the bound on $A\to B$ if $B$ is outgoing or on $B\to X$ if it is incoming. In the second case $c\le180+L$ by the same two-arm argument, so $j=0$, $L<c<180-L$ and $C$ is outgoing by (2). Then $A$ must be incoming since $a-c>L$. This is exactly the forbidden second winding in §3.

This finishes the paper proof. In [AnglePassage.lean](../SquarePeg/AnglePassage.lean), the inputs to the formal contradiction are the fold inequalities, lifted angle data, order, sums (2) and the two winding bounds. The signed-ray topology supplying these inputs is a separate argument.
