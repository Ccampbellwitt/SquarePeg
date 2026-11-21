# Square Peg Research — Rounds 279–281

**Scope and status:** We prove two conditional/general lemmas and a full, special-curve result about the origin of the double spiral. These results do **not** prove the unrestricted Square Peg Conjecture or a local singular parity index. The numerical table concerns an incomplete catalogue of previously interval-Newton-certified isolated solutions; it is not an enumeration of every square.

## 1. The smooth cap-surgery parity law

Let \(C_0,C_1\) be **transverse smooth Jordan curves** for which the known cyclically reduced mod-2 square count is one, and suppose that they agree outside an open disk \(U\) (and have the same circular ordering of the common boundary pieces). Write \(N_{\rm out}\) for the number of distinct type-I squares having all four corners outside \(U\), and \(N_{\rm touch}^{(j)}\) for the number of type-I squares on \(C_j\) having at least one corner in \(U\). The exterior square sets coincide. Since each entire curve has odd square count,

\[
N_{\rm out}+N_{\rm touch}^{(j)}\equiv1\pmod2,
\qquad
N_{\rm touch}^{(0)}\equiv N_{\rm touch}^{(1)}\pmod2.
\]

The condition of a *transverse smooth Jordan curve with the applicable odd count* matters: a nongeneric curve may have a positive-dimensional set of inscribed squares. This parity law does not assert that local squares arrive as literal pairs, or that the parity stays constant if \(U\) is changed.

Published basis: Cantarella–Denne–McCleary, *Configuration Spaces, Multijet Transversality, and the Square-Peg Problem*, Illinois J. Math. 66 (2022), arXiv:2103.07506, Section 4.

## 2. No square on the explicit double spiral has a vertex at its singular origin

Let \(e\) denote Euler's number, \(r(t)=1/\log(e+t)\), \(q(t)=[r(t)+r(t+2\pi)]/2\) for \(t\ge0\). Define outer strand \(A(t)=r(t)e^{it}\) and inner strand \(B(t)=q(t)e^{it}\). Complete these strands into a Jordan curve by running \(A\) inward to the origin, back out along \(B\), and joining the endpoints with the radial segment \([q(0),1]\) on the positive real axis.

**Claim.** No nondegenerate square inscribed in this complete Jordan curve has the origin as a vertex.

**Proof.** Such a square has two other *adjacent* vertices \(v,w\) with equal nonzero modulus and perpendicular arguments, and a fourth vertex \(v+w\). Because \(r\) and \(q\) are strictly decreasing, \(v,w\) cannot be on the same spiral strand. A vertex on the radial outer connector must have modulus at least \(q(0)\). Any spiral vertex perpendicular to that connector would have angle \(\pi/2\) or \(3\pi/2\) and hence radius at most \(r(\pi/2)<q(0)\). Thus this case is impossible.

It remains to take \(v=A(t)\), \(w=B(u)\), \(u,t\ge0\). Equal radii mean \(r(t)=q(u)\). Since \(r\) is decreasing and strictly convex,

\[
r(u)>q(u)>r(u+\pi)>r(u+2\pi).
\]

There is exactly one \(t=\tau(u)\in(u,u+\pi)\) at the same radius as \(B(u)\). Equal-radius vectors are perpendicular only if \(\tau(u)-u=\pi/2\), i.e.

\[
r(u+\pi/2)=\tfrac12\bigl(r(u)+r(u+2\pi)\bigr).
\tag{1}
\]

Set \(g(t)=-r'(t)=1/[(e+t)\log(e+t)^2]>0\). Equation (1) is equivalent to

\[
L(u):=\int_0^{\pi/2}g(u+t)\,dt
=\int_{\pi/2}^{2\pi}g(u+t)\,dt=:R(u).
\tag{2}
\]

The function \(g\) is strictly log-convex:

\[
\frac{d^2}{dt^2}\log g(t)
=\frac{1}{(e+t)^2}\left(1+\frac{2}{\log(e+t)}+\frac{2}{\log^2(e+t)}\right)>0.
\]

For \(h>0\), the ratio \(g(u+h+t)/g(u+t)\) is strictly increasing as a function of \(t\). Thus its weighted average over \([0,\pi/2]\) is smaller than its weighted average over \([\pi/2,2\pi]\). It follows that \(L(u)/R(u)\) is strictly decreasing in \(u\). Moreover, \(L(0)>R(0)\), whereas \(L(u)/R(u)\to1/3\) as \(u\to\infty\). Hence (2) has a *unique* solution \(u_*\).

Interval arithmetic (45-decimal-place interval precision) verifies

\[
\begin{aligned}
q(0.8)-r(0.8+\pi/2)&>0.00192823969,\\
q(1)-r(1+\pi/2)&<-0.00250356053.
\end{aligned}
\]

Therefore \(0.8<u_*<1\). At this parameter the perpendicular pair is

\[
w=q(u_*)e^{iu_*},\qquad v=iw.
\]

Its fourth candidate vertex is \(v+w=(1+i)q(u_*)e^{iu_*}\) of radius \(\sqrt2q(u_*)\) at angle \(\phi=u_*+\pi/4\), where \(\phi\in(0.8+\pi/4,1+\pi/4)\). The *greatest* radius reached by the full Jordan curve along this ray is \(r(\phi)\): this is the first traversal of the outer strand, whereas inner and later-turn radii are smaller. By monotonicity,

\[
\sqrt2 q(u_*)>\sqrt2 q(1)
>r(0.8+\pi/4)>r(\phi).
\]

The middle strict inequality has interval-certified margin greater than \(0.16032854394\). So the fourth candidate vertex lies **outside** the Jordan curve, making the necessary square impossible. This excludes every origin-vertex square. QED.

Numerically the unique perpendicular pair has \(u_*=0.88032544926766\), \(\tau(u_*)=2.45112177606256\). The fourth candidate has modulus \(0.86087795253206\), while the outermost boundary radius along its ray is only \(0.67660702031212\), for a radial miss of about \(0.18427093221994\).

## 3. Uniformly shrinking size for every cap-affected square

**Proposition.** Let \(C\) be any compact Jordan curve with a marked boundary point \(p\) that is **not a vertex of any nondegenerate inscribed square**. Suppose \(C_n\) are Jordan curves converging to \(C\) in Hausdorff distance, and \(U_n\) are disks centered at \(p\) with radii tending to zero. Then

\[
\sup\{s(Q):Q\text{ is a square on }C_n\text{ with a vertex in }U_n\}\longrightarrow0
\]

if the sets of squares are nonempty (take the supremum as zero for an empty set).

**Proof.** Otherwise there are squares \(Q_{n_j}\), each touching \(U_{n_j}\), with side lengths at least some \(\epsilon>0\). The four vertices stay in a uniformly bounded set. Extract a convergent subsequence. Hausdorff convergence puts all limiting vertices on \(C\); the touching vertex tends to \(p\); the side length stays \(\ge\epsilon\), so the limit is a nondegenerate square with a vertex at \(p\), contradiction. QED.

For the explicit double spiral, the preceding theorem proves that **all cap-affected squares approach zero size uniformly as the caps shrink**. Combine this with the relative surgery parity law: successive generic smooth caps can change only an *even* total number of type-I squares, and all configurations affected by increasingly small caps become microscopic. This still does not show that the local mod-2 parity is zero; it may be consistently odd and may have a nontrivial cutoff flux.

## 4. Incomplete catalogue experiment (not a full local parity count)

The companion script reads the earlier 79 interval-Newton-certified `AABB` roots plus six distinct `AAAB` and `ABBB` roots. It checks the predicates “all four corners have radius below \(R\)” and “square side at least \(\varepsilon\).” Duplicate `AABB` samples are removed. Counts:

| R | epsilon | AAAB | AABB | ABBB | Total | Catalogue parity |
|---:|---:|---:|---:|---:|---:|---:|
| 0.50 | 0.25 | 3 | 31 | 3 | 37 | odd |
| 0.50 | 0.30 | 3 | 10 | 3 | 16 | even |
| 0.30 | 0.25 | 0 | 29 | 1 | 30 | even |
| 0.30 | 0.30 | 0 | 8 | 1 | 9 | odd |

The variation of *catalogue parity* with the cutoff illustrates why a selected branch is not a legitimate local index. There are unenumerated squares at all three strand distributions; none of these numbers establishes the parity of the entire cutoff region.

## 5. Research direction

The correct next object is a **relative mod-2 cobordism with two boundary types**: squares crossing the spatial cap boundary and squares crossing the positive side-length cutoff. For the double spiral, the cap-surgery law constrains their combined flux, and the origin-vertex exclusion shows that cap-induced events occur only at shrinking side lengths. To prove a true singularity index one must also show that the flux through the scale boundary stabilizes or cancels. Neither the current proof nor the finite root catalogue does so.

## 6. Stronger corollary: exact stabilization above every fixed square-size cutoff

Under the hypotheses of Section 3, assume in addition that \(C_n\) and \(C\) are **identical outside** the shrinking disks \(U_n\). Fix \(\varepsilon>0\). Then, for all sufficiently large \(n\), the **sets of geometrically distinct inscribed squares of side at least \(\varepsilon\)** on \(C_n\) and on \(C\) are exactly equal.

**Proof.** The set of squares with side at least \(\varepsilon\) on the compact curve \(C\) is compact. Because no such square has a vertex at \(p\), there exists \(\delta>0\) such that every vertex of every such square lies outside \(B(p,\delta)\). The same assertion, with \(\delta/2\), holds for all sufficiently large \(C_n\): otherwise an offending sequence of macroscopic squares would subconverge to a square on \(C\) with a vertex within \(\delta/2\) of \(p\), contrary to the definition of \(\delta\). Since \(U_n\subset B(p,\delta/2)\) eventually, all large squares of either curve use only the **identical exterior portions** of the boundaries. Thus the two sets coincide exactly. QED.

This says that tip surgery on the explicit double spiral cannot merely change the parity of *large* squares: once the cap is sufficiently deep, it cannot change **any large square at all**. All changes between deeper caps are confined to shrinking square sizes. The conclusion requires the extra no-origin-vertex-square property, which we proved for this spiral; it is not true for arbitrary curves and arbitrary singularities.