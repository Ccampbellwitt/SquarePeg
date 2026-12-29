# Chains of genuine contacts at two acute supports

This paper argument uses the localized degree and compactness proved in [Exact right triangles](acute-triples.md), §§1–4. It gives a conditional square theorem for common-direction cusps in §5. Both arms may fold arbitrarily often. The general cusp problem remains open.

## 1. One chain on each arm

Let $E,D$ be two different points of a Jordan curve $\Gamma$. At each assume a closed angle of aperture strictly below $\pi/2$ contains the curve. Write $\Omega$ for its bounded domain. Assume towards contradiction that there is no square of positive side. As in the companion note, $T$ runs from $E$ to $D$ in positive orientation and $J$ is the other arc. The original labels of both arms run from $E$ to $D$.

Choose either arm $A$ and denote the other by $C$. The odd word for $A$ in the companion note gives a sign $\sigma$ and two genuine contacts $X,Y$ on $A$, with $Y$ the right vertex. The other genuine contact $Z$ lies on $C$. Our convention after naming the two acute vertices is
$$
 X=Y+\sigma i(Z-Y),\qquad W=X+Z-Y\in\Omega.
$$
Here $\sigma=+1$ for words $a,d$ and $-1$ for words $b,c$. Choose the odd order class. Reverse the labels of $A$ if necessary so that $X$ always precedes $Y$. Call the initial end in these directed labels the **source**. No geometric reflection is taken, and $\sigma$ is unchanged. Keep the labels of $C$ increasing from that same end for this construction. Each arm has its own choice of source when used as $A$.

There is a bi-infinite sequence of labels $0<p_j<p_{j+1}<1$, $0<q_j<1$ for $j\in\mathbb Z$. Write
$$
 A_j=A(p_j),\qquad v_j=A_j-A_{j-1},\qquad
 Z_j=C(q_j)=A_j+\sigma i v_j,\qquad W_j=A_{j-1}+\sigma i v_j\in\Omega. \tag{1}
$$
Thus each step has $X=A_{j-1},Y=A_j,Z=Z_j,W=W_j$. Each square has four distinct vertices since $v_j\ne0$. All the $A_j$ are distinct. No claim of distinctness among different $Z_j$ is needed. Every $p_j$ can be prescribed arbitrarily in $(0,1)$, as can any single $q_j$.

Indeed each role separately covers its open arc by the odd degree. Start at the prescribed mark and extend at either free end using the two roles on $A$. The labels $p_j$ tend to zero and one at the two ends of the chain. Otherwise consecutive labels would have an equal interior limit, impossible by compactness over interior labels and strict order. The same limits hold for $q_j$ by the localization at the acute ends. This argument alone suffices for the cusp theorem below.

## 2. Simultaneous continuation of entire chains

One can make these choices on **one connected set of bi-infinite chains** for $A$, in the product topology. On that set each individual coordinate covers $(0,1)$. For each compact subinterval in a prescribed coordinate and each finite block of indices, one compact connected subfamily covers the interval with positive minima of every side length and every distance of $W_j$ to the boundary in the block.

First fix the labels $p_{-N},\ldots,p_N$ as variables and use all $2N$ edges between them. Freeze $p_0=t$ in a compact subinterval of $(0,1)$. Each edge has two real equations from (1) and two new scalar unknowns, the next $p$ away from index zero and its $q$. At each edge replace its input label $p$ closer to zero in **index** by $(1-\lambda)p+\lambda t$, for $0\le\lambda\le1$. Use this input in the equations, strict order and missing-corner test for that edge. In the negative half the input is the later mark. Do not impose any extra order between the unmodified variables during the homotopy.

All roots stay in a compact subset of the allowed open region in variables and homotopy parameter, relative to the compact parameter ranges. This follows by induction away from index zero. An input in a compact subinterval keeps its two outputs in compact subintervals and keeps the strict inequalities away from equality by the single-edge compactness in §1 of the companion note. At $\lambda=1$ the blocks are independent. Each has odd degree by the single-edge result with either of its repeated marks fixed. Changing label directions, exchanging acute names and permuting variables do not affect parity. Excision, homotopy invariance and the product rule now give odd degree at $\lambda=0$.

Apply the compact continuation argument in §4 of the companion note with the central coordinate $p_0$ on the exhausting intervals $I_j=[2^{-j-2},1-2^{-j-2}]$, $j\ge1$. For each $N$ obtain a compact connected crossing over $I_N$ for this finite block and successively trim to nested connected crossings over $I_{N-1},\ldots,I_1$. Fill unused coordinates by $1/2$ in the compact metrizable product of copies of $[0,1]$. A diagonal subsequence in its compact hyperspace gives nested compact connected limits for each fixed $I_j$. Every fixed finite block of coordinates in a limit is genuine by the same inductive compactness, now at $\lambda=0$. Thus the union consists of bi-infinite chains, is connected, and projects onto $(0,1)$ in $p_0$. As $p_0$ tends to either end, every fixed coordinate tends to the same end, by finitely many applications of localization. Connectedness gives the claimed coverage for each coordinate. A sufficiently large compact member of the nested family suffices for any one prescribed interval and finite block. No continuous selector of chains is asserted.

## 3. A signed identity and total variation

For consecutive edges put $\Delta v_j=v_j-v_{j-1}$. Then
$$
 W_j-Z_{j-1}=\sigma i\Delta v_j,\qquad
 Z_j-Z_{j-1}=v_j+\sigma i\Delta v_j.
$$
In particular $\Delta v_j\ne0$ because $W_j$ is interior and $Z_{j-1}$ is a boundary point. Taking the oriented determinant gives
$$
 2\sigma\det(Z_j-Z_{j-1},W_j-Z_{j-1})
   = |v_j|^2-|v_{j-1}|^2+|\Delta v_j|^2.                  \tag{2}
$$
At every weak record of side length from the source, this determinant has strict sign $\sigma$. In particular $Z_j\ne Z_{j-1}$ at a record. Such records occur arbitrarily near the source, because the positive lengths tend to zero there. For any finite block the signed sum on the left equals the change of squared side plus the sum of squared differences. On a two-sided exhaustion it therefore converges to $\sum_j|\Delta v_j|^2\in(0,+\infty]$. The signed sum is understood through consecutive intervals with both endpoints tending to the respective ends.

There is also the exact variation identity
$$
 \sum_j |W_j-Z_{j-1}|=\sum_j |v_j-v_{j-1}|
 \ \ge\ 2\max_j |v_j|.
$$
The inequality follows by going from zero to a longest vector and back in the two limits. Equality in the identity holds also for infinite sums. Formula (2) places the interior point on a specified side of an oriented chord. For a folded arm neither the ordering of the $q_j$ nor an interior side for every such chord follows from Jordan separation.

The positive part of the signed determinant has **infinite relative sum** on every source tail. More precisely,
$$
 \sum_{j\le N}\frac{[\sigma\det(Z_j-Z_{j-1},W_j-Z_{j-1})]_+}{|v_j|^2}
 =+\infty.                                               \tag{3}
$$
Here $[s]_+=\max(s,0)$. Twice each summand bounds $[1-|v_{j-1}|^2/|v_j|^2]_+$ from above by (2). If the sum were finite, these positive parts would tend to zero and their complements would have positive infinite product. The product of the actual ratios from $j=m$ to $N$ dominates that product but is $|v_{m-1}|^2/|v_N|^2\to0$. This proves (3) without a tangent or rectifiability assumption.

## 4. What a common limiting direction forces

Suppose both incident arms at the source have a common limiting unit secant $e$ measured from the source. Use coordinates $(t,y)$ from this point with depth axis $e$ and either perpendicular transverse unit vector $n$. Thus $t>0$ near the source off the tip, and $y=o(t)$ uniformly on the boundary there. The same bound holds on the nearby closed domain. Indeed the closed domain is in the original supporting angle. For each smaller cone about $e$, a sufficiently small punctured disk outside the cone avoids the boundary and connects to the exterior beyond the support. A small fixed disk may be chosen with depth bounded away from zero on the part of its rim in the closed domain.

In any noncollapsed square of the chain tending to this end, all four depths are asymptotically equal and the ratio of side to depth tends to zero at every vertex. In fact if the greatest depth is $L$, the transverse coordinates are $o(L)$ and the two components of any side are, up to signs, transverse differences on adjacent sides. Thus the side is $o(L)$, which proves the depth assertion. The argument applies also at a terminal cusp and uniformly to all the words in the companion note by compact localization.

For example set $d_D=\max |y|$ on the local boundary with $D/2\le t\le3D$. Every chain rising from the tip across $[D,2D]$ has at least $D/(2d_D)$ consecutive edges in this enlarged band for all sufficiently small $D$. Stop at the first depth at least $2D$ and start at the last depth at most $D$ before that stop. All vertices of the edges traversed lie in the enlarged band by the preceding estimate. Each depth increment is at most $2d_D$ since it is a transverse difference of genuine contacts. A zero $d_D$ makes passage impossible. The bound tends to infinity even with arbitrary backtracking.

Write $t_j=t(A_j)$ and $h_j=t_j-t_{j-1}$. There are positive $h_j$ arbitrarily far down the source tail since $t_j>0$ and $t_j\to0$ there. As $h_j/t_j\to0$, there are arbitrarily early positive records of $h_j/t_j$ among indices up through $j$. At each such record
$$
 h_j-h_{j-1}\ \ge\ h_j-h_j\,t_{j-1}/t_j
    =h_j^2/t_j.                                         \tag{4}
$$
By (1) the component of $W_j-Z_{j-1}$ along $\sigma i e$ is exactly $h_j-h_{j-1}$. Its depth component has absolute value
$$
 |y(A_j)-2y(A_{j-1})+y(A_{j-2})|.                        \tag{5}
$$
Thus one transverse displacement must be at least quadratic in the forward step divided by the depth. Its depth offset is bounded by the transverse oscillation of the three consecutive marks, counted twice.

There is a stronger relative variation statement for this component. Set $H_j=\max_{k\le j}h_k>0$ on a source tail. At each jump of $H$ one has $h_j=H_j$ and $h_j-h_{j-1}\ge H_j-H_{j-1}$. Consequently
$$
 \sum_{\substack{j\le N\\H_j>H_{j-1}}}
   \frac{(W_j-Z_{j-1})\cdot(\sigma i e)}{h_j}=+\infty.
$$
The same product argument as for (3) applies to $H_{j-1}/H_j$. These records of $h_j$ need not be the records in (4).

## 5. A square criterion allowing folds on both arms

**Theorem.** At each of two acute supports as in §1, suppose both incident arms have a common limiting direction. Use the local coordinates of §4 separately at each tip. Name one local arm $A$ and the other $C$, choosing the transverse sign so that $C$ has the larger transverse coordinate as specified below. The choices may differ at the two tips.

For each sufficiently small $t>0$ set
$$
 d(t)=\max\{|y|:\text{local boundary at depths in }[t/2,2t]\},
 \qquad I(t)=[t-6d(t),t+6d(t)].
$$
Here $d(t)=o(t)$, so the window lies inside $[t/2,2t]$. In all the following extrema restrict both arms to depths in $I(t)$. These are nonempty compact pieces after truncating the local arcs in a fixed disk. Define
$$
 G=\min_C y-\max_A y,\qquad K=\operatorname{osc}_A y,\qquad R=\operatorname{osc}_C y,
$$
and define the more local variation
$$
 M=\max\{|y(P)-y(Q)|: P,Q\in C,\quad |t(P)-t(Q)|\le 2K\}.
$$
The maxima include points on different folds at the same depth. Suppose for all sufficiently small $t$ at each end that
$$
 G>0,\qquad M\le G^2/t.                                 \tag{6}
$$
If the role of $C$ switches between the two tips, require additionally $R<G$ at each tip for all sufficiently small $t$. Then the curve has an inscribed square of positive side.

**An interior bound.** For a near interior point of depth $s\in I(t)$, its transverse coordinate is strictly below $\max_C y$ in this window. Move in the increasing transverse direction at fixed depth to the boundary. The ray leaves the domain before meeting the rim of the fixed disk by §4, and all local boundary points at that depth have transverse coordinate at most $\max_C y$.

**Which chain starts here?** First suppose that the same global arm $C$ is used at both tips. Take the chain on the other arm and work at its source. In the remaining case we show that both chains have the same source, so again there is a chain on the local arm $A$ starting at one of the tips.

To prove this, a word with both acute contacts on $C$ and right vertex on $A$ cannot be odd. Otherwise take its roots with right vertex tending to this tip and let $t$ be that vertex's depth. By §4 all four depths lie in $[t/2,2t]$ eventually. Each depth difference across an edge is at most $2d(t)$, using the perpendicular genuine neighbor for the two sides from the right vertex. Hence all four depths lie in $I(t)$. The missing vertex $W$ has
$$
 y(W)=y(X)+y(Z)-y(Y)\ge \min_C y+G>\max_C y,
$$
contradicting the interior bound. When $C$ switches, this excludes oddness of both words $e,f$ from §3 of the companion note. Equations (1)–(2) there now give opposite signs for the two repeated-arm chains, either $a,c$ or $b,d$.

For clarity consider these two chains near just one endpoint. Choose the transverse axis $n$ toward $C$ as in (6). For a chain with repeated arm $A$, write $\sigma i e=\eta n$ with $\eta\in\{-1,1\}$. Equation (1) gives $y(Z_j)-y(A_j)=\eta h_j>0$ near this end, using the separated window at $t_j$. For the chain with repeated arm $C$ the sign of the rotation reverses and the transverse difference is negative, so its depth increments have the **same sign** as those of the first chain. Each chain converges to this tip at one of its two ends. Eventual positive increments there are possible only at a source and eventual negative ones only at a terminal end. Their sources therefore agree. This reasoning uses neither a graph nor a chosen orientation of the transverse axis relative to the original traversal.

**The contradiction.** Work at a source with repeated arm $A$. Take an arbitrarily early positive record in (4), set $t=t_j$, and apply (6). All vertices in the two consecutive squares lie in $[t/2,2t]$ by §4. Each square has both depth increments along its sides bounded in absolute value by $2d(t)$ by the adjoining genuine sides. Each vertex of these two squares is reached from $A_j$ in at most three edges. Hence all lie in $I(t)$. Since $h_j>0$ and $Z_j$ is on $C$, one has $\sigma i e=n$ and $h_j\ge G$. Thus
$$
 y(W_j)-y(Z_{j-1})=h_j-h_{j-1}\ge h_j^2/t\ge G^2/t.
$$
The depth difference between $W_j$ and $Z_{j-1}$ is at most $2K$ by (5). Move from $W_j$ in the positive transverse direction to a boundary point $P$ of that same depth. Since $y(P)>y(W_j)>y(Z_{j-1})$, the separation in (6) puts $P$ on $C$. The pair $P,Z_{j-1}$ gives $M>G^2/t$, a contradiction.

## 6. Examples of the hypotheses

**One arm in a narrow band.** Suppose at each tip $A$ satisfies $y\le-w(t)$ and $C$ satisfies $|y|\le\varepsilon(t)$, still with the common limiting direction. Here $w(t)>0$. Put $w_*=\inf_{t/2\le s\le2t}w(s)>0$ and $\varepsilon^*=\sup_{t/2\le s\le2t}\varepsilon(s)$. It suffices that $\varepsilon^*=o(w_*^2/t)$. Indeed $G\ge w_*-\varepsilon^*$ and $M\le R\le2\varepsilon^*$. No bound on the oscillation of $A$ relative to $w_*$ is required.

**Both arms in curved bands.** Fix $p>1$ and $a,b>0$ at a given tip. Allow arbitrary embedded arms satisfying
$$
 y=-a t^p+o(t^p)\quad\text{on } A,\qquad
 y=b t^p+o(t^{2p-1})\quad\text{on } C.
$$
The error bounds are uniform over all visits to a depth. Here $d(t)=O(t^p)$ and $G\sim(a+b)t^p$. On $I(t)$ the function $s^p$ has oscillation $O(t^{2p-1})$ by the mean value theorem. Thus $R=O(t^{2p-1})$, $K=o(t^p)$, and
$$
 M\le O(t^{p-1})\,2K+o(t^{2p-1})=o(t^{2p-1}).
$$
So (6) and $R<G$ hold, independently of which arm has the smaller error at the other tip. For example both arms can have arbitrarily many returns in depth within these bands.

The estimates (2)–(5) survive without the local separation or variation conditions. The direct step from (4) to a contradiction uses (6). The common limiting direction by itself only gives $d(t)=o(t)$, which supplies no bound of the required order for $M$.

## 7. A test that permits exceptional scales

Keep the common direction and $G>0$ at each end, and keep $R<G$ if the roles switch. Replace the pointwise bound on $M$ in (6) by the following test at each end. Take $p\ge1$ with $d(t)=O(t^p)$, so $p=1$ is always available. On dyadic intervals put
$$
 D_k=(2^{-k-1},2^{-k}],\qquad
 c_k=\sup_{t\in D_k}\frac{t M(t)}{G(t)^2},\qquad
 b_k=\sup_{t\in D_k}\frac{d(t)}t.
$$
Choose $k_0$ sufficiently large. It suffices that $c_k$ be finite for $k\ge k_0$ and
$$
 c_k b_k\longrightarrow0,\qquad
 \liminf_{L\to\infty}\frac1L\sum_{k=k_0}^L c_k <p.         \tag{7}
$$
In particular the first limit is automatic for bounded $c_k$. The threshold in the average is strict, whereas the original pointwise test in (6) allows equality.

To prove this, choose the source with repeated arm $A$ exactly as in §5. On its entire sufficiently early tail one has $\sigma i e=n$ and $h_j\ge G(t_j)>0$ by the sign and convergence argument there. Also $h_j\le2d(t_j)$. For every sufficiently early $j$,
$$
 h_j-h_{j-1}\le M(t_j).
$$
Indeed, when the left side is positive the same vertical contact at $W_j$ as in §5 lies above $Z_{j-1}$ and hence on $C$. Its depth offset is bounded by (5). If the left side is nonpositive, the inequality holds automatically.

Let $\theta_j=h_j/t_j$. For $t_j\in D_k$ we get
$$
 \frac{h_{j-1}}{h_j}\ge 1-c_k\theta_j,\qquad
 0<\theta_j\le 2 b_k.
$$
For sufficiently large $k$ the right side of the first inequality is positive. Using $-\log(1-u)\le u/(1-u)$ and $\theta_j\le\log(t_j/t_{j-1})$ gives
$$
 \log(h_j/h_{j-1})\le
 \frac{c_k}{1-2 c_k b_k}\log(t_j/t_{j-1}).               \tag{8}
$$

Stop the chain at a fixed sufficiently early index $N$ and, for large $L$, start at the first $m$ on this tail with $t_m\ge2^{-L}$. Then $t_{m-1}<2^{-L}$, so
$$
 \log(h_N/h_{m-1})\ge p L\log 2-O(1).
$$
Sum (8) from $m$ through $N$. Within each visited $D_k$ the indices form a single block by monotonicity. Its total logarithmic depth increment is at most $\log 2-\log(1-2b_k)$, since the depth just before the block is greater than $2^{-k-1}(1-2b_k)$. All the visited intervals have $k\le L$. Hence
$$
 p L\log 2-O(1)\le \sum_{k=k_0}^L c_k\big(\log 2+o_k(1)\big)
$$
after increasing $k_0$ and choosing $N$ accordingly. The error factors tend uniformly to zero on tails because $b_k\to0$ and $c_k b_k\to0$. Bounding each by any fixed positive tolerance after a finite prefix and then letting the tolerance tend to zero contradicts (7).
