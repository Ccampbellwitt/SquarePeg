# A common centered rectangle for all truncated direction sweeps

December 28, 2026. Paper argument using `RayPatch.crossing` and `DefectSector.free_of_sector`. The simultaneous choice of an anchor below is a topological strengthening of the individual crossings. It still allows different centered rectangles at the starts of the individual crossings. The unrestricted conjecture remains open.

## Setting

Fix a chart satisfying `ChartData` and assume the image has no square. Choose $0<\eta<1/4$, and take any sufficiently small positive spacing $\beta<1$ covered by [RayPatch.crossing](../../SquarePeg/RayPatch.lean). That theorem uses a spacing threshold independent of the continuous displacement field. Let $X$ consist of the tuples in short order in the prescribed slots satisfying
$$
 U=D-A,\quad V=C-B,\quad |U|=|V|,\quad U\cdot V\le0 .
$$
Write $w=C-A$ and $F=B+C-A-D$. The short-arc estimates give $w\ne0$ on $X$. The space $X$ is compact as the intersection of the short locus with the compact slot set and the closed diagonal tests.

Fix $c<1$. Let $D_0$ be any nonempty closed subset of the unit circle satisfying
$$
               \Re v\le c|\Im v|\qquad (v\in D_0).
$$
Use the compact sets
$$
 Z=\{q\in X:F=0\},\qquad
 K=Z\cup\{q\in X:F\ne0,\ (F/w)/|F/w|\in D_0\}.
$$
Compactness of $K$ follows by considering limits separately where $F=0$ and where $F\ne0$. On $K$, [free_of_sector](../../SquarePeg/DefectSweep.lean) excludes consecutive coincidences. Positive spacing and cyclic order then give four distinct vertices. In particular $Z$ consists of centered rectangles with $U\cdot V<0$, since equality would give a square. There is a strictly positive minimum of the six pairwise distances over $K$ whenever $K$ is nonempty.

Define the dimensionless continuous function
$$
 d=-U\cdot V,\qquad
 \rho=\frac{|F||w|}{|F||w|+d},\qquad
 K_\ell=\{q\in K:\rho(q)\le\ell\},\quad 0<\ell\le1 .
$$
The denominator cannot vanish by square exclusion. Thus $\rho=0$ precisely on $Z$, and $\rho=1$ precisely at perpendicular diagonals. The proof works unchanged for any continuous $[0,1]$-valued function with these two endpoint fibers.

An admissible request is a continuous field $v$ on the ambient tuple space with $v(q)\ne0$ and $v(q)/|v(q)|\in D_0$ for $q\in X$. It suffices to specify a continuous request on $X$, extending its two coordinates to the ambient space by Tietze's theorem. No restrictions on the extension outside $X$ are used. Put
$$
 W_v(q)=F(q)+v(q)w(q),\qquad
 L_v=\{q\in X:F(q)=tW_v(q)\text{ for some }0\le t\le1\}.
$$
The set $L_v$ is compact by projection of a closed subset of $X\times[0,1]$. Since $v w\ne0$, one has $t<1$ at a witness, so
$$
                     F=\frac{t}{1-t}v w .
$$
Consequently $Z\subseteq L_v\subseteq K$. Applied to $W_v$, `RayPatch.crossing` yields a compact connected subset of $L_v$ meeting $Z$ and an exit. The possible exits are a consecutive collision, perpendicular diagonals, or $F=W_v$. The first and third are impossible, so the exit has $\rho=1$. In particular $Z$ is nonempty.

## Common anchor theorem

There is one $q_*\in Z$ with the following property. For **every** level $0<\ell\le1$ and **every** admissible request $v$, the component $C_\ell$ of $q_*$ in $K_\ell$ contains a compact connected subset of $L_v$ meeting both $Z$ and $\{\rho=\ell\}$. The components $C_\ell$ are nested and all contain $q_*$. The smaller connected subset in $L_v$ need not contain $q_*$.

Two compactness facts will be useful.

1. If $S$ is compact and connected and contains $q$ with $\rho(q)=0$ and some point above $\ell$, then the component of $q$ in $S\cap\{\rho\le\ell\}$ meets $\{\rho=\ell\}$. Otherwise one can separate that component from the compact level by a relatively clopen neighborhood in the truncated set. The neighborhood is closed in $S$ and open there since all of its points have $\rho<\ell$. It cannot be all of $S$. This contradicts connectedness.
2. If a component of a compact metric space contains no compact connected set in a fixed closed locus meeting two fixed closed targets, the same is true in a clopen neighborhood of that component. Indeed the component is the intersection of all its clopen neighborhoods. For each integer $n>0$ a finite intersection of those neighborhoods lies in the open $1/n$-neighborhood of the component, by compactness of the complement of that open neighborhood. Intersect successively to give a decreasing sequence. If every such clopen neighborhood contained a witness, a subsequence of the compact connected witnesses would converge in Hausdorff distance to a nonempty compact connected subset of the component in the closed locus meeting both targets. Here one uses compactness of the hyperspace of nonempty compact subsets of a compact metric space. Connectedness passes to the limit since a separation of a compact limit has two closed pieces at positive distance. Incidence with each closed target passes to the limit by compactness.

For the theorem, suppose every $q\in Z$ fails for some level $\ell_q$ and request $v_q$. By fact 2, choose a clopen neighborhood $P_q$ of its component in $K_{\ell_q}$ with no such crossing. The sets $P_q\cap Z$ are relatively open in $Z$. Take a finite subcover and order its neighborhoods $P_j$ by **decreasing** levels $\ell_j$. Replace each $P_j$ by its difference with all earlier ones. These new sets are still clopen in the respective $K_{\ell_j}$, because $K_{\ell_j}\subseteq K_{\ell_i}$ for $i<j$. They are disjoint compact sets, cover $Z$ and retain the failed-crossing property. Discard empty sets.

Choose continuous functions $\psi_j$ from the ambient tuple space to $[0,1]$, equal to one on $P_j$ and with pairwise disjoint supports. For example use cutoffs from the distance to each compact set with radius less than a third of the least distance between different sets. For a single set the constant one suffices. Define
$$
                         W=\sum_j\psi_j W_{v_j}.
$$
Apply `RayPatch.crossing` to this field. Let $S\subseteq X$ be the resulting compact connected crossing, with centered member $q_0$ and an exit. Every member of $S$ belongs to $K$. Indeed if all cutoffs vanish then $F=tW=0$. Otherwise there is exactly one nonzero cutoff, say $\psi_j$, so that $F=(t\psi_j)W_{v_j}$ with $0\le t\psi_j\le1$. This puts the point in $L_{v_j}$.

Choose $j$ with $q_0\in P_j$. If $S\subseteq K_{\ell_j}$, connectedness implies $S\subseteq P_j$. Here $W=W_{v_j}$, so the exit has $\rho=1$. This forces $\ell_j=1$ and $S$ itself contradicts the failed-crossing property. Otherwise fact 1 gives a connected compact subset containing $q_0$ in $S\cap K_{\ell_j}$ reaching $\rho=\ell_j$. It lies in $P_j$ since this set is clopen in $K_{\ell_j}$. Again $W=W_{v_j}$ throughout it, furnishing the forbidden crossing. This concludes the proof.

## Consequences and remaining gap

For the full safe sector take $D_0=\{v:|v|=1,\ \Re v\le c|\Im v|\}$. In the notation of [DefectSector](../../SquarePeg/DefectSector.lean), $v(q)=\operatorname{request}(c,f(q))$ is admissible for any continuous $f$ into $[0,1]$. Thus within each $C_\ell$ any such direction request can be met at **every** intermediate level in $[0,\ell]$ along one connected subset obeying the request. An intermediate level may itself be a continuous function of the tuple into $[0,\ell]$, by the intermediate value theorem applied to its difference from $\rho$.

For the menu $D_0=\{i,-i\}$ with $c=0$, the same result keeps the normalized defect purely imaginary. Each $C_\ell$ reaches both opposite signed directions at $\rho=\ell$ and connects them through centered rectangles. The anchor can depend on the menu. Decreasing $\ell$ to zero keeps the same positive vertex separation for the given spacing. Every limiting tuple then has $F=0$, but it may have $U\cdot V<0$. Indeed compactness and square exclusion put $-U\cdot V$ uniformly above zero on $Z$ and on a sufficiently small neighborhood of it in $K$. At $\rho=1$ the diagonals are perpendicular, but there is no conclusion that their midpoint distance tends to zero.

The masking argument requires the selected connected subsets to start somewhere on $Z$. It does not identify a common starting tuple for all the individual requests. Alternating the two directions supplies a signed offset reversal, with perpendicularity guaranteed at the two outer endpoints only. A proof of the full conjecture would still need to force the two equations at the same positive-size tuple, or derive a contradiction to the existence of these families from additional Jordan geometry.
