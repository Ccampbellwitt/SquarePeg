# C4c · From signed winding mass to comparable bands or repeated crossings

This paper-level reduction starts with the common signed mass in
[paired boundary winding, §§4–5](paired-boundary-winding.md). The
endpoint cutoff below lets us use the [overlap argument, §§3–4](2026-12-12-adaptive-grid.md)
even when the original boundary approaches the winding center arbitrarily
closely. The grid estimates themselves require only simplicity.

## Input and output

Let two genuine simple arcs of a zero-area Jordan curve lie in a disk
of radius \(R\to0\). Close each by its own straight chord, writing
\(w_+,w_-\) for the integrable indices. For a common sign \(\tau\) assume
\[
 W(q)=\min\big((\tau w_+(q))^+,(\tau w_-(q))^+\big),
 \qquad \int W\,dA\ge c>0.
\]
This is the conclusion immediately before (6) of the paired winding
argument. The constant here denotes the common mass after all losses.
It uses the earlier paper-level signed-action concentration and boundary
transfer. A large index at just one point would not suffice for our
integration step. For one arc alone, the same argument takes \(W=|w|\)
and only requires \(\int |w|\ge c\), in particular if \(|\int w|\ge c\).
In that case take \(\tau\) to be the sign of the index at the selected point.

Set \(b_j=4R^2(5/6)^j\) for integers \(j\ge0\). For sufficiently
small \(R\) there is a **single** point \(q\) off the curve and chords
such that on **each** original arc there is some \(j\ge1\) with
\[
 b=b_j,\qquad K=\frac{c}{300b(j+1)^2}
\]
and at least one of the following:

* A genuine subarc in \(b\le |z-q|^2\le 3b/2\) has lifted angular
  oscillation at least \(K\).
* The signed return sum \(B_j\) defined below satisfies
  \(\tau B_j\ge3\pi K\). This requires at least \(K\) proper crossings
  of \([b,6b/5]\) in squared radius, with disjoint parameter interiors.

The two indices \(j\) can differ. The loss \((j+1)^2\) is of order
\((1+\log(4R^2/b))^2\). In particular the bound dominates a fixed
positive multiple of \(c/(R\sqrt b)\), since
\((j+1)^2(5/6)^{j/2}\) is bounded. The second alternative permits
uncontrolled backtracking and cannot be omitted by this argument.

## A grid stopped at the endpoint scale

Fix one arc, a point \(q\) in the containing disk off both arcs and
chords, and let \(d\) be the smaller distance from \(q\) to the two
endpoints of this arc. Thus \(0<d^2\le b_0\). Take \(J\) least with
\(b_{J-1}<d^2\), so \(J\ge2\). The squared-radius grid has vertices
\(b_0,\ldots,b_J\), and the remaining region below \(b_J\) has no
lower vertex. In particular
\[
 j\le J\quad\Longrightarrow\quad d^2\le b_{J-2}=(6/5)^2 b_J
 \le (6/5)^2 b_j .
\]

Write \(H_j\) for the greatest angular oscillation on a single subarc
confined to \([b_j,3b_j/2]\), or zero when absent. The maximum exists
by compactness of parameter intervals and continuity of the lift.
Record the first grid vertex visited and then successively the first
hit of a different vertex. The list is finite by uniform continuity.
For each move use the last hit of its source before arrival to define
a proper crossing \(C_i\). Let \(N_j\) count those crossing the cell
\([b_j,b_{j-1}]\) and \(N=\sum N_j\). They are genuine and have
disjoint parameter interiors. Assign to each move a signed angular
contribution from pairs and returns as specified below. Write \(B_j\)
for the sum assigned to moves in cell \(j\), zero for empty lists.
We claim
\[
 2\pi\tau w(q)\le \pi+\sum_{j=1}^J(4H_j+\tau B_j),\qquad |B_j|\le3\pi N_j.                 \tag{1}
\]

The chord contributes at most \(\pi\) in absolute argument increment.
If at most one distinct grid vertex is visited, the arc stays in a
cell or the union of two adjacent cells. It cannot reach the bottom
vertex because its endpoints are above \(b_{J-1}\). Every such cell
or pair fits in one of the stated bands since \((6/5)^2<3/2\).
This proves (1) in that case.

Otherwise write \(\Delta\) for signed argument increment. Let \(E\)
end at the end of the first proper crossing, starting at the arc start.
Let \(G\) start at the start of the last proper crossing and run to
the arc end. Let \(Q_i\) run from the start of \(C_i\) through the end
of \(C_{i+1}\). As in the overlap argument,
\[
 \Delta(\text{arc})=\Delta(E)+\Delta(G)
     +\sum_{i=1}^{N-1}\Delta(Q_i)-\sum_{i=1}^N\Delta(C_i).
\]
Each of \(E,G\) lies in a cell or two-cell star of its respective
first or last vertex. Neither vertex can be \(b_J\), by the endpoint
condition. The combined cost is at most \(2\sum H_j\).

For three consecutive recorded vertices \(x,y,z\), the corresponding
\(Q_i\) lies between the neighbors of \(y\), allowing the entire
unresolved interior if \(y=b_J\). If \(x=z\), the subarc stays on
one closed side of the circle at \(x\). Its absolute increment is
less than \(2\pi\) by the one-sided excursion lemma, even if it goes
arbitrarily close to \(q\). **Every visit to the bottom vertex is
of this type** because it has just one recorded neighbor. Thus no
estimate of angular oscillation inside the unresolved disk is needed.

If \(x\ne z\), the subarc is a proper crossing of the star of an
interior vertex. At a fixed vertex these through-crossings alternate
in direction. The crossings of a fixed single cell likewise alternate.
Pair successive ones in each list. Each pair has signed sum of magnitude
at most \(2\pi\) by disjoint annular lift comparison, including the
shared endpoint limit of the overlap argument. At most one unpaired
passage per star and per cell remains. Each family costs at most
\(\sum H_j\) in unpaired terms since the star centered at \(b_i\)
fits the band based at \(b_{i+1}\).

Assign the remaining signed terms in the overlap identity as follows.

* For a return \(Q_i\) with \(x=z\), assign \(\Delta(Q_i)\) to move \(i\).
* For a pair \(Q_i,Q_k\) of through-crossings, assign
  \((\Delta(Q_i)+\Delta(Q_k))/2\) to **each** of moves \(i,k\).
* For a pair of single crossings \(C_i,C_k\), assign
  \(-(\Delta(C_i)+\Delta(C_k))/2\) to **each** of moves \(i,k\).

Every move receives at most one of the first two contributions, of
magnitude at most \(2\pi\), and at most one of the third, of magnitude
at most \(\pi\). Summing first by move and then by cell retains the
exact signed sum of all these terms. Multiplying the overlap identity
by \(\tau\) and bounding only the chord, end and unpaired terms proves
(1). In particular opposite assigned terms in a cell cancel.

The sum \(B_j\) is **not** the net angular change within cell \(j\)
alone. An assigned term may involve a neighboring cell or a return
through the unresolved inner disk. The argument never treats the
dropped portion between a first and a last hit as one-sided.

## Integration over centers

For each \(q\) in the disk let \(V(q)\) be the sum of
\(1/[b_j(j+1)^2]\) over \(j\ge1\) active on at least one arc,
meaning \(j\le J\) there. The null exceptional set can be ignored.
Activity puts \(q\) in the union of at most four endpoint disks of
radius \(6\sqrt{b_j}/5\). Hence by summing nonnegative terms,
\[
 \int V\,dA\le4\pi(6/5)^2\sum_{j\ge1}(j+1)^{-2}\le6\pi .
\]
The indices vanish outside the containing disk. Since
\(\pi R^2/2+6\pi c/100<c\) eventually, there is a common allowed
point with \(W(q)>1/2+cV(q)/100\). For each arc (1) now gives
\[
 \sum_{j=1}^J(4H_j+\tau B_j)>2\pi c V(q)/100 .
\]
If both \(H_j\) and \(\tau B_j/(3\pi)\) were below \(K\) at every active
index, the sum would be at most \((4+3\pi)cV(q)/300\), impossible
since \(4+3\pi<6\pi\). This proves the assertion without a measurable
choice of maximizing subarcs or crossing lists.

## Applying the adaptive estimate at the selected scale

On a fixed hypothetical square-free curve let
\(S=\operatorname{diam}(\Gamma)^2/16\), \(L=\log(S/b)\).
In the first alternative take the indicated passage with angular
oscillation \(H\ge K\). Apply the
[adaptive grid estimate](2026-12-12-adaptive-grid.md) inside
\([b,3b/2]\) with depth
\[
 n=\left\lfloor\frac{\kappa}{(j+1)\sqrt{bL}}\right\rfloor .
\]
Here \(j+1=O_\Gamma(L)\) since \(4R^2<S\) eventually, so \(n\to\infty\).
The depth term in that estimate is
\(O_\Gamma(n L^2+n^2 L)\). After division by \(K\) the first
term is \(O_{\Gamma,c}(\kappa(j+1)\sqrt b\,L^{3/2})=o(1)\);
the second is \(O_{\Gamma,c}(\kappa^2)\).
Choose a fixed sufficiently small \(\kappa>0\) so the combined
term is at most \(H/4\) eventually. Consequently either

* the adaptive grid records at least \(H/(12\pi)\) proper cell
  crossings with disjoint parameter interiors, possibly of many
  different widths, or
* a single passage of squared-radius width at most
  \((3b/2)4^{-n}\) retains angular oscillation at least \(H/10\).

In the latter case the [outward sweep](2026-12-12-slit-sweep.md)
gives clearance at side cutoff \(\sqrt b/2\) of order at most
\(\sqrt b\,4^{-n}/H\) by monotonicity in the cutoff. The required
outer point exists by the fixed diameter. This is a consequence
from the signed mass input with a return alternative at both grids.
Neither the small clearance nor either lower bound on crossings
is itself a contradiction. C4 remains open.
