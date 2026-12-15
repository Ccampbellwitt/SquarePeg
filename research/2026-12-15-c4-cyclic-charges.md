# C4 — Odd charges for each aligned cyclic order

Paper-level consequence of [PR 221, §28 A–C](https://github.com/Ccampbellwitt/SquarePeg/blob/d26b3606858dd4f8d32dfff96e9c0d24fb4d2d17/research/2026-12-14-c4-essential-descent-countermodel.md#28-exact-adjacent-side-signed-degree-transfer-and-the-unique-collapse-spanning-carrier), including its input from Hugelmeyer's odd side degree. Throughout assume a square-free Jordan curve. No regularity hypothesis is added. C4 and ROOT remain open.

**Result.** For every admissible coefficient path, the directed edge charges restricted to the actual cyclic order 0123 on the curve are
\((c,-c,c,-c)\) for an odd integer \(c\). The reverse cyclic order 0321 has the same charges. Each of the eight combinations of one such order and one prescribed long consecutive gap therefore occurs arbitrarily close to collapse. Below we give a component refinement.

## 1. Localized incidence and free loops

Orient the curve positively, write it as \(\gamma:\mathbb R/\mathbb Z\to\Gamma\), and take \(z\) in the bounded complementary component. A path \(p\) runs from \(i\) to \(-i\) in \(\mathbb C\setminus\{0,1,-1\}\). With \(k=p(u), v=B-A\), let
\[
(W_0,W_1,W_2,W_3)=(A,B,B+kv,A+kv).
\]
All indices are modulo four. Use the §28 ambient oriented degree with variables \((A_x,A_y,B_x,B_y,u,h)\), equations
\[
 g(W_0),g(W_1),g(W_3),g(W_2),\quad
 (1-h)W_j+hW_{j+1}-z
\]
(the last equation is complex), and positive-interior defining function \(g\). Denote by \(q_j(\tau;p)\) the contribution of roots in positive cyclic order \(\tau\) of the labels along \(\Gamma\), writing each word starting at 0. The six possible orders partition the roots into clopen subsets. Indeed all vertices are genuine, and the marked segment has length at least \(2\operatorname{dist}(z,\Gamma)>0\). Thus \(v\ne0\), and the excluded coefficients ensure pairwise distinct vertices. The endpoints of both interval variables are root-free by square exclusion and interiority of \(z\). Compactness follows from boundedness of genuine vertices. Standard excision defines the contributions without regular values. By the base calculation of §28,
\[
 \sum_\tau q_0(\tau;p)=-2b,\qquad b\text{ odd}.
\]

For a continuous **free loop** of admissible coefficients use the oriented parameter circle for \(u\). The same localized degrees are defined on this oriented manifold. Every such degree vanishes, including for a loop around any puncture.

To see this, isotope the marked curve and point to the unit circle and its center. One construction uses Jordan–Schoenflies on the bounded disk and the planar annulus theorem between its boundary and a large enclosing circle to obtain a compactly supported orientation-preserving plane homeomorphism sending the marked disk to the round marked disk. Take the outer boundary map to be the identity. Prescribed compatible boundary parametrizations of the annulus can be matched by interpolating increasing lifts on the standard annulus. The image of the mark can be adjusted inside the round disk by a boundary-fixing homeomorphism (extend radially along the segments from the mark to boundary points). Alexander's trick on the large disk gives the isotopy.

Transport the defining function by inverse homeomorphisms and the parametrization and mark by forward homeomorphisms. Throughout the isotopy the distance from mark to curve has a positive minimum by compactness. The union of marked roots is compact, and the order pieces stay clopen using the transported parametrization. There are no coefficient endpoints for this homotopy, so squares on intermediate curves pose no difficulty. At the round circle, a side through the center would be a diameter. Its opposite side is a translate of the same length and hence also a diameter with the same midpoint. This contradicts distinctness. Thus the final incidence set is empty. Localized homotopy invariance proves the assertion.

Concatenate any two admissible paths, reversing the second, to form a free loop. At the two seams the original curve has no marked roots. Additivity and parameter reversal show that \(q_j(\tau;p)\) is independent of \(p\). Write it as \(q_j(\tau)\). Moving \(z\) along any interior path likewise preserves these numbers.

## 2. Signs and cyclic-order arithmetic

For each fixed order,
\[
 q_0+q_1+q_2+q_3=0.
\]
Indeed use the marker traversing the perimeter starting and ending at \(W_0\). Subdivision gives the sum since no genuine vertex equals \(z\). Contract the marker by straight interpolation to the constant \(W_0\). All markers stay in the convex hull, hence cannot hit \(z\) at collapse. The same compactness and clopen-order argument applies throughout.

Let \(r(j)=j-1\) and \(s(j)=1-j\) act by relabeling the old vertices with new indices. Rotate words back to start at 0 after applying either map. Here are the changes of variables and their signs.

| Relabeling | New base | New path | Vertex equations | \(u\) | \(h\) | New edge |
| --- | --- | --- | --- | --- | --- | --- |
| \(r\) | \((B,B+kv)\) | \(-1/p\) | − | + | + | \(j-1\) |
| \(s\) | \((B,A)\) | \(-p(1-u)\) | + | − | − | \(-j\) |

In both rows the base change is complex-linear with nonzero complex determinant at each fixed parameter, hence preserves real orientation (also for continuous dependence on the parameter by local trivialization). The first permutation is a four-cycle. The second exchanges 0 with 1 and 2 with 3, and reverses the geometric edge direction, requiring \(h'=1-h\) to keep the marked point fixed. In that row the new parameter is \(u'=1-u\) and the new coefficient at it is \(-k\). Consequently
\[
 q_{j-1}(r\tau)=-q_j(\tau),\qquad q_{-j}(s\tau)=q_j(\tau).
\]

| \(\tau\) | \(r\tau\) | \(s\tau\) |
| --- | --- | --- |
| 0123 | 0123 | 0321 |
| 0321 | 0321 | 0123 |
| 0132 | 0213 | 0231 |
| 0213 | 0231 | 0213 |
| 0231 | 0312 | 0132 |
| 0312 | 0132 | 0312 |

The two fixed orders of \(r\) therefore have alternating charges with the same initial value \(c\). For \(\tau=0132\), \(s\tau=r^2\tau\), so \(q_0(\tau)=q_2(\tau)=a\). Its four-element orbit contributes to the base count
\[
 q_0(\tau)-q_1(\tau)+q_2(\tau)-q_3(\tau)=4a.
\]
Thus \(2c+4a=-2b\), forcing \(c\) odd.

## 3. Long gaps and connected components

Fix either aligned order, writing its letters as \(w_0,w_1,w_2,w_3\). Record the four forward parameter gaps \(d_m\) from \(W_{w_m}\) to \(W_{w_{m+1}}\). Use the compact space of genuine configurations given by \(s_0\in\mathbb R/\mathbb Z\) for the parameter of \(W_0\), the closed simplex \(d_m\ge0,\sum d_m=1\), and \(u\in[0,1]\). Define vertices by evaluating \(\gamma\) at successive partial sums added to \(s_0\), and impose the two complex parallelogram equations above. Denote the resulting compact space by \(K\). If any gap vanishes two vertices coincide, so all coincide by the excluded coefficients. Thus the boundary in gap coordinates consists precisely of four disjoint connected sets \(E_m\) given by \(d_m=1\), each a copy of the parameter circle times the path interval. These sets are included in full even if some points are not limits of noncollapsed roots.

For clopen \(C\subset K\), localize the charges of the four **forward** consecutive markers to configurations in \(C\), writing them as \(P_m(C)\). This uses the ambient degree as before, with the gaps recovered continuously on genuine distinct roots. Reversing an edge reverses its charge. Hence \(P_m(K)=(-1)^m c\) for either order (in order 0321 the list is \(-q_3,-q_2,-q_1,-q_0\)). The perimeter contraction gives \(\sum_m P_m(C)=0\) also on each clopen piece.

If \(C\cap E_m=\varnothing\), then \(P_m(C)=0\). In fact homotope the straight marker to the forward boundary arc obtained by advancing \(h d_m\) from the starting parameter. On any collapsed configuration of \(C\) this gap is zero, so the entire homotopy stays at the collapsed vertex there. For precision, extend the arc marker from the noncollapsed genuine configurations of this order in the ambient variables with \(v\ne0\), times the closed marker interval, by coordinatewise Tietze. This subset is relatively closed there since a limiting genuine quadruple with \(v\ne0\) retains distinctness and order. During interpolation all possible roots on the chosen piece stay in a compact subset away from collapse by the preceding observation and compactness of \(C\); the parameter and marker endpoints are excluded as before. The remaining genuine roots cannot approach this compact set by the clopen condition. Excision and homotopy invariance apply, and the final boundary arc has no incidence.

It follows that any clopen piece containing \(E_m\) carries the full \(P_m(K)\), by additivity. Thus each component containing some \(E_m\) contains equally many even and odd gap sets. Indeed compact Hausdorff components are quasicomponents, so a clopen neighborhood of the component can exclude all the finitely many other gap sets, using their connectedness. Apply the zero sum to this neighborhood and use \(c\ne0\). The possibilities are one component containing all four, or two components pairing even with odd. For each \(m\) the component of \(E_m\) contains an actual marked root on that forward edge for every interior \(z\), by compactness of the marked root set and the finite intersection property over clopen neighborhoods. In particular it contains noncollapsed points. If \(E_m\) were disjoint from the closure of the noncollapsed configurations it would itself be clopen, a contradiction. This proves the asserted approach to each prescribed long gap.

This localization still permits collapse in each order. The two orders have separate marker roots and the argument does not put any noncollapsed configuration at a square coefficient.

## 4. Splitting the charge at the real singularities

For either aligned order \(\tau\), degrees are still defined on paths from \(i\) or \(-i\) to \(\epsilon\in\{1,-1\}\) whose interiors avoid \(0,1,-1\). Count only distinct roots of order \(\tau\). Indeed a limit at \(1\) with \(v\ne0\) identifies labels 1 and 3, keeping 0 and 2 distinct from them and each other. Those approaching labels must be cyclic neighbors by continuity of the inverse Jordan parametrization: one of the two arcs between them shrinks to a point. This is impossible in either aligned order. At \(-1\) the merging labels are 0 and 2 and the same reasoning applies. Total collapse is excluded by the marker. These compactness arguments hold equally during an isotopy of parametrized curves, and for all the perimeter contractions of §2. The loop argument thus applies to a concatenation at either singularity, by taking degrees away from the seam. This proves path independence with each such fixed endpoint.

In fact the two terminal singularities give the same degrees for a fixed starting square coefficient. On any path from 1 to \(-1\) with admissible interior the aligned degrees vanish by the marked round disk isotopy: both seams are excluded throughout by cyclic order. Equivalently, concatenate a path from \(i\) to 1, a path from 1 to \(-1\), and the reverse of a path from \(i\) to \(-1\). The loop has zero degree by the same isotopy, and only the two outer pieces contribute. This reasoning also works starting from \(-i\).

Write \(a_{\tau,j}\) for the charges from \(i\) to either singularity. Relabeling by \(r\) fixes the starting coefficient and the aligned order and exchanges the two singularities. Hence
\[
 a_{\tau,j}=-a_{\tau,j-1}=(-1)^j a_\tau,\qquad a_\tau=a_{\tau,0}.
\]
The relabeling \(j\mapsto-j\) interchanges 1 and 3, has new base \((A,A+kv)\) with complex determinant \(k\), and sends \(k\) to \(1/k\). It sends \(i\) to \(-i\), fixes the terminal singularity and takes \(\tau\) to its reverse \(\bar\tau\). The odd vertex permutation cancels the marker reversal, so the edge-0 charge from \(-i\) to that singularity for \(\tau\) equals the edge-3 charge from \(i\) for \(\bar\tau\), namely \(-a_{\bar\tau}\). Comparing a path from \(i\) to the singularity with one passing through \(-i\) gives
\[
 a_\tau=c-a_{\bar\tau},\qquad a_{0123}+a_{0321}=c.
\]
Thus **exactly one** aligned order carries odd alternating charges on every such path from \(i\) to either real singularity. Section 3 applies to these paths if at a singular endpoint we retain only total collapse in the gap compactification. This is a closed space by the same nonadjacent-merger exclusion, and the Tietze extension can be taken over the open path interval, since localized homotopy roots stay away from its ends.

For completeness, on paths from \(i\) to 0 the same conclusion about the odd order holds for edges 1 and 3 alone. These markers shrink uniformly as \(k\to0\) since \(|v|\) is bounded by the curve diameter. Compare with a path from \(i\) to 1 by closing the loop with a path from 0 to 1 as above. The degree on that connecting path is zero by the marked round disk isotopy for either shrinking marker. The analogous conclusion for edges 0 and 2 on paths to infinity follows by relabeling with \(r\) on the path interior. No assertion about the other two markers at these endpoints is needed.

The [lifted side turns](2026-12-15-c4-lifted-side-turns.md) determine which aligned order is odd and localize it to an exact exchange carrier.
