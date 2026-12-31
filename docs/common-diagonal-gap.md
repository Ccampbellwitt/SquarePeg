# Common acute-diagonal gap and alternating two-sign continuation

**Paper-only theorem under square exclusion and the original local odd-label pairing.** This retains the original opposite-sign triangle families and multiplies their actual degree by two further scalar fibers. It does not identify a common ordered pair or complete a square.

## 1. Transfer the original pair to one diagonal parameter gap

Use matched-ends notation \(X-Y=i(Z-Y)\), \(W=X+Z-Y\); Y is the right-angle mark. In original order direction \(g(t)=\gamma(\sigma t)\), write
\[
 Y=g(t-a),\quad Z=g(t),\quad X=g(t+r-a),\qquad 0<a<r<1.
\]
Let \(\beta=r-a\) be the forward gap from Z to X in g, and \(h=1-\beta\) its complementary gap from X to Z. These are parameter gaps, not physical sizes.

Fix a small nested odd cell of the original matching theorem. Its actual winding labels, prediction signs and observer cuts remain fixed. Choose an upper gap \(r_+\) within its guarded small-r regime. On the compact genuine root set at that row, \(\beta>0\) has a positive minimum m, since collision faces are excluded. If the cell lies within a prescribed parameter neighborhood of original p, reduce \(r_+\) so all true mark parameters of its \(0<r\le r_+\) regime lie in that neighborhood and admit a single short real lift.

For any compact band \(0<\beta_1\le\beta_2<m\), with \(\beta_2<1/4\), choose \(0<r_-<\beta_1\). At the lower row every actual root has \(\beta\le r_-<\beta_1\); at the upper row \(\beta>\beta_2\). Append \(\beta-\beta_0\) to the original two real equations, for \(\beta_0\in[\beta_1,\beta_2]\), and homotope this last row to \(r-(r_-+r_+)/2\). Strict end signs, the original fixed labels, guarded cell-wall clearance, and offset-face exclusion persist. Ordinary product/excision gives the original odd fixed-gap degree for the common diagonal-gap slice, separately for I (inside W) and E (outside W). If an original selected marker product with odd degree is retained, its actual scalar equations and clopen selection remain fixed throughout the same calculation. Merely choosing another nominal marker of that type would not suffice.

The independent two triangle equations at the common \(\beta_0\) therefore have odd joint product degree. On a compact common-\(\beta_0\) band the actual selected pair root space is compact. True sides have positive minima by parameter injectivity on the closed gap band, and predicted W has positive absolute clearance by square exclusion. Clopen-component continuation gives a compact connected family spanning the band. No size monotonicity or graph of configurations is assumed.

## 2. The actual diagonal test has zero winding

For any ordered distinct acute pair \(U=g(u),V=g(u+h)\) define
\[
 P_h(u)=\tfrac{1+i}{2}U+\tfrac{1-i}{2}V,\qquad
 R_h(u)=\tfrac{1-i}{2}U+\tfrac{1+i}{2}V.
\]
These are the two remaining vertices of its square. For the original \(U=X,V=Z\), P=Y is genuine and R=W is the prediction. Define the complex diagonal test
\[
 D_h(u)=\rho(P_h(u))+i\rho(R_h(u)),
\]
signed distance positive inside. It never vanishes for \(0<h<1\) under square exclusion, because the square on the distinct diagonal endpoints has all vertices distinct. Its winding is independent of h by homotopy. At \(h=1/2\), shifting \(u\mapsto u+1/2\) exchanges U,V and therefore P,R, so \(D_{1/2}(u+1/2)=i\overline{D_{1/2}(u)}\). The parameter translation preserves winding; the target reflection negates it. Thus the winding of every \(D_h\) is zero, for either choice of g.

Consequently the scalar signed count of \(\rho(R_h)=0\) roots with \(\rho(P_h)>0\) on the entire circle is zero, and separately so is the count with \(\rho(P_h)<0\), in either traversal direction. To see this with nonisolated roots, choose a base point off \(\rho(R_h)=0\) and lift the argument \(\theta\) on one circuit. The lift's endpoint values agree by winding zero. Each level \(\theta=2\pi j\) or \(\pi+2\pi j\) has scalar degree zero by these equal clear endpoints. Only finitely many levels appear on the compact circuit. Near such a level the residual \(\rho(R_h)=|D_h|\sin\theta\) has the same sign as the level residual for the first type, and the opposite sign for the second. Sign-preserving homotopy and excision on the selected level roots give the corresponding scalar degree, including intervals of roots. Summing proves the two cancellations. The nonzero diagonal test makes the split by P sign clopen on R roots.

## 3. Two complementary actual scalar fibers

At an actual original pair with common \(\beta=\beta_0\), let \(x_I,x_E\) be the real first parameters of the ordered acute diagonal XZ (its g-gap is \(h=1-\beta\)). Choose the real lifts in the same short arc ensured by §1. They are distinct: equality would give the identical ordered pair U,V and identical R prediction, impossible for opposite signs. Put \(\delta=x_E-x_I\in(-1,1)\setminus\{0\}\) and \(e=\operatorname{sgn}\delta\in\{-1,1\}\). The sign e is locally constant on the actual pair root set. Define the two interval paths in the lifted first parameter
\[
 u_s(\lambda)=x_I+\lambda\delta,\qquad
 u_l(\mu)=x_E+\mu(e-\delta),\qquad 0\le\lambda,\mu\le1.
\]
The short path runs from I to E, and the complementary path from E to I+e in the **same** traversal direction. Their open images are disjoint arcs covering the circle minus the two original feet. The endpoints do not solve \(\rho(R_h)=0\): I has R strictly inside and E strictly outside. Hence as scalar equations in increasing \(\lambda,\mu\), the two R residuals have signed total masses -1 and +1.

Split the selected R roots of these scalar fibers by \(k\in\{+,-\}\), the sign of \(\rho(P_h)\), which is never zero there. Let \(m_k\) be the short scalar mass and \(n_k\) the complementary scalar mass, using the original pair as the actual base. Then \(m_++m_-=-1\). The two intervals traverse the circle once in the same direction, including the case \(\delta<0\). The global sign-specific cancellation in §2 and clear endpoints give exactly
\[
 n_k=-m_k.
\]
This is a relation on the actual scalar selected root sets for EACH given original pair, not on independently chosen roots from two families.

Choose two additional R roots, one in each interval, requiring the SAME missing-P sign k. The two scalar parameters are independent over the given original pair. Their joint product fiber mass is \(m_kn_k=-m_k^2\). Sum the two disjoint clopen sign copies: the mass of the actual fiber selection is
\[
 -m_+^2-m_-^2\equiv m_++m_-\equiv 1\pmod2.
\]
Thus the additional two equations multiply the original joint degree by an **odd** mass at every original pair, without requiring either sign has a globally fixed individual mass. On compact original pair root spaces these integer masses are locally constant by scalar clopen isolation and endpoint clearance (the actual marked-product theorem). The sign e is clopen too; define the affine interval paths separately on its two pieces and extend to their original compact isolators. No discontinuous global choice of lift or root is needed. Product/excision with the original pair equations (and any retained original scalar marker equations) and then the two new scalar rows preserves odd total degree. This proves the degree assertion for the actual quadruple selection, not just pointwise existence of a horizontal ray hit.

## 4. Geometry and scope of the new joint selection

At each new R root define the new genuine triangle by
\[
 X'=V,\qquad Z'=U,\qquad Y'=R_h(u).
\]
Indeed \(X'-Y'=i(Z'-Y')\), and its prediction \(X'+Z'-Y'=P_h(u)\) is off the boundary. The two new triangles have the same prediction sign k by the selected fiber condition. Their g-gap from X' to Z' is the **short** diagonal gap \(\beta\), whereas the original X-to-Z g-gap is \(1-\beta\). The four underlying acute pairs are distinct: their first parameters before swapping occur cyclically as I, new-short, E, new-complementary in the chosen traversal direction. Strict endpoint exclusion puts the two new roots in disjoint open arcs; the original feet are distinct. Even equality of the *unordered* acute pairs at different feet is impossible because their common oriented gap h is not \(1/2\). Individual vertices of different triangles may still coincide.

All true vertices of each new triangle are distinct, since the acute pair is distinct and the square geometry is nondegenerate. On compact \(\beta\)-bands the original pair selection is compact, and the two new fiber parameters range over compact intervals. The zero sets are closed there; the endpoint exclusions and the square-free P-sign separation make each retained joint sign copy clopen. The new true size is \(|U-V|/\sqrt 2>0\) with a uniform positive minimum by injectivity over the compact gap band, including on the long arc. Predicted P has a strictly positive minimum absolute clearance on the actual compact joint roots. All parameters of the right-angle marks are uniquely recoverable by the inverse boundary parametrization, and hence continuous in the joint selection. The component-degree argument now gives a compact connected actual quadruple-of-triangles family spanning any prescribed compact band of positive common \(\beta\)'s. The four triangles need not have equal physical side.

Both original triangles lie near p as their initial cells and sizes shrink. The short new pair's first parameter lies between their two nearby feet, hence also near p. Its third true vertex follows by the fixed square relation. The other new triangle can lie remotely or can shrink at p. Uniform continuity of g gives \(|U-V|\to0\) as \(\beta\to0\) everywhere on the curve, so all four sizes tend to zero in either case; no scale-independent positive side is obtained. On sufficiently small roots the new g-short diagonal means that if their cyclic order is the original \(\sigma\), their local middle mark is the right-angle Y'; if their order is opposite, the local middle may be an acute mark. The new order and true winding vector may differ from the original ones. These labels are clopen on a compact positive band, so one can refine by a nonzero-degree class there, but no single such refined vector across all shrinking bands is asserted.

This establishes a new actual diagonal-ray incidence and cyclic alternation on the original common-gap pair. It does not identify any two ordered acute pairs (indeed the four underlying pairs just constructed are distinct), does not identify an original W with a new boundary mark, and does not exclude the complementary new triangle shrinking at the original point. A comparison preserving positive size is still needed.

Gauss derived the common-gap transfer and two-fiber parity. Erdős independently checked the end signs, zero winding and ray-mass sign, both complementary traversal orientations, clopen selection and product, distinctness of acute pairs, and compact-band noncollapse. All claims here are ordinary geometric paper arguments, not Lean verification. The unrestricted Square Peg conjecture remains open.
