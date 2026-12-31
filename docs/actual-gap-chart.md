# Actual gap charts and the two physical-side collars

**Paper comparison; conditional Lean interface.** Assume square exclusion and the original odd-cylinder input. This note does not establish a nonzero all-gap charge.

## 1. Denominator-free chart

Write \(g(t)=\gamma(\sigma t)\), with real period-one lifts. Set
\[
 A=Y=g(t-rv),\quad B=Z=g(t),\quad C=X=g(t+r-rv),
 \qquad 0<r<1,\quad 0\le v\le1,\quad c_0=(1+i)/2.
\]
The gap \(r\) is from A to C through B in direction \(\sigma\), as in matched-ends. The original complex right-triangle residual is a fixed nonzero multiple of
\[
 G=A-B-c_0(C-B)=-c_0(C-A-i(B-A)).
\]
On the genuine guard, \(G=(C-B)((A-B)/(C-B)-c_0)\). At \(v=0\), \(G=-c_0(C-B)\ne0\); at \(v=1\), \(G=A-B\ne0\), by injectivity at a gap strictly between 0 and 1. Thus the entire normalized offset interval is available on a compact positive gap band without a quotient truncation. Every root has three distinct true vertices and the original triangle. The prediction \(Q=B+C-A\) differs from all three because the two nonzero legs are perpendicular. Square exclusion says Q misses the boundary, not that Q is already a genuine mark.

The physical size \(s=|C-A|\) equals \(|B-A|\) on \(G=0\). It has a positive minimum on the **entire** compact chart for any closed band strictly inside \(0<r<1\), since the parameter difference of A and C is exactly r. It extends continuously to both endpoint rows \(r=0,1\) with size zero, by periodicity. Compactness gives uniform size convergence to zero at both ends. These facts also hold if the horizontal coordinate u is the actual lifted parameter of any fixed true observer A, B or C: solve for \(t=u+rv,u,u+rv-r\), respectively. These shears have \(\partial t/\partial u=1\). For increasing \((r,t,v)\) the determinant of the map to \((a,b,c)=(t-rv,t,t+r-rv)\) is \(r>0\). Positive affine scalings of r,u preserve orientation; this is a parameter-chart calculation, not differentiation of the curve.

## 2. Model-free all-gap protection

Retain the original order, true-observer vector, prediction sign, and any chosen clopen marker refinement of odd low-gap degree. On every compact positive band genuine root labels are locally constant by the original winding definitions and square exclusion. Marker endpoint and open-segment exclusions must be retained. On multiple marker copies use the actual selected fiber masses, not an arbitrary marker of the same type.

If any true winding integer is nonzero, the corresponding opposite-arc turn has absolute value at least \(7\pi/4\) at an acute vertex or \(3\pi/2\) at the right-angle vertex. The all-gap exterior tangent-disk argument in all-gap-charge therefore gives a dense set of guarded cuts at this fixed wide true observer. The original odd low-gap total can be partitioned into cells of those cuts, then refined into nested odd cells. This may reselect a physical point for the same class; identity with an earlier chosen nested point is not asserted.

The remaining case is positive order with all true winding integers zero. For sufficiently small physical side, inverse continuity of the circle parametrization gives all three true parameters in a cyclic arc of length <1/4, uniformly on the fixed curve. One cyclic gap is uniquely >3/4. Let M be the middle true mark of its complementary short arc. Its role is locally constant on the small-side roots. At a fixed interior tangent disk of radius D at M, sufficiently small sides put the entire short local arc through M in the radius-D ball, again by inverse continuity. The directions of the two endpoints from M lie in the sector of width < \(4\pi/3\) opposite the disk center. Close the opposite arc by angular/radial interpolation in that sector and ball, as in matched-ends §3. The new loop misses the radial segment from M to the center and has the original positive Jordan winding 1 at the center, since the replaced arc and interpolation lie within the ball missing the center. The opposite-arc increment at M must differ from \(2\pi\) by < \(4\pi/3\). Its prescribed value is \(\pi/4\) or \(\pi/2\), a contradiction. Each fixed cut has a uniform threshold; finitely many cuts share one. Interior tangent-disk points are dense.

Take the open cell U as the union of strict unique-largest-gap cases with \(M\in\operatorname{int}J\). At small side all role cases are strict; no extra role-switch wall is present. At the low end \(r\to0\), M=B. At the high end \(r\to1\), M=A or C, in clopen pieces. Use the corresponding observer shear for each high-end piece; their degrees add. This proves all-gap protected cells are available for every original order/vector, not that any all-gap signed difference is nonzero.

## 3. Signed two-collar size comparison

Choose guarded rims \(0<r_0<r_1<1\) inside the small-side regimes of the respective gap ends. Choose \(0<\ell\) below the positive size minimum on the entire central band \([r_0,r_1]\) and below the cut threshold. Choose \(a\in(0,r_0)\), \(b\in(r_1,1)\) so that size is uniformly less than \(\ell\) throughout \(r\le a\) and \(r\ge b\). The uniform limits in §1 ensure these choices. At \(r_0,r_1\) size is uniformly greater than \(\ell\). Thus only the two collars \([a,r_0]\), \([r_1,b]\) can contain the physical slice. All genuine offset walls are clear; the actual selected observer cuts are clear by §2; and the full original marker and label restrictions must be clopen over the chosen closed collar root spaces. In the two-role high collar use the disjoint union of the appropriate charts.

Let \(d_J^0,d_J^1\) denote the localized fixed-gap base/marker degrees, with increasing coordinates \((u,v,\xi)\) and residual order \((\Re G,\Im G,H)\), omitting \(\xi,H\) if unmarked. Let \(D_J(\ell)\) be the physical-side localized degree with increasing \((u,v,\xi,r)\) and rows \((\Re G,\Im G,H,s-\ell)\). These conventions specify the signs. Moving r to the front and placing size before the marker swap both the domain and residual orientations in the marked case, so the degree in increasing \((r,u,v,\xi)\) with rows \((\Re G,\Im G,s-\ell,H)\) is the same.

On the low collar homotope \(s-\ell\) linearly to \(r-(a+r_0)/2\). On the high collar homotope it to \((r_1+b)/2-r\). Both homotopies preserve strict opposite endpoint signs and the original base/marker residual and actual selection. Ordinary product/excision and fixed-gap constancy give \(+d_J^0\) and \(-d_J^1\), respectively. Hence
\[
 D_J=d_J^0-d_J^1.
\]
No inverse size coordinate, graph of the roots, or transversality is asserted. The fixed-slice paper comparison of ordinary planar degree to the intrinsic angular index and scalar fiber multiplication identify the two endpoints with the weighted angular charges. The oblique-cut finite formula uses these same endpoints: in the high collar take \(\ell-s\) for the cut with increasing end signs, then reverse the ordinary geometric size row. This is not a sign-negation identity at arbitrary individual grid nodes on the scalar cut.

The proposed ActualGapChart Lean source provides the denominator-free complex residual with all three true observer anchors, uniform compact-band floors, uniform collapsing-row size estimates and explicit two-collar end choices, collision-wall exclusion and genuine marks, exact complex-factor relation and equal leg sizes, and the MovingMarkedCut interface. Only actual observer-wall clearance and clopen/end-clear selected marker hypotheses are supplied by geometry. This is uncompiled conditional source, not a formal proof of the Jordan winding, tangent cuts, or ordinary Brouwer comparison.

## 4. Inserting the actual true parameter into the signed-distance residual

The original 216-degree construction uses base variables \(z=(b,c,\xi)\) including its marker fraction, with
\[
 A_*(b,c)=\tfrac12((1-i)\gamma(b)+(1+i)\gamma(c)),\qquad
 J_d(z)=(\rho(A_*),s-d,H),
\]
where signed distance \(\rho\) is positive inside. On a compact clopen physical-slice selection suppose its actual A parameters lie strictly in one positively oriented lifted arc interval \(I_A\), as for the retained local classes. Choose a compact original isolator in z and a relatively open isolating neighborhood whose closure is in the local straightening neighborhood. Shrink near the selected set so the tangential coordinate of \(A_*\) is between the arc interval endpoints with a positive margin. The rejected original roots are excluded; the selected expanded roots are precisely the unique actual A-parameter lifts of the selected original roots.

Choose an orientation-preserving global plane homeomorphism \(\Phi\) that straightens the arc to \((h(a),0)\), h strictly increasing, interior locally above the line. For example a positively oriented Schoenflies map takes the curve to a circle; rotate the chosen short subarc to the lower semicircle and flatten its graph by subtracting its continuous height, extended outside the chart. No differentiability of the original curve is needed.

Insert a as a true parameter and use the four-real residual
\[
 (C-\gamma(a)-i(B-\gamma(a)),\ s-d,\ H)
\]
with real and imaginary rows first in increasing \((a,b,c,\xi)\). Its complex pair equals \((1-i)(A_*-\gamma(a))\). This multiplier is orientation preserving. To replace \(w=A_*-\gamma(a)\) by \(\Phi(A_*)-\Phi(\gamma(a))\), define
\[
 K(a,w)=\Phi(\gamma(a)+w)-\Phi(\gamma(a)).
\]
For every a, \(K(a,\cdot)\) is an orientation-preserving plane homeomorphism fixing 0. Contract a **in this target family** to a fixed \(a_0\in I_A\) while leaving w and all other rows unchanged. The complex zero condition stays exactly w=0, so localization and the selected roots stay unchanged. At the fixed target map \(K(a_0,\cdot)\times\mathrm{id}\), ordinary degree is invariant by orientation preservation. This proves the required straightening comparison without a differentiable curve or an unproved variable-target degree principle.

Write \(\Phi(A_*(z))=(x(z),y(z))\). The straightened expanded rows are \((x(z)-h(a),y(z),s-d,H)\). The second row and \(\rho(A_*)\) agree in sign and zero locally, so interpolate without moving the zero set. If the original size or marker row uses the predicted A rather than \(\gamma(a)\), interpolate between those variants too: they agree whenever the complex pair vanishes. Now the first scalar row is strictly decreasing in a with opposite boundary signs, giving one root over every z and fiber degree \(-1\). Homotope it to a fixed decreasing affine function with the same endpoint signs, leaving all other rows independent of a. Ordinary product/excision gives
\[
 \deg_{(a,b,c,\xi)}(\Re R,\Im R,s-d,H)
   =-\deg_{(b,c,\xi)}J_d
\]
on the **same actual clopen physical-slice selection**. This applies to nonisolated roots as well; the arc parameter insertion is a single-parameter lift, not an assertion of regularity.

The original retained order \(b<c<a\) uses \(a'=a-1<b<c\), hence positive order and the **high** gap end \(r=c-a'\to1\); the local middle is C. The marker fraction on BC is positive in both charts. The parameter orientation in §1 is positive, and the high collar contribution is negative. Therefore the original signed-distance degree equals \(+d_J^1\) **if the very same marked selection extends clopen over the full guarded high-gap collar**. An arbitrary restriction \(V\subset K_e\) need not extend below the deleted cap part \(s<d\), so the high-gap endpoint conclusion is not automatic for every such V. The physical-slice insertion equality itself needs only the local arc isolator. For the opposite cyclic orientation or reversed marker direction, account separately for their parameter signs; modulo two the comparison is unchanged. All ordinary-degree facts in this section are paper results, not Lean verification.

## 5. Remaining geometric obstruction

Model-free protected cells do not force a nonzero all-gap difference. Conservation on the full selected cylinder permits total low and high charges to agree. If every guarded cell has equal low/high parity, refine nested odd low cells; both gap ends then have odd charge at the same physical point. This allows a same-point gap switch with distinct actual bases. Even just the abstract conservation/end-sign mechanism permits exact cancellation: use a constant single interior base root \(G=(u-u_*)+i(v-v_*)\) in every r-row, scalar marker \(H=\xi-1/2\) of mass +1, and size \(s=r(1-r)\). Both endpoint indices agree in every cell. This is an abstract charge example, not a Jordan realization or a square-free curve. It shows precisely that the formal interface and existing local odd degree alone cannot imply mismatch.

Uniform parametrized polygon approximation does not close this gap. If the limiting Jordan curve were square-free, inscribed squares on uniformly convergent approximants would all have sizes tending to zero: a subsequence with sides bounded below would have convergent parameter quadruples, four distinct limiting vertices, and the square relations by continuity. Transfer of degrees at each fixed positive size on clear isolators is valid; transfer uniformly down to disappearing sizes is not a consequence of uniform approximation. A relative approximation bound alone also does not give a strictly positive limiting size. A new geometric mismatch or a same-point gap-switch obstruction, rather than only abstract degree transport, is still needed.

The unrestricted theorem remains open.


For the stronger rolewise two-end cancellation and precise arbitrary-label all-gap dichotomy, see [adaptive all-gap cells](arbitrary-all-gap.md).
