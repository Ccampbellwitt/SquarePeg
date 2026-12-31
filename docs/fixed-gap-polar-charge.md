# Complete fixed-gap polar charge at an exposed support

**Paper geometry, not a cancellation theorem for the original refined kite carrier.** Consider the partial-cluster end in [connected shape crossings](connected-shape-crossings.md).

## Actual short-gap recut

Let the positively oriented Jordan curve be parametrized by \(\gamma\), with uniquely exposed support \(P=0\), other points in \(x>0\). Fix maximal support-free cells for \(Z,X\) whose closures avoid \(P\). Use actual cyclic order \(P,Z,M,X,P\). At a fixed positive directed parameter gap \(\delta\) from Z to X not passing P, take \(Z=\gamma(u), X=\gamma(u+\delta)\). After cutting at P the allowed sector of u is an open interval (or empty); at each endpoint X or Z is a support. Both marks remain remote from P and distinct, including endpoints.

Write \(r_X,r_Z>0\), and use globally real polar angles \(\theta_X,\theta_Z\in(-\pi/2,\pi/2)\). Put \(f=r_X-r_Z,\ g=\theta_X-\theta_Z\). Let \(A\) be the real open angular sweep of the **actual** arc \(P\to Z\) about X, starting at \(P-X\). It is continuous in u, since the compact arc avoids X. Off the chord PZ, the actual true triangle winding at X is \(n_X\), and
\[
A=\operatorname{Arg}(1-(r_Z/r_X)e^{-ig})+2\pi n_X.
\]
The chord P to Z has exactly this principal sweep since it avoids X. Set \(B=A+g/2\); B lifts the argument of
\[
(1-r_Z/r_X)\cos(g/2)+i(1+r_Z/r_X)\sin(g/2).
\]
Its real and imaginary parts have signs f and g. Consequently
\[
 f=0,\quad g>0,\quad n_X=m
 \quad\Longleftrightarrow\quad B=\pi/2+2\pi m.
\]
Near this level f has sign opposite to B minus the level. This compares ordinary scalar local degrees even at nontransverse roots, by sign and excision.

## Endpoint bound

If X is supporting and off chord PZ, the closed loop actual P to Z and ZP lies in its supporting half-plane, giving winding zero about X. If Z is supporting, all detours through maximal support-free cells on P to Z are complete. Replace each by its hull-face subsegment inside its exterior pocket disk, rel endpoints and avoiding X. X lies on a subsequent detour or support; it is not on that completed detour, its open hull segment or in its exterior pocket. Infinitely many replacements are continuous at accumulating contacts: disjoint parameter cell lengths tend to zero, hence their boundary and pocket diameters tend to zero by uniform continuity and the convex hull bound for the disk. These path homotopies preserve A. The occupied hull arc has positive orientation (replace all complete detours while preserving winding +1 about an interior point). Closing it by ZP forms a convex cap with winding 0 or +1. Winding +1 implies X lies left of the directed Z to P chord, hence \(g<0\) since \(\operatorname{cross}(Z,X)=r_Zr_X\sin g\).

At an endpoint on chord PZ with X distinct from P and Z, if X supports then Z also supports on the same hull face; the positive cap argument applies. X may indeed be on the returning face, so this case must not be discarded. For X on the open chord, the cap sweep is \(A=+\pi\) (or the supporting half-plane bound \(|A|\le\pi\) suffices for X supporting), and \(g=0\). The degenerate flat cap cannot contain X on its traversed arc because X occurs beyond Z.

For n_X=0 off the chord the rotated principal argument is in \((-\pi,\pi)\): when \(g\ne0\), the unrotated quotient's imaginary part has sign g, and the additional rotation by g/2, of magnitude less than pi/2, retains that imaginary sign at the final direction. For n_X=1 the principal rotated value is in \((-\pi,0)\) since \(g<0\). Thus all sector endpoints obey \(-\pi\le B\le2\pi\).

## Cancellation and exact limitation

For every nonzero integer m the level \(\pi/2+2\pi m\) lies outside that interval. Scalar degree by endpoint signs gives zero COMPLETE oriented radial equality mass \(f=0,g>0,n_X=m\) in the sector. This is an actual fixed-gap readout, not yet the original shape-box boundary or joint degree. The endpoint level exclusion is encoded in Lean; the path, convex cap and ordinary degree argument is paper.

At a radial equality, an actual symmetric kite M on the short Z to X arc must have angle \((\theta_X+\theta_Z)/2\). The opposite strict endpoint signs give the complete M fiber odd degree, with M distinct for g>0. For the whole actual open-to-prediction marker ray in the narrow exterior class (n_Y=q_Y=0), the complete broken-chord zero-sum fiber also has odd degree ([broken-chord ladder](broken-chord-marker-ladder.md)); the two closing legs avoid the ray off the support, independent of aspect. This does not prove oddness after fixing the individual subtriangle split a. As the short gap shrinks with P remote, M on the short arc and X,Z approach a common point, normalized shape tending to (1,0). To transfer the zero complete charge to the actual selected partial-cluster end still requires proper recutting of the shape boundary and controlling the individual a,b and projected bit refinements. A complete sum can cancel while an individual summand is odd.

The examples [distinct cells](distinct-cell-partial-cluster.md), [both extra rays](primed-partial-ray-countermodel.md), and [local kite obstructions](local-kite-obstructions.md) show why individual cluster roots cannot be excised. [Actual shape linking](local-shape-linking-countermodel.md) and [fixed-support exclusion](fixed-support-linking-countermodel.md) rule out a purely fixed-support linking contradiction, even without a square at that support. None carries the original global selected odd charge or excludes squares everywhere. C4/ROOT OPEN.
