# Local rhombus with three protected observers at a narrow support

**Exact local geometric countermodel, not a globally odd class or square-free curve.** This tests local objections to the rhombus aspect branch in the three-protected-marker mode. It does not establish or refute the actual global odd degree transport.

Let H be the closed radius-2 disk clipped by \(-1.9\le y\le1.9\). Its four corner apertures are \(\pi-\arccos(.95)\), greater than \(160^\circ\); its other supporting points have aperture \(\pi\). Take the genuine rhombus
\[
 Y=(0,0),\quad M=(0,1.9),\quad X=(-1.2,.95),\quad Z=(1.2,.95).
\]
Its perpendicular diagonals YM and XZ meet at their common midpoint, \(|XZ|=2.4>|YM|=1.9\). Its angle at M is \(2\arctan(2.4/1.9)\), greater than \(\pi/2\) but less than every hull aperture. M is a support on the top flat face, whereas Y,X,Z are strictly inside H.

Form the Jordan curve by replacing the bottom hull chord between
\(A=(-\sqrt{.39},-1.9)\), \(B=(\sqrt{.39},-1.9)\)
with the polygonal detour \(A\to X\to Y\to Z\to B\), and use the rest of the convex boundary B→A to close. The detour is simple: the X and Z sides lie in opposite strict x half-planes except Y, and each two-segment side has no self-intersection. It is strictly interior to H away from its endpoints by convexity. Its cyclic true order is X,Y,Z,M, positively oriented. The whole detour is one maximal support-free cell, while M is an external support parameter. The hull is H.

We now retain these four geometric marks and alter the opposite-arc winding labels of the actual noncollinear subtriangles Y,M,X and Y,Z,M by exact ambient homeomorphisms. Use two twist disks centered respectively at \((-.6,.475)\) and \((.6,.475)\), with inner radius .77 and outer radius .8. The first inner disk contains X,Y at distance \(\sqrt{1.2^2+.95^2}/2<.77\); the second contains Y,Z. Each excludes the other two marks. The two outer disks are strictly within H: each center has distance less .77 from the origin, so their outermost norm is less 1.57<2 and their y-coordinates lie strictly between the clipped face heights.

For a disk centered O_0, take \(T(z)=O_0+e^{2\pi i f(|z-O_0|)}(z-O_0)\), with f an integer m inside the inner disk, 0 outside the outer disk and linear on the intermediate radius interval. It is an orientation-preserving ambient homeomorphism, identity in the inner disk (integer full turn) and exterior of the outer disk. Thus all four marks are fixed, support contacts and the hull remain unchanged, and the curve stays Jordan.

Here is the endpoint-based winding comparison, valid even after earlier twists have changed arc shapes. For an observer P inside the inner disk, the ratio
\[
 (T(z)-P)/(z-P)
\]
extends as 1 at P and has a continuous real argument lift on the plane, normalized to zero in the exterior of the outer disk. On the inner disk its lift is the constant \(2\pi m\): move P continuously to the twist center within that disk, where this follows directly from the radial formula, and use integer constancy. On an opposite boundary arc with fixed endpoints, its lifted argument increment changes by the difference of these ratio lifts at the endpoints. Hence the change in its positively oriented winding integer is
\[
 m\bigl(\mathbf1_{\text{end in inner disk}}-
         \mathbf1_{\text{start in inner disk}}\bigr).
\]
The straight closing chord is unchanged. If P is outside the outer disk its winding change is zero: the lift on the inner disk is zero, by moving P far away within the exterior (integer constancy), or by the difference loops supported in a disk excluding P. All marked endpoints here are either fixed in the inner disk or fixed outside the outer disk.

In the notation of broken-chord-marker-ladder, the first subtriangle Y,M,X has observer windings at X,Y,M denoted \(a,p,\alpha\), and the second Y,Z,M has windings at Z,Y,M denoted \(b,r,\beta\). Both have positive cyclic sign. Since M is a hull support, its winding in each is zero, and \(a+p=b+r=0\) by the true chord identity.

The first twist (disk enclosing X,Y) changes a by \(-m_1\), p by \(+m_1\): X's opposite arc Y→M exits the disk, Y's opposite arc M→X enters it. It leaves the second subtriangle labels unchanged, since for its only observer Y in this disk the opposite arc Z→M has both endpoints outside. The second twist (disk enclosing Y,Z) changes b by \(+m_2\), r by \(-m_2\): Z's arc M→Y enters, Y's arc Z→M exits. It leaves the first subtriangle labels unchanged for the same endpoint reason. The possibly overlapping twist annuli cause no problem because the formula is endpoint-based for arbitrary arc shapes and the marked endpoints remain fixed.

Choose integer \(m_1,m_2\) to make the resulting \(a=1,b=-1,p=-1,r=1\), with \(\alpha=\beta=0\). Now X,Z and Y are all wide in the appropriate true subtriangles, while M is narrow/support. This is the exact zero-sum three-protected-label mode on a positive rhombus of aspect \(2.4/1.9>1\). Its pointwise support cone condition is strictly satisfied. None of these actual local labels requires numerical approximation.

**Scope.** The example only shows that the rhombus shape, three wide observer labels, and an actual narrow support hit do not by themselves contradict Jordan geometry. It has no globally odd marked pair degree assertion, no actual continuation from the original square-triangle marker ray, and no assertion of square exclusion elsewhere. The independent conditional coefficient deformation must retain its own selected degree. No inference about a full positive-size square follows.
