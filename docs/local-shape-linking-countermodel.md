# Actual shape linking around the missing square coefficient

**Local paper countermodel.** A compact connected fixed-support kite component, with the exact nonzero protected marker labels, can wind around the excluded coefficient \((t,h)=(1/2,1/2)\). It can have odd intersections with all four of the half-lines used in the aspect crossing argument. Such a component does not contradict the pointwise absence of a square on that component. This is not a global square-free example or a realization of the original global selected odd charge.

## Polar radial traces and their actual zero component

Let \(P=0,R=1/\sqrt2,A_0=(1+i)/2\). For small \(\epsilon>0\), take three independent actual parametrized arcs
\[
M(u)=(1+u)e^{iu},\quad
X(s)=(R+s^2)e^{i(\pi/4+s)},\quad
Z(v)=(R+\epsilon^2-v^2)e^{i(-\pi/4+v)}
\]
for \(u,s,v\in[-2\epsilon,2\epsilon]\). They are embedded disjoint polar graphs and occur in the correct angular order \(Z,M,X\) with respect to \(P\).

Here and below these are the **primed** mark roles, i.e. \(Y'=P,M'=M,X'=X,Z'=Z\). Complete them to one actual counterclockwise Jordan curve \(\Gamma_\epsilon^0\) as follows. On the angles \([ -\pi/4-3\epsilon,\pi/4+3\epsilon]\) use the positive baseline radial graph
\[
B(\theta)=\frac1{\cos\theta+|\sin\theta|}.
\]
The prescribed arcs give a radial difference from \(B\) on their three disjoint angular subintervals. Interpolate the differences linearly across the gaps, setting their values zero at the two extreme angles. The resulting radius stays positive for small \(\epsilon\). Close the two extreme radial graph endpoints to \(P\) by their distinct straight radial segments. The graph and these segments have no intersections other than the required endpoints. Every point except \(P\) has strictly positive real part, so \(P\) is a uniquely exposed support. This construction converges uniformly (under the evident graph and radial-segment parametrizations) to the counterclockwise convex diamond with successive vertices \(P,(1-i)/2,1,(1+i)/2\).

Consider the true fixed-support kite equations
\[
X(s)=A M(u),\qquad Z(v)=\overline A M(u),\qquad A=t+ih .
\]
Eliminate \(A=X(s)/M(u)\), using \(M(u)\ne0\). Equality of the two moduli and equality of the angular sums, with the unique displayed local lifts, are exactly
\[
s^2+v^2=\epsilon^2,\qquad u=(s+v)/2.
\]
Thus the complete actual root set in the product of the three open marked parameter arcs is a single circle in the interior, with a determined continuous coefficient \(A\). It is compact and isolated in the full actual fixed-support root set, since it lies strictly inside this open product and there are no other roots in the product. In particular it is a clopen connected component, not merely a prescribed set of artificial coefficients.

These roots all have strictly positive \(t,h\), and all four actual marks have a uniform positive pairwise distance (the neighborhoods of the four diamond vertices are disjoint). The root circle is regular: the Jacobian of \((s^2+v^2-\epsilon^2,2u-s-v)\) has rank two there. The original complex equations have the same regularity after elimination, since the first affine coefficient equation has invertible real Jacobian in \(A\), and the second equation reduces through a local polar chart with positive radius.

## Winding and face parities

Use oriented polar shape coordinates about \(A_0\): on the circle,
\[
|A|-R=\frac{s^2-Ru}{1+u},\qquad
\arg A-\pi/4=(s-v)/2,qquad u=(s+v)/2.
\]
There is no square on this component. Indeed \(A=A_0\) would imply \(s=v=\pm\epsilon/\sqrt2\) and \(s^2=Rs\), impossible for small \(\epsilon>0\). More precisely shrink the term \(s^2\) continuously to zero in these centered shape coordinates. If the second coordinate vanishes then \(s=v=\pm\epsilon/\sqrt2\), and none of the first coordinates during this homotopy can vanish because \(|s|<R\). Next replace the positive denominator \(1+u\) by one. The final linear map in \((s,v)\) is
\[
(s,v)\longmapsto\big(-R(s+v)/2,(s-v)/2\big),
\]
of determinant \(R/2>0\). Hence for the counterclockwise parameter circle the shape loop winds \(+1\) about \(A_0\), using that the local polar chart preserves orientation. Reversing the root orientation reverses its integer winding but does not alter oddness.

In fact each fixed straight half-line from \(A_0\) has one transverse hit for sufficiently small \(\epsilon\). To see this, parametrize the root by \(s=\epsilon\cos\tau,v=\epsilon\sin\tau\). The displacement \((A-A_0)/\epsilon\) converges in \(C^1\) to an invertible linear ellipse (compose the displayed linear map with the differential of the polar inverse at \(A_0\)). Each line through zero has two simple transverse intersections with this ellipse, one in each direction. Uniform value and derivative control on the two crossing neighborhoods and the clear complementary compact arcs preserve this count. In particular this applies simultaneously to the four rays on \(t=1/2\) and \(h=t\). The full original residual with the additional scalar-ray row has regular isolated zeros at those hits, by the preceding rank calculation. Its actual mod-two degree on each local half-ray face is one.

## Install the protected mode without changing the root circle

All true and subtriangle winding labels before twisting are zero in the old labeling
\[
Y_{\rm old}=M(u),\quad M_{\rm old}=P,\quad
X_{\rm old}=Z(v),\quad Z_{\rm old}=X(s).
\]
Indeed the curves, designated arcs, closing chords and marks approach those of the convex diamond, whose appropriate observer avoids the entire opposite closed loop with a positive distance. Uniform small perturbations keep these loops off their respective observer and preserve the winding. This also verifies all genuine triangle orientations and cyclic orders for small \(\epsilon\).

Apply an integer annular Dehn twist centered at \(1\), with inner and outer radii \(.8,.9\), angular turn \(2\pi\) on the inner circle and zero on the outer circle, interpolated linearly in radius in between. It is identity in the inner disk and outside the outer disk. All three prescribed marked arcs lie inside the inner disk, while \(P=0\) is outside the outer disk. Every changed point has real part at least \(.1>0\), so \(P\) remains uniquely exposed. The resulting Jordan curve has exactly the same actual local parameter roots and coefficient loop, including their clopen isolation and regularity.

The old true-triangle closing chords are in the fixed convex inner disk. They and the old observed marks stay unchanged, so transporting the entire loops by the ambient homeomorphism preserves the old \(n=(0,0,0)\). The old \(\alpha=\beta=0\) at \(P\) also follow from its support property. The old long subarcs \(Z_{\rm old}\to P\) and \(P\to X_{\rm old}\) have endpoints inside-to-outside and outside-to-inside, respectively. Their lifted angles about the twist center gain \(-2\pi\) and \(+2\pi\); this endpoint formula does not require radial monotonicity along the arcs. The opposite closing chords are unchanged. Their base and twisted closed loops avoid a fixed small disk about \(1\): for the base long arms and chords this follows from uniform closeness to the diamond long arms and chords; in the twisted annulus the radius is at least \(.8\), and all unmodified portions retain their distance. Since \(M(u)\) is in this small disk, the observer winding there equals the winding at the center \(1\). Consequently the old subtriangle labels are
\[
p=+1,\ r=-1,\ a=-p=-1,\ b=-r=+1,\ \alpha=\beta=0 .
\]
All three required old marks are genuinely wide. In the primed labeling the half-turn identities give exactly
\[
n'=(1,0,-1),\quad a'=1,b'=-1,p'=r'=0,\alpha'=-1,\beta'=1 .
\]
These are constant on the actual component.

Thus the sought shape-plane linking, even with actual connected continuation, unique support, exact protected geometric labels, local odd face charges and no square on the component, is itself consistent with a Jordan realization. It cannot supply a contradiction without some additional global feature of the original selected family. Other components, other geometric labels, and actual squares elsewhere on the constructed curve are not excluded or counted by this example. It does not show that the original global directed gap charge can be carried by this component.

## The two square-coefficient surface readouts have different support partners

The same example locates the separate first-X and first-Z coefficient contacts exactly, without imposing the other actual kite equation. In the first-X chart \(X(s)/M(u)=A_0\), the angular equation gives \(s=u\), and the radius equation gives \(s^2=Rs\). The unique small solution is \(s=u=0\). Its missing Z prediction has radius \(R\) and angle \(-\pi/4\); the actual radial graph there has radius \(R+\epsilon^2\). Thus the prediction is strictly inside the original Jordan domain.

In the first-Z chart \(Z(v)/M(u)=\overline A_0\), the angle equation gives \(v=u\). Its radial equation is \(v^2+Rv-\epsilon^2=0\); the unique small solution \(v=u=(-R+\sqrt{R^2+4\epsilon^2})/2\) is positive. Here the missing X prediction has angle \(\pi/4+u\) and radius \(R(1+u)\), strictly greater than the actual radial graph \(R+u^2\) since \(0<u<R\). Thus this prediction is strictly exterior. Both predictions lie in the pointwise fixed inner twist disk for small \(\epsilon\), so the ambient homeomorphism preserves these signs.

These are two genuine fixed-support right-isosceles triples with different actual partners \(M(u)\), opposite prediction signs and the protected subtriangle labels. Their separate local surface counts are simple, as can also be seen by differentiating the displayed angular and radial equations at the roots. They cannot be identified as the same actual base. This supplements the shape-loop obstruction with a direct parameter-level explanation of why two separately forced coefficient degrees do not constitute a square.
