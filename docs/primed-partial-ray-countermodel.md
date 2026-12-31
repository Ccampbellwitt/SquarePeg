# A genuine primed partial-cluster model with both extra ray fibers

**Local paper countermodel; not a square-free Jordan curve, not a realization of the global selected odd degree.** This shows why the extra proper-nearer fiber of the connected shape crossings note cannot by itself control the missing primed lower-right aspect quadrant.

Take the counterclockwise circle
\[
\Gamma_0=\{z:|z+1/2|=1/2\}
\]
and put old \(M=P=-1, Y=0\). For \(0<h<h_0\), let
\[
c(h)=\tfrac12-\sqrt{\tfrac14-h^2},\qquad X=-c(h)-ih,\quad Z=-c(h)+ih.
\]
These lie on the circle in positive boundary order \(X,Y,Z,M\), with all genuine vertices distinct. They form the old shapes \(t=c(h), h=h\) relative to \(D=M-Y=-1\). Fix radii \(r_0=.1,r_1=.3\) and take \(h_0\) so that \(X,Y,Z\) belong to the inner disk. Define the ambient orientation-preserving homeomorphism
\[
H(re^{i\theta})=re^{i(\theta+\psi(r))},\qquad
\psi(r)=\begin{cases}2\pi,&r\le r_0,\\
2\pi(r_1-r)/(r_1-r_0),&r_0\le r\le r_1,\\0,&r\ge r_1.
\end{cases}
\]
It is pointwise identity inside and outside the annulus. Let \(\Gamma=H(\Gamma_0)\). The four actual marks keep their coordinates and order. Every modified point has real part greater than or equal to \(-r_1>-1\), so \(P\) remains the uniquely exposed left support of the new Jordan curve.

## Winding labels, exactly

The old true-triangle labels are \(n_X=n_Y=n_Z=0\): all original true closing chords lie in the pointwise fixed inner disk, so their loops and observer winding numbers are transported by the ambient homeomorphism from the convex circle. The same argument for its two short arcs and inner closing chords yields \(\alpha=\beta=0\) (windings at \(M\)).

For the old subtriangle winding \(r\) at \(Y\), the arc \(Z\to M\) meets the annulus in the outward radial direction. Its angle lift relative to \(Y=0\) gains \(-2\pi\) relative to the original arc. The closing straight chord is unchanged, and the original opposite-arc winding was zero. Thus \(r=-1\). Similarly the arc \(M\to X\) enters the inner disk, gains \(+2\pi\), and gives \(p=+1\). The genuine triangle winding sums now give
\[
a=-1,\quad b=+1,\quad p=-a,\quad r=a,\quad \alpha=\beta=0.
\]
In particular all three old \(X,Y,Z\) are protected wide marks in their appropriate genuine subtriangles. The old true triangle stays noncollinear as \(h>0,c(h)>0\).

Half-turn the labels:
\[
Y'=P=M=-1,\quad M'=Y=0,\quad X'=Z,\quad Z'=X .
\]
In the primed fixed-support chart this has \(D'=1\) and
\[
t'=1-c(h),\qquad h'=h,\qquad \kappa'=h/(1-c(h)).
\]
The same actual genuine subtriangle loops (or simply the half-turn winding identities) give
\[
n'=(1,0,-1),\quad a'=1,b'=-1,p'=r'=0,\alpha'=-1,\beta'=1 .
\]
This is exactly the nonzero marker-only mode after priming, with odd \(a\). The family lies in the lower-right quadrant \(t'>1/2,\kappa'<1\) for sufficiently small \(h\), and tends to the unresolved partial end \((t',h')=(1,0)\). Three marks converge to \(M'=0\) while the fixed uniquely exposed \(Y'=P\) is at distance one. The family is continuous in all actual parameters; the parameter of each moving point is the unique inverse image under the fixed Jordan parametrization.

## Both full negative-ray fibers remain of positive radius

The old negative ray from \(Y\) away from \(M\) is the positive real half-axis. It meets no unaffected part of the curve. In polar coordinates the two arcs of \(\Gamma_0\) at radius \(0<r<1\) have angles
\[
\theta_+(r)=\arccos(-r),\qquad \theta_-(r)=2\pi-\arccos(-r).
\]
This follows from the circle equation \(r^2+r\cos\theta=0\). The upper/lower arcs belong respectively to \(Z\to M\) and \(M\to X\) throughout the entire annulus for every small \(h\). The two lifted angles after twisting on the annulus are \(\theta_\pm+\psi\). They decrease strictly in \(r\): the absolute original derivatives are \(1/\sqrt{1-r^2}<2\), while \(\psi'=-2\pi/(r_1-r_0)=-10\pi\). Their inner endpoint values belong to \((2\pi,4\pi)\), and their outer values to \((0,2\pi)\). Hence each crosses the positive ray exactly once, transversally, at its unique radius \(r_+,r_-\in(r_0,r_1)\). Because \(\theta_+<\theta_-\) in the annulus and the lifted angles both decrease, \(r_+<r_-\). Both radii, marks, scalar crossing parities and their strict radial comparison are independent of \(h\).

Thus the full product of the two designated negative-ray fibers has odd parity, and the actual nearer projection gives a **fixed noncollapsing** protected mark \(Q=r_+\). Even the full pair selection and its complete farther-fiber bit stay perfectly separated and nondegenerate throughout the primed partial cluster. Protection of \(Q\) is also geometric: it is a strict combination of the interior-hull \(Y=0\) (wide as above) and the farther actual mark \(r_-\). In the primed chart \(Q=P+(1+r_+)D'\), as required. Neither the existence of both ray fibers, their odd degrees, strict radial ordering nor the proper nearer mark for **whole** collapse supplies nearer collapse at this **partial** end.

The construction does not carry the original global odd marker-pair degree, the old support-to-rhombus continuation, or global square exclusion. In particular a selected family arising from those extra global conditions may still be forced away from this local end. It establishes exactly that no exclusion follows solely from fixed support, these genuine pointwise winding labels, actual connected primed partial escape and the two complete negative-ray fibers.
