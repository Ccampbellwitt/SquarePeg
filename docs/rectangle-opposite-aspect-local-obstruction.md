# Same-support, same-label opposite rectangle aspects: exact local obstruction

**Scope.** This is a single Jordan curve with two separate positive-size local rectangle branches of the two aspects in the *same* true support-free cell and with *identical* retained genuine split labels. Each has nonzero local fixed-P degree, even the same signed degree in the same ordinary rectangle residual coordinates. They persist over a common interval of the fourth parameter. This refutes a pointwise/local-degree linkage of the two clean aspect classes, not the full initial globally odd selection, not global degree conservation on a proper carrier, and not Square Peg. The constructed curve need not be square-free.

## Exact polygon and local branches

Let P=(0,0), A=(-6,1), B=(1,-6). The convex hull H is the triangle PAB. Prescribe two rectangles with order X,Y,Z,P:
\[
\begin{array}{c|ccc|c}
&X&Y&Z&\sigma=|YZ|/|XY|\\\hline
1&(-1,0)&(-1,-2)&(0,-2)&1/2\\
2&(-2,0)&(-2,-1)&(0,-1)&2 .
\end{array}
\]
At each true vertex V use the local straight segment from V-eta*d_V to V+eta*d_V, where eta=1/100, d_X=d_Y=(1,-1), d_Z=(0,1). Join the segment endpoints in this listed cyclic order, scaled by 100:
\[
(0,0),(-600,100),(-201,1),(-199,-1),(-101,1),(-99,-1),
(-201,-99),(-199,-101),(-101,-199),(-99,-201),
(0,-201),(0,-199),(0,-101),(0,-99),(100,-600).
\]
Close back to P. All 12 true track endpoints are strictly interior to H, which has inequalities x+6y<=0,6x+y<=0,x+y>=-5. The polygon is simple and positive. For a reproducible finite integer check: for every pair of nonadjacent consecutive segments, use the usual orientation determinants and closed bounding interval test for collinear endpoint hits; none intersects. Adjacent segments never overlap (test collinearity and positive dot product of the two rays from the common vertex). The integer scaled twice-signed area is 89799>0. These checks are reproducible directly from the 15 listed integer vertices. Thus the whole A-to-B detour (except endpoints) is one maximal support-free cell; P is a uniquely exposed support point remote from its closure. Both rectangles have the required positive actual cyclic order.

Before twisting, the old XYZ triangle windings n_X,n_Y,n_Z are zero for each rectangle: the Y-to-Z arc and chord have all y<=-.99, below X, and the X-to-Y arc and chord all x<=-.99, left of Z; positive geometric order then gives n_Y=0. The P-split winding p=wind(P-to-X+XP;Y) is zero because that entire curve/chord has y>=-.01, strictly above Y. The r=wind(Z-to-P+PZ;Y) loop has x>=0, to the right of Y. At support P the two observer windings alpha,beta are zero.

Take the common inner convex disk K and outer convex disk K' defined by
\[
 K:\ x+6y,6x+y\le -1/2,\quad -4.5\le x+y\le-.75,
\]
\[
 K':\ x+6y,6x+y\le -1/4,\quad -4.75\le x+y\le-.5 .
\]
Both disks contain (-1.5,-1.5) in their interiors; all true track segments and true triangle chords lie in int K. K is strictly interior to K' and K' strictly interior to H. P is outside K'. Use radial annular coordinates (theta,t), t=0 on K, t=1 on K', about the indicated common center. Apply the full twist (theta,t)->(theta+2pi*t,t), identity inside K and outside K'. This extends to an orientation-preserving plane homeomorphism, so the image polygon is a Jordan curve; H and the unique support locations are unchanged. Both true local tracks and all true triangle chords are fixed. Consequently the old triangle windings n remain zero.

The two P-split chord loop windings change by opposite integers. Indeed, an oriented chord from an interior point of K to P crosses the annulus once with net t from 0 to 1; its image has one extra positive angular turn about the annulus center, hence also about any observer Y inside K. The winding difference of the chord and its image is unchanged when moving the observer within K, since their differences lie outside int K. Compare the homeomorphic image of each whole old loop (which preserves winding) to its new ordinary straight closing chord. The closing XP chord loses one turn, giving p=-1, and the closing PZ chord gains one turn, giving r=+1. The P-observer windings alpha,beta still vanish because P is exposed. Both triangles X,Y,P and Y,Z,P are positively geometrically ordered as well as positively cyclically ordered. Their winding sums give a=-p=1,b=-r=-1. Thus both actual rectangles have exactly n=0,a=-b=1,p=-1,r=1,alpha=beta=0, and all true marks in the same support-free cell.

## Nonzero local degree in both aspects

Near either rectangle use the local straight track coordinates x,y,z, so the actual geometric velocities are d_X,d_Y,d_Z above. Fix P and use the ordinary three rectangle residuals
\[
 P-X-Z+Y=0\quad\text{(complex)},\qquad
 (X-Y)\cdot(Z-Y)=0 .
\]
Write w=|YZ|, h=|XY|, so X-Y=(0,h), Z-Y=(w,0) at each rectangle. The Jacobian in (x,y,z), taking the real, imaginary, and scalar rows in that order, is
\[
\begin{pmatrix}
 -1&1&0\\
 1&-1&-1\\
 w&h-w&h
\end{pmatrix},\qquad \det=-h<0.
\]
Thus both roots are isolated and have the same local signed degree -1 (in these local orientations), mod-two degree one. For either root the implicit function theorem with the plane point P as a moving parameter gives a unique local continuous branch for P in a neighborhood of the origin. Restrict to actual curve points P on a common small boundary interval about the origin. The three track marks remain in their respective tracks, the four marks stay distinct, all exact integer labels and cyclic order remain unchanged, and aspect remains strictly below or strictly above one, respectively. The two local branches are disjoint and can be confined in disjoint isolating track-coordinate neighborhoods. Uniform side floors hold over a closed smaller interval.

This example does not require a fifth marker, and does not identify the old support-side seed or its full degree. It supplies genuine local opposite-aspect odd roots on the same actual support rows with the same genuine labels. Neither their signed local degrees nor the equality of their complete local label tuples forces a common positive rectangle-only component.

## Abstract full-gap boundary model

The missing assertion is not a consequence of mod-two boundary balance or of the marked gap colors alone. To see this, at the abstract level take directed gap h in (0,1) and shape variables rho<=sigma, with a=1/2<=sigma<=b=2. Set
\[
 f(\rho,\sigma)=\rho-\sigma+\tfrac1{10}(\sigma-a)(b-\sigma)=0.
\]
This smooth one-dimensional shape graph satisfies 0<rho<=sigma, with strict rho<sigma except at sigma=a,b; at sigma=1 its rho is strictly less than one. The sigma=1 section has one simple root, and the two rectangle-face sections rho=sigma, sigma<1 or >1, each have one simple root. Their total shape-face signed degree cancels (opposite derivatives of the quadratic); there is no square rho=sigma=1. The product with h in (0,1) has two independent odd full-gap rectangle sections.

For compatible abstract cyclic parameter records take a common protected cell J=(1/4,3/4), x=1/2, y=x+e(h), z=x+2e(h), p=x+h mod 1, with e(h)=h(1-h)/10. Both graphs have actual cyclic record X,Y,Z,P, protected marks in J, and all parameters coalesce at both h rims. Every directed P-to-protected gap has odd row parity, and every protected-to-protected gap has even row parity, by endpoint signs. A common physical scale s(h)=h(1-h) gives full collapse at both rims, while w(h)=sigma*s(h) stays in positive proportion. Any P parameter outside J occurs on each full-gap rectangle sheet. This is an abstract shape-and-parameter degree model, **not** an actual planar Jordan realization, and in particular assigns no geometric winding labels beyond treating them as identical protected labels on both sheets.

The local Jordan example realizes the equality of genuine labels and both opposite aspects on common positive support rows. The abstract model separately tests the topological degree mechanism with full-gap rims. Neither establishes an actual global pair of such carriers in a single Jordan curve. A new metric/geometric constraint on the actual joint continuation is still needed; neither a common support value nor the two separate odd degrees supplies it.
