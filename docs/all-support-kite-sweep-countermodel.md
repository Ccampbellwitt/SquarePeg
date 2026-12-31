# A connected exact old open-kite family at every exposed support outside one maximal detour

**Paper countermodel to support-sweep-only elimination.** The curve below carries a continuous positive-size family of exact original narrow exterior open-diagonal markers with prescribed nonzero split windings, all three true marks in a single fixed maximal support-free cell, reaching every exposed support outside its closure. Each interior eligible fixed-support row has a local odd-degree root on the family. This does NOT establish an odd complete global marked class or the full original interior incidence degree, and the curve may contain squares elsewhere.

## 1. Exact rotating shapes

Work in the complex plane. Let H be the unit disk truncated by Re z<=c, c=.99, epsilon=arccos c. Its face endpoints are B=exp(-i epsilon), A=exp(i epsilon); positive hull order goes from A round the long circular arc to B, then along the face B->A. At P0=1 choose r=.8, t=.51, Y0=-r exp(i delta), with delta<0 sufficiently small, and
    X0=Y0+t(1+i)(1-Y0),
    Z0=Y0+t(1-i)(1-Y0).
These are genuine right-isosceles triangles, positive geometric order X,Y,Z, and actual open marker M=P0, since W=Y0+2t(P0-Y0), M=Y0+(W-Y0)/(2t), 0<1/(2t)<1. For delta=0 the two acute radii coincide and lie strictly between r and .94 (the coordinates are x=.118,y=+/-.918). For delta<0,
    |X0|²-|Z0|²=4t Im(Y0)=-4tr sin(delta)>0.
Thus for sufficiently small nonzero delta we have r=R_Y<R_Z<R_X<.94<c. Let theta_X,theta_Y,theta_Z be arguments of X0,Y0,Z0, choosing lifts near pi/2,pi,-pi/2 respectively. They are separated in that order around the circle (theta_Z+2pi near 3pi/2), with theta_Y-theta_X<pi. Fix delta sufficiently near zero for all the strict conditions below.

For psi in [epsilon,2pi-epsilon], take P=exp(i psi) and rotate all three true marks by exp(i psi). The resulting X,Y,Z each sweep a long concentric circular arc of radius R_T, missing angular gap (theta_T-epsilon,theta_T+epsilon). Denote gap lower, center, upper lifts by x_-,x_0,x_+; y_-,y_0,y_+; z_-,z_0,z_+. For all Z lifts in connector descriptions choose z_0=theta_Z+2pi, so z_0>x_+. Each marker P supports H, and W lies beyond P on the line from Y to P, hence outside H.

## 2. A simple nested-annulus detour in exact boundary order

Keep the outer circular arc A->B. Replace hull face B->A by the following detour, whose true-mark arcs appear in the order Xarc,Yarc,Zarc:
- Enter from B radially to radius c' with R_X<c'<c (e.g. .97), then in outer annulus c'>=radius>=R_X go by angular-radial interpolation to (R_X,x_-).
- Traverse the X long arc CLOCKWISE from x_- to x_+ (endpoint lift x_+-2pi).
- In annulus R_X>=radius>=R_Z connect (R_X,x_+) to (R_Z,z_0), using the increasing angular lift x_+->z_0.
- In annulus R_Z>=radius>=R_Y continue (R_Z,z_0) to (R_Y,y_-).
- Traverse Y long arc CLOCKWISE from y_- to y_+.
- In annulus R_Y<=radius<=R_Z connect (R_Y,y_+) to (R_Z,z_+).
- Traverse Z long arc COUNTERCLOCKWISE from z_+ to z_- (endpoint lift z_-+2pi).
- In annulus R_Z<=radius<=R_X connect (R_Z,z_-) to (R_X,x_0).
- In outer annulus R_X<=radius<=c' connect (R_X,x_0) to (c',+epsilon), then radially to A.

An angular-radial interpolation means the angle is the affine interpolation of the stated real endpoint lifts as radius varies strictly monotonically. Every one of these paths is simple. They are pairwise disjoint except for intended joins: in the outer annulus the entry/exit lifted angle difference at each common radius is positive and below 2pi (endpoint differences 2epsilon and epsilon), hence distinct. In the middle annulus R_Z..R_X the two connector lifts satisfy x_0<x_+ at R_X and z_-<z_0 at R_Z, with differences epsilon; affine interpolation preserves strict order. In the inner annulus R_Y..R_Z the two lifts satisfy y_-<y_+ at R_Y and z_0<z_+ at R_Z, same strict-order argument. The circular arcs at distinct radii are disjoint; on each radius the connectors hit only its gap or designated endpoints (not a nonincident arc). The B,A radial exterior joins are distinct. All connector and arc points except A,B have radius<1 and Re z<c (outer radial joins have Re z=radius*c<c, other paths radius<=c'<c). Thus the detour is simple, strictly interior H apart from A,B. Completed with the long outer arc this is a positive Jordan curve (interior lies on the inward/left side of oriented outer arc). Its hull is H because the outer arc includes all extreme points and its endpoints span the face. The entire B->A detour is one maximal support-free cell J. All true X,Y,Z of every rotating shape occur strictly in J in the required parameter order X,Y,Z, with P in its complementary arc, even at psi endpoints (true marks at their circular-piece endpoints are still interior J).

## 3. Exact old true/prediction labels

All true n labels are constant along the continuous rotating family: each chord-closed opposite loop and its observer vary continuously, with the actual arc avoiding the distinct observer by embeddedness and the straight chord missing it by noncollinearity.

n_X=0: the actual arc Y->Z uses only the Y suffix, connector from R_Y to R_Z and Z prefix, entirely in the closed radius-R_Z disk, as is the return chord. The query X has larger radius R_X.

For n_Z evaluate any psi just above epsilon. Use the outward radial ray from observer Z, starting at radius R_Z and angle z_0+psi (mod 2pi). The arc X->Y starts with the X suffix, whose angular lift lies in [theta_X+epsilon,theta_X+psi] (subtracting/adding 2pi if needed), disjoint from the Z ray. The outer connector from x_+ to z_0 is in the increasing angle interval [x_+,z_0], ending strictly before the ray z_0+psi, and no translated ray residue is in that interval for psi near epsilon. The remaining connector and Y prefix are at radii <=R_Z, with the equality endpoint angle z_0 distinct from the query angle. The chord YX also misses the outward Z ray: the two endpoint directions (after removing common rotation) lie in the angular interval [theta_X,theta_Y] of length<pi, excluding theta_Z mod2pi, hence their straight chord lies in that closed sector. All parts of that loop miss the ray, so n_Z=0. Positive geometric and parameter cyclic order give n_X+n_Y+n_Z=0, hence n_Y=0. The predicted W lies beyond P in its outward supporting direction, outside H, so all q=0.

At support P the two marked windings alpha,beta about P are zero by supporting halfplane. Genuine subtriangle relations give p+r=n_Y=0 and a=-p,b=-r. These are constant integer labels along the rotating family (all chord closures avoid queries by the genuine kite geometry). To prescribe nonzero p=-r, choose centered nested disk radii R_X<R_inner<R_outer<c. Apply an integer annular Dehn twist around origin, identical on the whole inner disk and outside the outer one. It is supported strictly in H. All four marks of every rotating shape are fixed, as are all true triangle closing chords, so true n remain zero by homeomorphism invariance. The leg P->X from outer to inner disk gains the chosen integer winding at the inner observer Y (difference of lifted twist-angle increments about origin; the original/final difference loop lies outside inner disk, so its winding is constant for all inner observers). The leg Z->P gains the opposite integer. The closing chords in these split loops are the SAME straight segments before/after, so changes of winding are exactly these integer shifts. Thus choose twist to obtain any fixed desired nonzero p, with r=-p, a=-p,b=p, alpha=beta=0. Hull H and support cells remain unchanged. All actual support rows above belong to one continuous family of exact old narrow open-diagonal marked triangles, with all true marks in ONE fixed J.

## 4. Local odd support row along the family

For each interior psi, X,Y,Z lie strictly inside their respective circular graph pieces. In the fixed-P shape chart, rotate back to P=1; the free Y parameter is equivalently delta on its radius-r circular graph and other variable t. Actual scalar acute boundary rows in a neighborhood are |X|²-R_X² and |Z|²-R_Z², up to nonzero orientation factors. Their difference and sum, as functions of delta,t, are
    diff=4t ImY=-4tr sin(delta),
    sum=2[(1-2t+2t²)r²+2t²+2t(1-2t)ReY] - R_X²-R_Z²
(the diff row has corresponding harmless constant -R_X²+R_Z²).
At delta=0,t=.51, diff_delta=-4tr!=0, diff_t=0, sum_delta=0, and
    sum_t=2[(-2+4t)r²+4t-2r(1-4t)]>0.
Thus the determinant is nonzero there and stays so for sufficiently small fixed negative delta chosen above. The constant radii are those of the chosen base root. This gives an isolated local transverse root of odd mod-two scalar degree at EVERY interior eligible P, by rotation invariance. The centered twist fixes the relevant circular graphs, so this local degree persists exactly. At face endpoints psi=epsilon,2pi-epsilon the actual family remains positive-size; no transversality is asserted at the connector joins.

## 5. Limits

This is stronger than the aperture or normal separation countermodels: the same continuous actual family, with exact geometric winding labels and local odd support-row charges, reaches ALL exposed supports outside the fixed wide-cell closure (and its endpoint supports). Thus neither the mere continuum of support rows nor pointwise local oddness can force a contradiction. The example does not compute the degree of the COMPLETE original globally marked class, does not supply its shared interior-target incidence with odd degree on every target, and may contain squares at other configurations. One must use such additional global information, not simply the existence of the support sweep. No Lean proof or square-free counterexample asserted.
