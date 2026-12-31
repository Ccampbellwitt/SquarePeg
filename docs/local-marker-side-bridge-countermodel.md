# Local model of the fixed-support marker-to-both-sides bridge

**Exact local Jordan countermodel, not a square-free curve or a global odd-degree realization.** It retains the original nonzero split labels and a single maximal protected cell, and realizes the actual support-marker row and both predicted-side face degrees on one connected local family, without fourth contact on that family.

Set \(Y=0,P=1,\delta=\pi/24,\eta=5\pi/96,\ R=\cos(\pi/4-\delta)\). For \(|\theta|\le\delta\) prescribe
\[
 X=R e^{i(\pi/4+\theta)},\quad Z=R e^{i(-\pi/4+\theta)},\quad
 M=e^{i\theta},\quad W=X+Z=\sqrt2R e^{i\theta}.
\]
These true triangles are right-isosceles, with strict open marker ratio \(\lambda=1/(\sqrt2R)<1\). The P-square coordinates are \(u=\cos(\pi/4-\theta)/R,\ v=\cos(\pi/4+\theta)/R\). Within \((-\eta,\eta)\) the condition \(0<u,v\le1\) is exactly \(|\theta|\le\delta\). At the positive endpoint u=1, at the negative endpoint v=1, and at theta=0 M=P. Throughout, \(\operatorname{Re}W\ge\sqrt2R\cos\delta=\cos^2\delta+\sin\delta\cos\delta>1\).

## Actual Jordan curve and hull

Take the displayed X,Z,M circular arcs on \([-\eta,\eta]\). Set \(A=(-1,8), B=(-1,-8)\) and \(H=\operatorname{conv}(\{A,B\}\cup M\text{-arc})\). Every M-arc point is uniquely exposed by its radial functional: its value there is one, strictly smaller at other M points and at A,B because \(-\cos\eta+8\sin\eta<1\). The other hull boundary parts are the segments joining the upper M endpoint to A and the lower M endpoint to B and the left segment AB. For the upper segment, positivity of the inner-side cross product for the other M points follows from
\[
 \frac{\cos t-\cos\eta}{\sin\eta-\sin t}=\tan((\eta+t)/2)\le\tan\eta
 \quad(-\eta\le t<\eta),
\]
and \(1+\cos\eta>8\sin\eta\); B lies on its inner side by direct cross product, and the lower segment is symmetric.

Traverse the M arc increasingly, then its hull segment to A, then the straight segment to \(X_{-\eta}\), the X arc increasingly to \(X_\eta\), then a straight connector to \((0,1/10)\). Traverse the short vertical segment down through Y to \((0,-1/10)\), join by straight connector to \(Z_{-\eta}\), traverse the Z arc increasingly to \(Z_\eta\), then join to B, and close along the hull segment to \(M_{-\eta}\).

This is a positive simple Jordan curve. The true arcs lie strictly inside H, already in triangle PAB: their x-coordinate is less than \(3/4\) since \(\pi/4-\eta>\pi/6,\ R<\sqrt3/2\); their y magnitude is less than \(\sqrt3/2\). Triangle PAB has half-width \(4(1-x)>1\) at these x values. The vertical segment also lies strictly inside. The straight A-to-\(X_{-\eta}\) join stays outside the R-disk except at that endpoint because its radial projection of A is \(-\cos(\pi/4-\eta)+8\sin(\pi/4-\eta)>R\). The X-to-upper-vertical connector is inside the open R-disk except its X endpoint, so the two joins and the X arc meet only at required endpoints. The lower case is symmetric. Upper and lower detours have opposite strict y signs; the vertical segment has only its required joins (outer A/B tails at x≤0 have y magnitude greater than 1/10). This detour is otherwise strictly inside H, disjoint from the hull return arc. The exact hull is H and all true-mark-moving arcs belong to the same maximal support-free cell (A,B). P is uniquely exposed by x=1.

Initially all original n and split winding labels vanish. The opposite loops at X/Z are in the other y half-plane, and the opposite loop at Y misses the negative real ray. The actual M-to-X and Z-to-M arcs about Y each admit a sector lift of aperture less than pi (upper directions between \(-\eta\) and the angle of A, which is less than \(\pi/2+\eta\); lower symmetric); their closing straight chords reverse the short increments. Thus p=r=0. The two short leg loops at M lie in x≤R, whereas M has x≥cos eta>R, so alpha=beta=0.

Choose two nested compact convex neighborhoods of the enlarged X/Z arcs and Y vertical segment, first strictly inside the second, both strictly inside H and x<0.9. This is possible because their convex hull is compact strictly interior to H and x≤R<0.9. The short leg connectors also lie in the inner convex neighborhood. The M arc lies outside the outer neighborhood (cos eta>0.9). Perform an ambient positive integer annular twist between these disks, one full turn at inner boundary and zero at outer boundary, identity on inner disk and outside outer disk. Radial annular coordinates of the nested convex sets about an inner center give such a homeomorphism. It preserves H and the exact support cells, fixing the hull boundary and all prescribed local true and marker arcs. The original true closing chords are fixed in the convex inner disk, so original n remains zero. The M-to-X split arc gains +2pi about Y (outside-to-inside traversal), Z-to-M gains -2pi; their straight closing chords are unchanged. This winding change is the twist-angle endpoint formula, with difference paths outside the inner disk, so the observer winding is the same throughout that disk. The short leg loops stay fixed, hence alpha=beta=0. Genuine triangle winding sums now give
\[
 p=1,\ r=-1,\ a=-1,\ b=1,\ \alpha=\beta=0,\ n=q=0 .
\]
Here q=0 also follows because W is strictly outside H by the x>1 estimate. These are the exact old nonzero M-narrow marked labels, with all three true wide marks in (A,B).

## Local actual rank and degrees

Vary the two X/Z circular parameters s,t independently in the enlarged local arcs, and Y=iy in its vertical neighborhood. The true square residual is \(Z+iX-(1+i)Y=0\), with
\[
 Z+iX=R e^{-i\pi/4}(e^{it}-e^{is}).
\]
If nonzero, this has direction \(\pi/4+(s+t)/2\) modulo pi, whereas nonzero \((1+i)iy\) has direction \(3\pi/4\) modulo pi. They cannot be parallel for these small angles. Hence the entire actual true root set in the marked product has y=0 and s=t=theta; conversely these are roots. The two circular angular derivatives there are opposite nonzero vectors in direction X, and the Y-linear derivative is independent, so the true equation has rank two. The actual strict open marker collinearity on its circular arc forces m=theta, with nonzero angular derivative. Thus the full marked residual has rank three. The fixed support row m=0 is transverse with actual local mod-two degree one.

The fixed-P auxiliary equations eliminate u,v uniquely with invertible true-leg coefficient matrix. The complete actual local P-square zero set is the displayed theta interval. Both predicted side faces are transverse at their respective endpoints by the nonzero cosine derivatives, hence each has local mod-two degree one. The interval is compact inside the enlarged marked product apart from its required auxiliary-square faces, and is an isolated connected component of the full fixed-P predicted-square root space (all zeros in that open marked product form exactly this interval). It meets M=P and predicted-side roots with marker parameters before and after P, retains positive actual pair distances, and never has W on the boundary.

**Scope:** no complete globally odd selected degree, universal support sweep, other component counts or global absence of squares is asserted. The example demonstrates the local support-marker-to-predicted-side bridge and its local intersection parities are themselves compatible with strict fourth-corner clearance. Independent Erdős audit passed the hull, Jordan, rank and winding checks.
