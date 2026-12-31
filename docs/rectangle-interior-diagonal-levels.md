# Complete interior-diagonal level insertion on actual rectangles

**Conditional paper degree.** Start with either COMPLETE proper odd actual nonsquare rectangle class in [global rectangle aspects](global-proper-rectangle-aspects.md), retaining the original n=0, split labels a=-b!=0,p=-a,r=a,alpha=beta=0, actual cyclic order X,Y,Z,P, and fixed protected true cells. Take eligible uniquely exposed P=P0 remote from the three closed true cells. Its full actual fixed-P row on this aspect side is odd by that recut. No arbitrary clopen summand or projected marker bit is transported. This construction acts independently on each aspect side.

## Exact level products at fixed support

Write normalized actual corners Y=0,X=i s,Z=w,P=w+i s with s,w>0, and theta=arg(P-Y) in (0,pi/2). On the actual Z-to-P arc lift the argument about Y from 0; its endpoint is theta+2pi a by winding r=a (the closing chord PZ contributes -theta). On actual P-to-X start at theta; its endpoint is pi/2-2pi a by winding p=-a (the closing chord XP contributes theta-pi/2). Neither arc contains observer Y.

A point T on these arcs is on the positive diagonal ray YP precisely at a lifted level theta+2pi k. The levels strictly between the respective endpoint angles are:

- Z-to-P: k=0,...,a-1 if a>0 (signed scalar degree +1); k=a+1,...,-1 if a<0 (degree -1).
- P-to-X: k=-a+1,...,-1 if a>0 (degree -1); k=1,...,-a if a<0 (degree +1).

An empty range means no chosen level on that arc. Thus exactly 2|a|-1 levels in total, at least one for every a!=0, and both arcs contribute for |a|>=2. Each indicated COMPLETE level fiber has its unit degree by the difference of strict endpoint signs, valid for nonregular roots. These are angular levels, not just chosen geometric ray intersections.

At the fixed uniquely exposing support P, every level hit T=Y+lambda(P-Y), lambda>0, has lambda<1: with L exposing P, L(Y)<L(P) since Y is wide/interior H, and lambda>1 would imply L(T)>L(P). Equality lambda=1 would make T=P itself, excluded because level k=a on the first arc or k=0 on the second was not chosen. Injectivity excludes T=Y.

Insert independent actual variables T_j for ONE chosen level or for ALL listed levels, on their indicated arcs. Different levels on one arc cannot occur at the same parameter; the two arcs meet only at P, excluded. The entire product of these complete scalar fibers is odd at every original fixed-P root. Thus ordinary compact scalar fiber product/elimination yields odd fixed-P degree of the enlarged actual marked selection. This is not a choice of a representative hit and requires no derivative assumption.

## Global release, positive-band clearance, odd recut

Release P retaining the original rectangle class, the chosen levels with actual arc membership, and strict inequalities 0<lambda_j<1 (lambda_j is the geometric readout for T_j=Y+lambda_j(P-Y)). This loses no fiber at fixed supporting P0; farther ray hits at non-support P need not be retained.

For a continuous scalar residual near a compact positive base root band, lift arg((gamma(t)-Y)/(P-Y)) on the chosen arc, starting at the continuous local principal argument near -theta at Z on the first arc or at zero at P on the second; subtract 2pi k. All observer-to-arc separations have positive floors on such bands. Thus local path lifts are continuous in actual parameters; the selected level is not a principal-argument cut.

Original four-mark positive bands are compact, both legs and parameter gaps bounded below by the previous properness. A limit lambda_j=0 would make T_j=Y, impossible by inverse continuity and its disjoint actual arc; a limit lambda_j=1 makes T_j=P, where the continuous lift has its excluded endpoint value. The other arc endpoint X or Z is geometrically off this ray. Hence no new positive-band wall on the strict segment, arc, or level selection. Different markers cannot collide at a common actual parameter (their levels differ on the same arc, or are on disjoint arcs away from P). In particular finite order refinements by radial order on PY and cyclic parameter order are clopen on compact positive bands and permit finite odd-class selection.

At original whole collapse all inserted T_j coalesce with Y,P because each is in their convex combination segment. Their parameters coalesce by inverse Jordan continuity. This is automatic uniform whole collapse of every added marker, with no extra observer-winding argument. Conversely a compact nonzero directed gap between any pair of retained marks precludes original size collapse. Thus the enlarged class is proper with compact positive-band isolation for marked gap recuts.

The appended fixed-P graph row has odd degree by the original odd fixed-P degree times the complete odd fiber product. The scalar graph shear to fixed X-to-P directed gap works on a compact interior gap band containing the fixed-P graph range: the original X cell closure omits P0, and the added variables are proper there. This gives global odd d_XP for the full new actual marked family on the chosen nonsquare aspect side. The same conclusions hold for whichever finite order refinement is retained with odd degree (refine globally using clopen additivity).

## Protection

Every new T_j strictly lies in int H on ALL released roots, not just at fixed support, since actual Y is wide/interior H, P belongs to H, and T_j is a strict convex combination. It therefore avoids every fixed support point independently of any auxiliary triangle winding. By the three-support obstruction and marked gap colors, all X,Y,Z,T_j have the same protected color, P the opposite. All P-to-T_j gaps are odd, all protected-to-protected gaps even. Refine jointly by the actual support-free cells of the protected markers, preserving oddness. Their common collapse lies in the common closure of those cells, and fixed-P recuts outside that closure can use any remote same-color protected mark. This uses geometric protection (avoidance of hull supports) and does not assert new nonzero winding for every T_j.

With all listed levels there are 2|a|+3 distinct actual marks, on the original actual rectangle and its strict PY diagonal, with all pair distances uniformly bounded below on each compact positive band. The finite number depends on the fixed a; no unbounded insertion is shown. Nor is any selected marker necessarily the nearest actual ray hit to P, since other unselected intersections may exist.

## Equivalent exact midpoint/diagonal chart

The complex fractional map f(z)=(z-P)/(z-Y) sends the circle with diameter PY to the imaginary axis. The other corners of our rectangle are antipodal on this circle; f(X)f(Z)=1, with f(X),f(Z) purely imaginary of opposite signs. Conversely those conditions with strict distinctness characterize the actual rectangle with diagonal PY. In the displayed geometry f(X)=i w/s, f(Z)=-i s/w. Thus the remaining scalar product condition can be written log|f(X)|+log|f(Z)|=0 after the two imaginary-level constraints, and the square is exactly |f(X)|=1. This reparameterization keeps all four actual contacts. The two opposite log-radius sectors may nevertheless stay disjoint and return through whole collapse; no new connection is proved. The extra strict diagonal contacts do not by themselves force an aspect-one rectangle, even at lambda=1/2.

**Scope.** Conditional ordinary geometric degree and compactness, not Lean certification or a proof of the unrestricted conjecture. Gauss derived the complete diagonal insertion and equivalent ratio chart; Erdős independently checked every angular level, endpoint clearance, signed count, product degree and global properness. Remaining issue: obtain a contradictory global invariant or an actual rectangle-only bridge between the opposite aspect classes at positive size.

At paired global (relative to the support-complement arc) components, the two diagonal-marked aspect sectors can be paired at common P by the same product extraction, but their diagonals and markers need not coincide. The exact common-diagonal local countermodel demonstrates even shared full-level markers can coexist without linkage.
