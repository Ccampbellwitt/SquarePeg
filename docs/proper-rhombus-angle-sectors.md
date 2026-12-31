# Proper rhombus aspect sectors from the narrow-right retarget

**Conditional paper degree**, independently audited. Start from the complete fixed-\(P=P_0\) degree-one inner and beyond diagonal marker rows of [narrow-right rectangle retarget](rectangle-narrow-right-retarget.md), with the same remote uniquely exposing support, genuine cyclic order \(X,Y,Z,P\), fixed protected true cells, six genuine split labels \(a=-b\ne0,p=-a,r=a,\alpha=\beta=0\), and
\[
w_Z=\operatorname{wind}(X\to Y+YX;Z)=0,\qquad
w_X=\operatorname{wind}(Y\to Z+ZY;X)=0.
\]
Do not transport the old \(n_Y\) during deformation. These are complete actual marked rows, not projected fiber bits, and no completeness of the Y-cell fiber or same-cell condition is needed here.

## Fixed-support angle boxes

Put \(v=X-P,u=Z-P\). Work in four real variables (three actual parameters of X,Y,Z and the scalar \(\lambda\)), with three real residuals
\[
Y-P-\lambda(v+u)=0\quad\text{(complex)},\qquad
|v|^2-|u|^2=0,
\]
positive \(\lambda\), and \(\det(v,u)>0\). Retain the exact order, cells and winding labels above. Write \(s=|v|=|u|\) and \(g\in(0,\pi)\) for the positive angle from v to u. At \(g=\pi/2\) these are precisely the narrow-right marked rows with \(Q=P+v+u\), Y on the positive bisector at \(Y=P+\lambda(Q-P)\). The degree comparison is the graph change \(L=1/\lambda\) (valid on the compact positive floors below) and multiplication of the affine residual by the nonzero factor \(\lambda\); appending \(v\cdot u=0\) gives the equal-leg orthogonal row of the prior result. At \(\lambda=1\) these are exactly actual rhombi, with four distinct vertices and opposite equal sides. Elimination of the appended \(\lambda-1\) row gives the ordinary three real rhombus equations in three actual parameters. All comparisons needed here are mod two.

Use three boxes:
- \(g\ge\pi/2,\;\lambda\ge1\);
- \(g\ge\pi/2,\;0<\lambda\le1\);
- \(g\le\pi/2,\;\lambda\ge1\).

Remote fixed X,Z cells imply \(s\ge\delta>0\). Since P is uniquely exposed, some common strict supporting normal has a uniformly positive inward projection on v and u (compact remote cell closures). With the diameter upper bound this forces \(g\le\pi-\epsilon\) for a fixed \(\epsilon>0\) in all three boxes. Consequently
\[
|u+v|=2s\cos(g/2)
\]
has a positive lower bound, and \(\lambda=|Y-P|/|u+v|\) an upper bound. In the inner box a sequence with \(\lambda\to0\) would make Y collide with P while the complementary cyclic arcs Y-to-P and P-to-Y contain respectively remote Z and X; injectivity and inverse Jordan continuity make this impossible. In the low-angle beyond box, \(g\to0\) would give X,Z tending to the same C distinct from P. After a subsequence \(\lambda\to\lambda_*\ge1\); the equation forces \(Y\to P+2\lambda_*(C-P)\), different from BOTH C and P. This is again impossible: one of the two directed parameter gaps of coalescing X,Z must tend to zero, yet the two complementary arcs contain remote Y and P. Thus no positive-band angle-zero or angle-pi escape and no vanishing marker coefficient, folded parameter order or hidden partial collision.

At positive angle and positive \(\lambda\), both P-split triangles are genuine, with signed areas proportional to \(\lambda\det(v,u)\). Y is off the rays PX,PZ; X and Z cannot equal Y or P. The old observer chord closures defining \(w_X,w_Z\) remain valid even at \(\lambda=1/2\), when Y is the strict midpoint of XZ. Therefore all retained labels are locally constant, and the nonzero split windings protect X,Y,Z from support-cell walls. The compactness estimates supply all artificial box ends and clear their boundaries uniformly. No restriction by an arbitrary root choice is used.

The only designated faces are \(g=\pi/2\) (odd input, by the appropriate inner or beyond row) and \(\lambda=1\). Their intersection is a positive square, excluded under the working hypothesis. Ordinary localized mod-two boundary balance therefore makes the complete rhombus face \(\lambda=1,g>\pi/2\) odd from **either** high-angle box, and \(\lambda=1,g<\pi/2\) odd from the low-angle beyond box. The two high-angle boxes have exactly the same complete rhombus exit. No degree comparison between incomplete selected marker fibers is required.

## Global release and properness

Vary P as an actual boundary parameter, retaining precisely the four actual marks and the same exact order, cells, genuine split labels and old zero observer labels. The residuals are now
\[
Y-P-(X-P)-(Z-P)=0\quad\text{(complex)},\qquad
|X-P|^2-|Z-P|^2=0.
\]
Keep \(\det(v,u)>0\) and separately \(v\cdot u>0\) and \(v\cdot u<0\). These are the acute-P and obtuse-P actual nonsquare rhombus classes. No old marker coordinate or square-completion sign is retained. At \(\lambda=1\), Y lies outside the triangle ZPX, so \(n_Y=p+r=0\) by splitting the old Z-to-X chord loop and its straight triangular correction. Thus the rhombi also have exactly the original rectangle's old n=0 and split labels.

Every positive rhombus has all four side lengths equal to s. To check properness in a positive side band, let \(s\ge\epsilon_0>0\) along a converging sequence. If \(g\to0\), X,Z coalesce but Y,P remain distinct from their common limit by the parallelogram equation; both complementary arcs then contain remote marks, impossible. If \(g\to\pi\), Y,P coalesce but X,Z are remote from them, again impossible by complementary arc order. These arguments do not require P to remain supporting. Thus no positive-side partial collision; the square-exclusion assumption precludes crossing the right-angle boundary, and all genuine labels and cells stay clopen. As \(s\to0\), all four vertices necessarily coalesce uniformly in geometry (each pair distance at most 2s) and hence in parameter. Therefore closed positive size and directed-gap bands have compact isolation exactly as in the rectangle argument.

Each complete released rhombus class has its odd fixed-\(P=P_0\) row. The retained remote X-cell gives a compact actual X-to-\(P_0\) directed-gap graph strictly between 0 and 1. Homotope that graph row to any constant directed gap on an enclosing compact band; all end signs agree and properness clears the other walls. This gives global odd \(d_{XP}\) on BOTH actual rhombus angle classes. All X,Y,Z protected, P opposite color by the marked gap theorem. In particular every P outside the common closure of those three fixed cells has an odd fixed-P row, and positive uniform floors on compact parameter intervals there. The compact paired-carrier product/separation argument for rectangles applies also to these two rhombus factors, or to one rectangle and one rhombus factor. It shares only P, not an entire diagonal or side. In the distinct-cell case the two-ended total-collapse argument for directed adjacent cells still applies.

Scalar geometric identities on equal-leg vectors:
\[
(u+v)\cdot(v-u)=0,\qquad
|u+v|^2-|v-u|^2=4u\cdot v.
\]
For \(u\cdot v\ge0\), \(|u+v|^2\ge2s^2\). Thus these rhombus sectors are opposite diagonal-length sectors and the strict angle split is the actual square-exclusion wall.

**Scope and next step.** Euclid developed the angle deformation; independent retarget auditor and Lead checked compactness, genuine winding labels and degree graphs. Ordinary paper geometry and degree, not an unrestricted theorem or Lean verification of the topology. This transfers complete odd actual rectangle-derived rows to both complete opposite nonsquare rhombus angle sectors. It preserves positive size and all actual marks, but does not connect the opposite sectors, the rhombi to rectangles by a square-preserving shape path, or identify their original joint degree. Pairing at P alone is insufficient. The full global shape/topological coupling remains OPEN.
