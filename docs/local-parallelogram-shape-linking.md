# Actual parallelogram-only local shape linking

**Local adversarial geometry, not a square-free curve or a global degree counterexample.** Even the actual parallelogram root locus (not just a kite shape deformation) at one exposed P can contain a compact isolated loop, with the exact nonzero split labels, missing square shape and with unit local degree on each of the opposite rectangle and opposite rhombus rays.

## A simple exposed-support curve and actual root loop

Put P=(0,0), e=(1,-1), n=(1,1). Let epsilon>0 be sufficiently small. Use the three local arcs
\[
X(s)=(1,0)+se+s^2n,\quad
Z(t)=(0,1)+te+t^2n,\quad
Y(w)=(1,1)+we+\epsilon^2 n,
\]
with |s|,|t|<=2epsilon, |w|<=3epsilon. Traverse P to X(-2epsilon) by a segment, X with s increasing, then the segment to Y(3epsilon), Y with w decreasing, the segment to Z(-2epsilon), Z with t increasing, and the segment from Z(2epsilon) back to P. This is simple: in coordinates A=x+y,B=x-y the X arc has A=1+2s^2, B=1+2s>0; Z has A=1+2t^2,B=-1+2t<0; Y has A=2+2epsilon^2, B=2w. The two long connectors from X to Y and Y to Z have A strictly between those endpoint A values and opposite strict B signs. They avoid X,Z by the upper bound for those arcs' A values. The two connectors incident to P have B in [0,1-4epsilon] and [-1+4epsilon,0], respectively; they cannot meet the local X,Z arcs except at their corresponding endpoints, and cannot meet the long connectors since their interior A is smaller. All non-P points have A>0. The curve is positively oriented in x,y coordinates (it converges to the positive unit square). Thus P is uniquely exposed.

At fixed P the actual parallelogram residual is
\[
Y-X-Z=(w-s-t)e+(\epsilon^2-s^2-t^2)n.
\]
Its full local zero set consists of the circle s^2+t^2=epsilon^2, w=s+t. This is strictly in the interior of the product of marked local parameter intervals, hence is compact and isolated relative to the full actual root set. The two residual rows have rank two there. All four marks are distinct and uniformly positive-size with the actual positive geometric order.

## Both opposite rectangles and both opposite rhombi

Use shape-defect coordinates
\[
D=|X|^2-|Z|^2,\qquad T=X\cdot Z.
\]
On the circle they are exactly
\[
D=(s+t)[2+(s-t)(4+2\epsilon^2)],\qquad
T=t-s+(s+t)^2+2s^2t^2 .
\]
The bracket is positive for small epsilon, and at D=0 we have t=-s with s=+/-epsilon/sqrt(2). Then T=-2s+2s^4, nonzero with opposite signs at those two roots. Thus there is NO square on the actual loop. Both D=0 rhombi are transverse (D has a simple zero along the circle), one acute-P and one obtuse-P.

More generally the rescaled defect map on (s,t)=epsilon(cos theta,sin theta) converges in C^1, after division by epsilon, to the invertible linear map (2(s+t),t-s) on the unit circle. Its determinant is positive. Therefore the actual defect loop winds once about the missing zero, and each coordinate half-axis has exactly one transverse root for sufficiently small epsilon. In particular the two T=0 rectangle hits have opposite leg ratios, and each rectangle/rhombus half-axis root has actual mod-two degree one in the three fixed-P residual rows (two affine and one scalar shape row).

## Exact label installation

Before twisting, all old n and the six split labels are zero: the marked arcs, connectors and genuine chord-closed loops converge to those of the unit square, staying a positive distance from their respective opposite observers on these local roots. Center a Dehn twist at C=(.8,.8), with inner radius .9, outer radius 1.0, unit turn at the inner end and zero at the outer. For sufficiently small epsilon all three local arcs lie in the pointwise fixed inner disk, and P is outside the outer disk. The whole annular support lies in x+y>0 since dist(C,{x+y=0})=.8 sqrt(2)>1.0. The ambient homeomorphism leaves the exact local geometry and its isolation, rank and square exclusion intact. Old n=0 is unchanged (its true-triangle chords are in the convex fixed inner disk). At P the two split windings alpha,beta remain zero by support. The opposite split arc P-to-X gains one turn about any inner observer Y, and Z-to-P loses one: the annular angle-lift endpoint calculation is the same as in [local kite linking](local-shape-linking-countermodel.md). The fixed straight closing chords do not change. Thus p=1,r=-1 and the genuine split triangle winding sums give a=-1,b=1. A twist of any nonzero integer turn or reversed sign realizes the full prescribed nonzero integer label pattern. Points X,Y,Z are protected.

## Optional full exclusion at this one supporting vertex

The local countermodel alone only excludes squares on the displayed loop. It can also be made a piecewise linear Jordan curve with no positive square anywhere having P as vertex, retaining the local winding loop. Here are the details needed for that stronger pointwise statement.

Replace the two quadratic local graph functions by close continuous piecewise linear convex functions f(s), k(t) with strictly increasing adjacent slopes, and the Y graph by an affine function h(w) close to the constant epsilon^2; restrict to compact domains still containing the desired original circle and a neighborhood of it. The exact local affine equations are now w=s+t and f(s)+k(t)-h(s+t)=0. The latter function is convex, negative at origin, and positive uniformly on the boundary of a compact box containing the old circle. Its compact convex sublevel is bounded and contains the origin in its interior; the zero set is the boundary (a convex function negative somewhere cannot be zero at an interior point of the sublevel). Uniform closeness to s^2+t^2-epsilon^2 puts that boundary in the annulus epsilon/2<sqrt(s^2+t^2)<3epsilon/2. The new defect map on the annulus is arbitrarily close to the original one, which is uniformly separated from zero there by its invertible centered linearization and higher-order estimates. Its winding on the sublevel boundary is thus one, by homotopy to the centered linear map and convexity. This loop has no square and every coordinate half-axis has odd mod-two local degree by the winding/ray intersection law, not necessarily exactly one transverse root. All these properties survive small generic perturbations of the local supporting lines preserving strict adjacent slope inequalities, affine Y graph, domains covering the box, and compact margins. Approximate the remaining twisted curve by a simple finite polyline preserving the specified local graphs and their compact winding loops, via finite subdivisions of the embedded piecewise smooth arcs; simplicity and the relevant compact loop-to-observer separations persist. The two P-incident segments can be kept straight from P, with all other actual points strictly in x+y>0.

To avoid squares at P outside the local loop too, parametrize the polyline by independent nearby supporting line directions and offsets, consecutive vertices being the consecutive-line intersections; the two lines incident to P retain zero offset, and P remains fixed. Remove redundant collinear subdivisions. For the orientation sign q=+/-1, any square with P as a vertex would require the three actual points z, q i z, (1+q i) z on three of these edges, for nonzero complex z. Pull their supporting lines back to the variable z by those three linear similarities. Choose the original finite directions generically so every pair of transformed lines with different (edge,role) indices is nonparallel for each q. This only forbids finitely many angle relations and is possible by arbitrary small perturbation.

A triple involving two occurrences of lines through P has unique intersection zero and cannot give a positive square. Three repeated edge indices would put three noncollinear square vertices on one line, impossible. For three distinct edge indices with at least two independent offsets, the concurrence condition is a proper affine hyperplane of the offsets: hold two offsets and vary the remaining nonfixed one, or first fix any fixed line and one independent offset before varying the other. For exactly two repeated edge indices and a third nonfixed index, the third independent offset likewise excludes one concurrence hyperplane. Finally, when the two repeated indices are a nonfixed line and the third index is a P-incident line of zero offset, intersection of the first two pulled-back lines is the original repeated line's offset times a fixed nonzero vector, since the two directions are nonparallel. Choose the zero-offset line direction also to avoid this vector (finitely many forbidden directions for the finite triples); then no nonzero intersection can lie on it. The remaining case of a repeated P-incident line has intersection zero already. Thus generic directions and offsets avoid the finite union of bad affine hyperplanes and exceptional angle relations, with arbitrary small perturbation. This excludes all positive squares at P, with either orientation. It does not remove squares elsewhere on this Jordan curve. The preserved local parallelogram loop remains an isolated compact degree-one shape loop, with the same winding labels.

## Scope

Euclid's adversarial construction rules out a **purely local** final argument from actual fixed-P parallelogram shape winding, all four odd opposite-ray degrees, exact split labels and pointwise square exclusion at P. It does not have the required global odd XP-gap classification, full fixed-support degree control, or exclusion of squares at every curve vertex. The global coupling remains necessary. Paper-level construction; no Lean topology asserted.
