# A square-free double logarithmic spiral with a principal rectangle at every small scale

**Paper result.** This tests the local conclusion of
[RectangleLocation](../SquarePeg/RectangleLocation.lean), including connectedness,
all four lifted turns and strict long-first ordering. It makes no assertion of a
square-free Jordan curve.

Use radians. Let k=1/100. Pick g in (π/(3k),π/(2k)) and h in (3π/(2k),5π/(3k))
solving cos(ks)=exp(−s), by opposite signs at the ends of each interval. Set

    a = 1/sqrt(exp(2h)−1),  b = 1/sqrt(exp(2g)−1),
    A = 1+ia,  B = ia,  D = −ib,  C = 1−ib.

In particular 0<a<b<1/100. The incoming spiral is A exp((1+ik)t), traversed from
finite positive t down to minus infinity. The outgoing spiral is C exp((1+ik)t),
traversed from minus infinity to finite positive t. Include 0 to join them. Since
B/A = exp(−(1+ik)h) and D/C = exp(−(1+ik)g) by the chosen signs of sine, these
points occur in order A,B,D,C. This is a positively oriented rectangle of long
side 1 and short side a+b.

In radial coordinates the arms have angles k log r + α and k log r + β, where

    α = atan a − (k/2) log(1+a²),
    β = −atan b − (k/2) log(1+b²).

Thus 0<α<.01 and −.02<β<0. The arms miss each other except at the common limiting
origin, and each is injective by radius. Truncate both at radius 2. This gives a
compact simple arc, parametrizable by signed radius. Close positively by the short
counterclockwise circle arc at radius 2 from outgoing to incoming. This curve is
Jordan by the polar description, with the narrow spiral sector on its left (also
the image of a usual sector under the orientation-preserving homeomorphism z ↦ z
exp(ik log |z|), extended at zero). The closing arc is excluded from the
square-free claim.

## No square anywhere on the double spiral

Suppose there is a square. By applying z ↦ λ exp(ik log λ) z with λ positive we
may take the greatest vertex radius to be 1, allowing the two full infinite arms.
For every nonzero point on the arms with r≤1,

    |Im z| ≤ r(.02+k|log r|) < .024,

using r|log r|≤1/e. The vertical width of a square is at least its side, hence its
side is below .048. Every vertex therefore has radius above .93 by the diameter
bound. On [.93,1] both arms, traversed outwards, have tangent angles k log r + α
or β plus atan k, all of magnitude below .04. Every outward chord lies in the same
cone by integration. No three vertices of a square can lie on one arm since they
would supply perpendicular chords. So there are two per arm, forming parallel
sides, since diagonals would also be perpendicular. Oriented outwards, the two
chord vectors must coincide.

For such an outward chord from X to Y, put s=log(|Y|/|X|), in (0,.1). Then

    (Y+X)/(2(Y−X)) = M(s) = (1/2)coth((1+ik)s/2),
    Re M(s) = sinh s / (2(cosh s − cos(ks))).

The derivative has sign 1−cosh s cos(ks)−k sinh s sin(ks), strictly negative since
cosh s cos(ks) ≥ (1+s²/2)(1−k²s²/2)>1. The two side midpoints differ by a
perpendicular vector, so the real parts of their normalized midpoints coincide.
Strict decrease gives the same s, hence identical complex M and identical
midpoints, impossible. This excludes even unordered squares.

## Lift audit

Normalize the forward argument lift L(A,B)=−π. As the second point moves from B to
C the vector from A stays strictly in the left half-plane until C. Indeed from B
to zero the radius is at most a. From zero to D it is at most b. From D to C the
polar angle ranges from −π/2 to −atan b, so the real part increases strictly to 1.
Hence L(A,C)=−π/2, and L(A,D) is between −π and −π/2.

Fix D and move the first endpoint X from A to B. While |X|≥b, the incoming angle
lies strictly between −π/2 and π/2. At radius b it is −π/2+α−β, and at A it is
atan a. Thus D−X has strictly negative real part. For |X|<b, D−X has strictly
negative imaginary part. The two ranges select one continuous argument in
(−3π/2,0), so L(B,D)=−π/2. With B fixed and the second point moving from D to C
the real part of the chord becomes positive, giving the ordinary fourth-quadrant
L(B,C). With C fixed, moving the first endpoint B to D keeps the real part
positive. Hence L(D,C)=0. Finally L(C,A_next)=L(A,C)+π=π/2 by the positive gap
formula. Together with L(A_next,B_next)=π the four signed quarter turns are
genuine. The diagonal lift difference L(B,C)−L(A,D)=π−2 atan(a+b) lies in (π/2,π).

## Connected families

Apply the spiral similarities above to the rectangle with 0<λ≤1. The vertices
retain strict order and the signed turns remain constant by continuity and
discreteness. For every parameter neighborhood of zero choose δ small enough to
contain the entire subarc between the first and last vertices at every 0<λ≤δ. For
each ε>0 restrict λ to [min(ε/2,δ/2),δ]. This gives a compact connected family
crossing the required long-side scales. The aspect ratio is fixed and extreme.
Nothing here proves a nonzero localized degree or a family changing from rectangle
to rhombus.

## Two geometric exclusions

The stronger [connected sweep test](c4-nested-sweeps.md) rules out the spiral tip.
We prove that neither an ordered flat with BD = k AB for 0 < k < 1 nor an ordered
rhombus with angle from AB to BD strictly between 0 and π/2 occurs. Write κ =
1/100 for the spiral rate, reserving k for a side ratio. Since g > 100 and h >
400, the offsets α and β each have absolute value below 10⁻⁴⁰.

Normalize any alleged witness by a spiral similarity so the maximal radius is 1.
Put p=|AB| and let x,y be horizontal and vertical coordinates. Every vertex has
x≥−.001 and |y|<.004 by the radial formula (below radius .001 use the radius
bound). For radii in [.001,1.1] the arm graphs in increasing x have tangent angles
κ log r+offset+atan κ of absolute value <.07. The incoming arm is the upper graph
and the outgoing arm the lower one. The following quantitative facts will also be
used after rotating the x-axis by any angle of magnitude ≤.04 near radius 1.

For points of the two graphs at the same abscissa, increasing the offset c
continuously from β to α strictly increases the ordinate and tangent angle. In
coordinates rotated by φ set θ=κ log r+c−φ. Differentiating at fixed x=r cos θ
gives

    dθ/dc = 1/(1−κ tan θ),     dy/dc = r sec θ/(1−κ tan θ).

In particular the vertical gap is <10^(-38) in the ranges used. The graphs are
strictly convex, with second derivative

    sec²(θ+atan κ) κ/[r(cos θ−κ sin θ)] > .004.

One can extend the arms a little past radius 1 for these comparisons. For the
small-radius graph bounds below it suffices to go down to radius .0009, with the
same second derivative bound (the tangent angle is then still within .07).

### Macroscopic side p≥.1

In either forbidden shape the two vectors AB and BD point in the same horizontal
direction. For a flat this is immediate. For a positive acute rhombus their
lengths are ≥.1, vertical components <.008, and their dot product is positive.
Each of the two long horizontal projections therefore has magnitude >.099. The
remaining vertices B,C are strictly between the abscissas of A,D (for a flat this
uses k>0). At least one vertex has x>.999, so the rightmost endpoint has x>.999.
Also the greatest radius occurs at A or C by the monotonicity along the two arms.
Thus it cannot be D, since its abscissa would then exceed that of the radius-one
vertex by at least .099 for either shape (for a flat the gap D−C has magnitude p,
and for a rhombus the same lower bound holds). Consequently A is rightmost, D
leftmost. In the flat case take X=C. It is between A and D, x_X−x_D>.099 and
x_X≥.49 since C is on the A half of AD. In the acute rhombus take X=B. It has
x_X−x_D>.099 and x_X≥.48, since the two side horizontal projections differ by
<.001 (use p−sqrt(p²−.008²)<.001). Positive orientation puts B strictly above line
AD, and the flat puts C on that line.

But every such X lies strictly below AD. Let T be the tangent to the upper graph
at x_X. Then y_X≤T(x_X), and y_A≥T(x_A) since A is on the upper arm (radius one
occurs at A and the arc cannot run outwards from that maximum). For x_D≥.001 the
curvature bound gives y_D≥T(x_D)+.002(.099)²−10^(-38)>T(x_D). For x_D<.001 its
radius is <.002 by the polar formula. At the tangent point, writing θ for the
upper polar angle, the intercept is −r sin(atan κ)/cos(θ+atan κ)<−.0047. The slope
has magnitude <.07, so T(x_D)<−.0045<y_D. This is the contradiction.

### Small side p<.1

All four points have radii >.8 by the diameter bound. Each arm is a strictly
convex graph with outward tangent angle of magnitude <.02. If three successive
points A,B,D are on the incoming arm, their oriented turn is strictly negative by
strict convexity, excluding either target. If B,D,C are on the outgoing arm then
BD and DC are nearly parallel and codirected, so AB=−DC has negative dot product
with BD. The all-one-arm cases are included.

The only remaining split has A,B incoming and D,C outgoing. Rotate the horizontal
axis to the common outward vector BA=DC. Its angle has magnitude <.02. The two
equal horizontal chords then occupy intervals [x_B,x_A] upstairs and [x_D,x_C]
downstairs, with x_B>x_D because AB has positive dot product with BD. The upper
graph has strictly greater slope than the lower graph at equal x by the offset
derivative, and its derivative is strictly increasing. Integrating over equal
lengths with the upper interval shifted strictly right yields a strictly larger
rise upstairs. Both rises are zero, impossible.

## Consequence

The similarity copies of the displayed rectangle satisfy the rectangle-only
condition on the arc. If the full nested sweep condition held there, the lower
equal-side witness would either have physical angle in (0,π/2) or be connected to
the rectangle through a positive flat, by
[SweepExits](../SquarePeg/SweepExits.lean). Both are impossible. Thus the
additional angle tests distinguish the spiral from a possible site of the stronger
collapse. This argument does not control arbitrary embedded arcs.
