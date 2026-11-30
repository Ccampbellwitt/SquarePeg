# Opposed coils: a counterexample to eliminating hidden concentration by annular topology alone

## 1. Statement and scope

There are shrinking rectifiable Jordan sectors bounded by two horizontal (in collar terminology, not literally straight) arcs and two straight bridges, with the following properties:

- their diameters and enclosed areas tend to zero;
- the two bridge lengths tend to zero;
- both complete horizontal signed-action increments tend to zero;
- one horizontal primitive has a positive excursion bounded away from zero and no negative excursion of comparable size, whereas the other has a negative excursion bounded away from zero and no positive excursion of comparable size.

In fact these sectors can be realized between two nested sequences of inner and outer rectifiable Jordan approximations of the SAME fixed rectangle. These are not the canonical conformal levels of that rectangle. This is an explicit counterexample to eliminating the incompatible-range alternative of PR112 using annular topology, small area, or uniform convergence of arbitrary nested approximations alone. It is not a square-free curve, a counterexample to PR110/111/112, or a counterexample to the Square Peg Conjecture.

## 2. The action of one paired coil

Use the paired affine coil from PR100, centered initially at zero with outer radius R>0 and integer N>=1. Set b=3R^2/(8*pi*N). The incoming track, traversed in increasing angle theta from 0 to 2*pi*N, has squared radius R^2-b*theta. The outgoing track has squared radius R^2-b*phi-b*pi for -pi<=phi<=2*pi*N. The two inner endpoints are joined by a radial segment along the positive real ray.

Traverse the full coil from its left endpoint -R to its right endpoint +R: first the outgoing track in increasing phi from -pi to 2*pi*N, then the radial connector, then the incoming track in decreasing theta from 2*pi*N to 0. Each track is embedded, the two are disjoint because equality of squared radii would force their lifted angles to differ by a half-turn rather than an integer turn, and the radial connector meets the tracks only at its endpoints (the positive-ray return radii are strictly interleaved). All radii are positive, since R^2/4-b*pi>0 for N>=2. The coil lies in the disk of radius R, with only its left and right endpoints on that disk's boundary.

For the centered signed area form lambda_0=(x dy-y dx)/2, the action on a polar track is one half the integral of squared radius against the lifted angle. The first track contributes the positive amount
  A_out=(2*pi*N+pi)*(5*R^2/4-b*pi)/4.
The radial connector contributes zero. The second track contributes the negative amount -A_in, where
  A_in=(2*pi*N)*(5*R^2/4)/4.
Both formulas are exact integrals of affine squared-radius laws. Direct expansion using 8*pi*N*b=3*R^2 gives
  A_out-A_in=pi*R^2/8-b*pi^2/4.
For N>=2 this is positive and at most pi*R^2/8. Indeed b*pi<=3R^2/16, giving a positive lower bound. Thus the action primitive, normalized to zero at the left endpoint, increases monotonically to A_out, is constant along the connector, and decreases monotonically to a nonnegative terminal value of order R^2. Its entire range is [0,A_out].

Take R_n=8^(-n-1), N_n=R_n^(-2) (a positive integer). Then A_in=5*pi/8, A_out>=5*pi/8, and the complete coil action tends to zero. Reflection across the real axis reverses the sign of every centered integral while keeping the same endpoints and disk.

## 3. A shrinking sector with incompatible ranges

Suppress n. Translate the positive coil to center (0,-3R), and the reflected negative coil to center (0,+3R). Extend each at both ends by straight horizontal segments to the respective endpoints at x=-2R and x=2R, so the two horizontal arcs run left to right. Their disks of radius R are disjoint. Join their left endpoints by the straight vertical bridge at x=-2R, and their right endpoints by the straight vertical bridge at x=+2R. The four pieces form a simple piecewise smooth Jordan loop: each coil is simple, each meets its extensions only at the prescribed endpoints, the upper and lower arcs are disjoint, and the bridges meet the horizontal arcs only at their respective endpoints. The boundary and its bounded interior lie in the disk B(0,5R), by convexity. Thus the sector area is at most 25*pi*R^2. The bridge lengths are 6R.

For the horizontal arc primitives use the common area form lambda_0 centered at the origin of the sector, rather than at each coil center. Translating the center vertically by y_c changes the primitive between endpoints by -y_c*Delta x/2. All horizontal points have |Delta x|<=4R from their left starting endpoint and |y_c|=3R. Hence the difference in primitives from this change of center is at most 6R^2, uniformly on each whole arc. Relative to its own center, the straight horizontal extensions contribute zero, and the primitives retain their monotone-then-reverse ranges above.

Consequently, if U and V denote the common-centered primitives from the left endpoints, their ranges satisfy
  U>=-6R^2 everywhere, max U>=5*pi/8-6R^2,
  V<= 6R^2 everywhere, min V<=-5*pi/8+6R^2.
Their terminal values have magnitude <=(6+pi/8)*R^2. Both oscillations are eventually greater than a fixed constant c=1, but neither c/4 nor -c/4 lies in both ranges once 6R^2<c/4. The complete increments, bridge actions, and the area of the sector all vanish in the limit. This realizes precisely the incompatible-range alternative of PR112.

The same holds for the usual form y dx with signs reversed: lambda_0+y dx=d(xy/2), and the endpoint correction on this disk is O(R^2). Changing the center to another point of the disk likewise only adds a uniformly O(R^2) endpoint correction.

In particular, the selected high-positive and high-negative action points force every confined simple crosscut to the opposite horizontal arc to have length at least c/(20R) for sufficiently small R by PR112's bound with containing radius 5R. The sector geometry is not merely an artifact of a large bridge: the two original bridges are straight and short.

## 4. Realization on a fixed uniform limit, with nested approximations

Let Gamma be the positively or negatively oriented boundary of the rectangle [-1,1] x [-1,0]. Use clockwise orientation so its top edge is traversed from left to right. Start with the boundaries of two homothetic rectangles about center (0,-1/2), with scaling factors 1-6R and 1+6R respectively. Their top edges lie at heights -3R and +3R. The lower (inner) rectangle is strictly contained in the original rectangle and the upper (outer) rectangle strictly contains the original rectangle.

Replace the portion -R<=x<=R of each top edge by its corresponding coil from Section 3. Each coil lies in a disk with x extent [-R,R] and y extent [-4R,-2R] or [2R,4R]. The top edge outside that interval and the other three rectangle sides remain unchanged. For the chosen R_n<=1/64 the coils do not intersect the other rectangle sides or the unmodified top edge except at the designated endpoints. The modified boundaries are rectifiable Jordan curves. They enclose the same regions as the unmodified rectangles outside the modification disks: the curves are homotopic relative to their common outside portions by a homotopy confined to the disk, so winding numbers agree outside the disk. In particular the inner curve lies strictly inside Gamma's bounded interior, the outer curve encloses Gamma, and the two modified curves are nested. Their between-level annulus contains the sector of Section 3, bounded by the two vertical bridges at x=+-2R. Each bridge lies strictly between the curves except at its endpoints, since it avoids both modification disks and the other rectangle sides.

The choices R_(n+1)=R_n/8 also give nesting within each sequence: each next inner top modification lies strictly above the entire previous inner top modification, and each next outer top modification strictly below the previous outer top modification. Their respective unchanged side and bottom positions are strictly nested by the homothety factors. More explicitly, all points of the previous inner boundary have y<=-2R_n, all points of the next inner top edge and modification have y>=-4R_(n+1)>-2R_n, the previous inner boundary is horizontally strictly between the next inner side edges and strictly above its bottom edge. It lies in the next inner rectangle outside the next modification disk, so the winding argument above puts it in the next inner domain. The analogous reversed containment holds for the outer sequence: the next outer curve lies below the previous outer modification disk and strictly within the previous outer rectangle on its other sides. By Jordan separation these are nested domains. Both sequences tend to the same fixed Gamma.

Uniform convergence as parametrized embeddings follows by parametrizing the three unmodified sides and the top edge portions according to the nominal original rectangle parameter under homothety, and replacing the small parameter interval corresponding to the coil by an orientation-preserving homeomorphism onto that coil. This is continuous at the endpoints. The homotheties approach the identity uniformly, and the entire replaced parameter interval and its physical image have diameter O(R_n) about the top midpoint. Thus the parametrization error tends uniformly to zero, regardless of the winding count. The marked bridge endpoints have nominal parameters tending to the same top midpoint. The sectors therefore occur in nested approximations of a fixed curve, not only in unrelated isolated disks.

This does not assert that the approximations are the canonical conformal level curves of the fixed limit. Indeed the limit is a rectangle, for which the regularity criterion is satisfied. One could round the finitely many corners of each approximating curve with arbitrarily small uniform position and primitive errors while keeping the two vertical bridges in unchanged straight portions; the exact rectifiable construction suffices for the counterexample, and no smoothing theorem is needed here.

## 5. What this rules out and next step

Area matching of complete grid increments does not control primitive oscillation within grid pieces, even on nested approximations of the same fixed curve with short crosscuts. The explicit opposite excursions show that adaptive refinement to equal signed primitive values is not always possible in generic collar sectors. No argument that uses only the geometry verified above (nestedness, small sectors, small complete increments, small original bridges, uniform convergence to a fixed Jordan curve) can universally exclude the incompatible-range configuration.

The remaining global question must exploit the ability to select better approximations, or special analytic structure of canonical conformal levels, such as distortion estimates, conformal energy distribution, or a new relation between action concentration and square configurations. The construction does not show that the incompatible geometry is unavoidable for any fixed Jordan curve; the fixed rectangle obviously admits well-behaved approximations and exact squares. It neither contradicts the mixed-side Liouville regularity criteria nor establishes a counterexample involving canonical levels.

Lean declarations in ArcDistortion.lean verify the exact scalar action difference, the constant inward action, the centering budget and the incompatible threshold test. The planar construction, nesting, primitive integrals and comparison to earlier paper results remain paper-level and require independent review. No novelty claim or general Square Peg solution is made.
