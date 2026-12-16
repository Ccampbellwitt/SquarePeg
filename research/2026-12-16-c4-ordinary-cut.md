# C4 · Cutting the actual-sign count at an ordinary point

**Paper result.** Use the conventions of [the actual-sign count](2026-12-15-c4-actual-sign-parity.md),
first with linear order ABC. In particular B is the acute middle
parameter. We give a way to subdivide that count without smoothing
a singularity. It uses a displacement at the new cut if there are
genuine triangles on the cut. The restriction on an integer below
matters even when both axes have strict ordinary signs.

## 1. Statement

Write A=γ(a), B=γ(b), C=γ(c), a<b<c in a short lift. Put

    α=(1+i)/2, β=(1−i)/2,
    A*=B+α(C−B), Q*=B+β(C−B),
    G=ρ(A*), H=ρ(Q*),

where ρ is positive in the left domain. The original equation
C−A−i(B−A)=0 is equivalent to A=A*. At a root H gives the
missing sign. Here a count without sign means adding the two
signed-part degrees with their original degree orientations.

At p translate γ(p) to zero. Let F(t)=γ(p+t)−γ(p) be the outgoing
arm. The one ordinary condition needed for a new cut is

    αF(t) lies in the closed left domain for every small t>0.

In particular it holds if G≥0≥H on both incident axes. Let d be
the integer specified in §2. All count assertions below are at
sufficiently small **fixed positive acute gap** c−b and for a
fixed vector of all three winding labels. We allow the two endpoints
of the b interval in either spatial order.

* Between two ordinary cuts with the same d, the count without
  sign is zero, using the displacements in §3.
* Between this cut and a supporting cut of the type in #229, the
  count without sign is zero if d=0. More generally, for d>0 this
  holds except possibly for n_B in {1,…,d}, and for d<0 except
  possibly for n_B in {d+1,…,0}. No restriction on n_A,n_C is
  required. The supporting cut has an interior disk for n_B≠1
  and an exterior disk for n_B=1.
* Hence in the applicable cases the two actual-sign degrees
  on the new piece are equal modulo two, with the boundary
  convention of §3. At a contact on the new cut the two
  unperturbed pieces need not even have defined degrees.

The winding integers here are computed in the orientation in use.
For CBA reverse the parametrization, negate the three winding
integers (each loop reverses), and use the new left side. The
incoming ordinary assumption on the original increasing diagonal
gives the required condition, since the old H prediction on this
axis becomes the new A*. If the original cuts are retained, use
the general support criterion in §4 with the actual winding m
about the center in the new orientation. The explicit exceptional
sets above are for the positively oriented original ABC convention.

## 2. The angular correction

For small t connect F(t) to αF(t) by a path in the open left side
except possibly at its endpoints, in a fixed small oriented
Schoenflies chart about zero. Neither endpoint is zero. The change
of argument about zero is

    45° + 360° d.

This defines d independently of the path. In chart coordinates
the closed upper half of an open rectangle with its middle boundary
point removed contracts to an interior point by straight segments.
The same contraction gives local continuous choices of paths as
t varies, so the integer is constant. Allowing other boundary
contacts along a path in that punctured upper half does not change
the answer.

For example at a first radius hit F_r with lifted angle f_r, put
s=r/√2. With e_s the incoming first-hit angle normalized by
f_s<e_s<f_s+360°, the cap test gives

    f_s ≤ f_r + 45° + 360° d ≤ e_s.

Indeed use the outgoing arm from F_r down to F_s and then a path
from F_s to αF_r pushed into the left domain via the tip, using
the outgoing arm and its α image. The latter portions before the
push lie in the closed left cap at radius s by the first-hit
argument of [the straddling note](2026-12-15-c4-straddling-diagonals.md).
For the angle computation the pushed path may be kept in that cap
except arbitrarily near its two ends. More explicitly, trim a
small parameter neighborhood of each end. The remaining compact
pieces before pushing are strictly inside the disk, so their
left pushes cannot cross the crosscut and stay in the cap, since
they pass near the tip on its left. Join to the endpoints inside
small relative cap neighborhoods there, possible by a Jordan chart
for the cap. The modifications near the ends give the same argument
change by local lifts there. In the cap the change equals that
along the counterclockwise circle arc from F_s to αF_r by simple
connectedness after removing the boundary point zero. This proves
the formula, including endpoint equality. This angle calculation
does not assert that the circular arc avoids later returns of Γ.

The ordinary condition by itself does not force d=0. Take
F(r)=r exp(i c log r), E(r)=−F(r), with c log√2=2πN for any
integer N, joining the outer ends along the counterclockwise
semicircle from F to E. Untwisting by rotation through −c log r
shows strict ordinary signs on both axes. To reach αF(r) follow
F to radius r/√2 and rotate 45° there. This gives d=−N. The
example concerns the axis condition only.

## 3. A displaced degree and an avoiding path

Work on b between the two cuts, with c=b+g and a=b−t,
0≤t≤δ. Fix δ small enough to keep the relevant short arcs in
their charts and to apply any support tests below. Then choose g
sufficiently small. The face t=δ stays uniformly away from A=B
by compactness and injectivity. The face t=0 has A=B. In the
interior all three parameters are distinct.

At each ordinary cut push A* a sufficiently small positive height
in the oriented Jordan chart. Extend the displacement continuously
over b, tapering to zero off disjoint small neighborhoods of the
ordinary cuts. Use the actual unshifted H for sign separation.
The displacements can be arbitrarily small **at the fixed gap**.
At an ordinary cut the new target is in the open left domain, so
cannot equal A. At a support cut it is unchanged. At fixed gap
compactness and square exclusion protect the signs on all roots
under sufficiently small displacements. They also protect the
original winding labels, using the loops of #229 on the nearby
triples, still noncollinear. Thus each selected part has degree,
constant for all sufficiently small positive push heights by a
homotopy of the pushes. The same convention on both sides of a cut
makes the two counts additive. Indeed the full degree before
splitting is unchanged by the displacement, and the displaced
equation has no root on the new cut.

We shall change g to a continuous positive function g(b) with
small first-hit gaps at the ordinary cuts. This auxiliary change
is made only to compute the count without sign. Interpolate the
gaps linearly and make the pushes small enough for this whole
compact positive range. The same boundary protection applies
throughout. In particular the gap is bounded below during this
one comparison. Every gap used can be made as small as needed.
The exclusion on t=δ holds uniformly.

At an ordinary endpoint b let B be the origin temporarily and
C=F_r a first hit of radius r. We need a path of targets from
the pushed αF_r back to F_r missing the incoming arm and zero.
In units of F_r its modulus must be strictly below 1 until the
final point. Here is a construction. Take t₀ just before the first
hit. Follow the pushed α image backwards to the pushed origin,
then the pushed outgoing arm to the pushed F(t₀). Remove the
push there and follow the outgoing arm to F_r. The pushed parts
are in the open left domain by the ordinary condition. The last
parts avoid the incoming arm by injectivity and chart separation.
Before pushing, the compact portion through F(t₀) has a strict
radius margin, so a small enough push preserves that margin.
The remaining arm has strictly smaller radius until its first hit.
This uses no control on the incoming arm's returns. In units of
F_r the argument lift beginning near 45° ends at −360°d, by
reversing the path of §2 with the short push at αF_r included.

## 4. Retaining the three labels

Write R=(A−B)/(C−B) and write Z for the moving target in the
same coordinates. Initially Z is the displaced A* in these units,
arbitrarily close to α. Move it continuously to 1, never zero,
and with |Z|<1 until the last time. On the ordinary sides use
the paths just constructed. Their argument lifts starting near
45° have identical final values if their corrections agree.

On a support side of winding m use a path from α to 1 with
argument varying linearly from 45° to −360°d and modulus varying
linearly from 1/√2 to 1. To see when a root can occur there,
let T be the argument change about B along the positive long
arc from C to A avoiding B. This is a continuous real lift of
arg R. At an original triangle T=45°+360°n_B. At a support cut
one has for **all** these short triples

    |T−360°m| < 270°.

Indeed take the disk center direction as angle zero. Each endpoint
vector A−B and C−B has angle strictly between 45° and 315°
if both are shorter than the disk radius, by the disk inequality
2x·center≤|x|² after translation. Close the long arc by the two
radial segments to B with a small circular detour there in this
angular interval. The closing path avoids the ray toward the
center and changes angle by the difference of the chosen endpoint
angles. The long arc avoids the segment from B to the disk center.
Thus the winding at B equals that at the center, which equals m
by replacing the closing path inside the ball of the support
radius by the short curve arc. This proves the bound.

On a root of the moving equation the difference between T and
the moving argument lift is 360°n_B for the continued label.
Consequently the support side is protected whenever m lies
strictly outside the closed interval between n_B and n_B−d.
Indeed the moving T stays at distance at least 315° from 360°m
in that case. For m=1 when n_B≠1 and m=0 when n_B=1,
this proves the listed cases except d>0, n_B=d+1. Here m=1
equals the second endpoint. Insert an exterior support cut strictly
between the interior support cut and the ordinary cut. Such contacts
are dense by taking nearest boundary points from the exterior.
Fix this additional cut before choosing the small gap threshold.
On the piece between the two support cuts use endpoint paths with
d=0 at both, permissible since n_B≥2 differs from both 0 and 1.
On the piece between the new cut and the ordinary cut the interval
[1,d+1] excludes m=0. The construction below therefore applies
on each piece. The original selection misses the inserted cut by
the support test, and the ordinary displacement can be confined
away from it. Excision reassembles the two zero degrees.

Interpolate the two endpoint paths over b as follows. Work in
logarithmic modulus and lifted angle. To accommodate the exact
initial data, first straighten the displacements near the start
of the paths by the following explicit extension. Let P(b) denote
the initial log coordinates, P₀,P₁ their endpoint values, and
L₀(t),L₁(t) the two endpoint paths in those coordinates. With
x the affine fraction of b in the interval, put

    L(b,t) = (1−x)L₀(t)+xL₁(t)
             +(1−t)[P(b)−(1−x)P₀−xP₁].

Here t denotes homotopy time only. Replace the logarithmic modulus
coordinate by its minimum with
the maximum of −η(1−t) and the two side log moduli at time t,
for η>0 small enough that the initial data are unaffected. This
bound is strictly negative until time 1 and
zero then. The angle coordinate is unchanged. Exponentiating gives
the required target, uniformly bounded by 1 in modulus. Thus the
outer face a=b−δ remains protected and the face a=b cannot meet
the target.

For clarity, keep all winding labels even when a moving target
passes through a collinear configuration. The three changes of
argument about B, C, A along their respective arcs are continuous
real lifts. Their corresponding directions in normalized coordinates
are the directions of

    R,     1/(1−R),     (R−1)/R,

respectively. This follows by taking the final endpoint vector
divided by the initial one, in order C to A, A to B, B to C.
On the target path use Z in these three expressions. The first
has the argument lift already chosen, the second has the negative
principal argument of 1−Z, and the third has lift
180°+arg(1−Z)−arg Z. At α the three lifts are 45°,45°,90°,
precisely the short changes reversed in closing the arcs. Thus the
differences in full turns recover all three #229 labels initially,
also at nearby displaced roots. These differences are continuous
integers on the root set before final time. At final time the
target requires A=C, impossible by the parameter ranges and
injectivity. Compactness gives an entire final neighborhood free
of roots, so the singular expressions at Z=1 cause no issue.
The continued labels therefore give clopen localization throughout.
Homotopy invariance gives zero degree for the selected labels.
Normalization of the equation multiplies by a nonzero complex
factor depending continuously on b with a continuous logarithm
on this interval, so it preserves the zero conclusion.

## 5. A one-sided consequence at the actual-sign limit

Suppose a selected ordinary p lies strictly inside a sufficiently
fine odd bin of #229 in the ABC convention. Suppose d and the
chosen n_B satisfy the support criterion. Split the bin at p with
one common upward push. By §4 each piece has equal sign parities,
and by the [acute-gap comparison](2026-12-15-c4-linked-diagonal-classes.md#4-a-second-choice-retaining-opposite-actual-signs)
their sum has odd parity for each sign. Thus **one punctured side
carries both odd degrees** at this gap. In particular it is not
possible for the two displaced counts to be supported solely on
opposite sides. The side can be kept for an interval of small
positive gaps by the compact positive-slab argument of §3.

Assume further H≤0 at B=p on the outgoing axis. Then one gets
**strict samples of both types on the same punctured side**:
G<0<H and G<0 with H<0, in both cases for the original predictions
at the fixed gap. In fact the two nonzero localized degrees of the
displaced equation give opposite-side crossings for the displaced
prediction in the b variable, retaining the specified H signs.
To justify this last step, project the selected roots to b. Each b
has at most one a, so the projected set is compact and disjoint
from the projections of all other roots. Cover by finitely many
disjoint closed intervals with endpoints off the projection of all
roots, retaining the strict H sign and with no intersections with
Γ outside the permitted a interval. This is possible by compactness,
injectivity, and the strict margins at t=0,δ. In detail first take
a small neighborhood about each projected root in which all
intersections of the displaced prediction with Γ have their unique
parameter in the permitted open interval. Use a finite subcover,
exclude projections of other roots, and merge overlapping intervals.
The endpoints can be chosen off all roots by compact separation
of the projected selection and its complement within the root set.

On one such interval the degree is odd. Extend the a variable to
the full circle there by excision and cut at a parameter outside
the short chart. The two cut edges cancel in the winding of the
difference map on the boundary. Its other two edges give the
difference of the windings of Γ about the displaced endpoint
predictions. Thus these predictions are strictly on opposite
sides. The strictly right sample remains strictly right before
the upward push, and H is unchanged. This gives the asserted
strict samples. In the positive H selection the same odd
degree persists **without any displacement**. Indeed at p
the inequality H≤0 and square exclusion preclude a limiting
contact of that selection. Compactness at the fixed gap thus
allows the homotopy back to zero push for this part alone.
Repeat the interval argument without displacement to obtain
a strict G crossing with H positive on the entire interval.
In the negative selection a limiting contact can lie on the cut.

Now assume the single-label regime, with the fourth-quadrant
samples normalized to angles in (−1,0) in quarter turns. Suppose
there are no opposite strict tests in either direction, allowing
all orders. The row and column bounds [−3,2] follow from density
of those samples as in [the moving-anchor proof](2026-12-15-c4-moving-acute-anchors.md#7-both-endpoint-directions-at-a-change-of-label),
since exiting either end strictly crosses opposite signs.
The strict unshifted G crossing with H positive must cross
level 1. Level −3 is a strip endpoint and cannot be crossed
strictly. In particular there is an angle >1 on the selected
piece. This uses the crossing: a lone sample G<0<H could also
have angle in (−3,−2). The strict G<0 and H<0 sample has
angle in (−2,−1). Let U and V be the open sets of starts with some
angle >1 and <−1 respectively in this chart. They are disjoint
by the opposite-test prohibition. On U every row stays ≥−1.
On V every row stays ≤0: otherwise a passage from below −1
to above 0 crosses −1 and 0 strictly. Both sets thus accumulate
at p from one and the same punctured side, by taking a subsequence
of shrinking odd bins. This rules out a simple separation with U
entirely on one side of p and V entirely on the other.

These conclusions do not yet give a strict negative crossing at p
or exclude interleaved start sets on one side. The argument also
does not cover a selected limit which is already an endpoint
of every fine bin. No full diagonal match or square is proved.
