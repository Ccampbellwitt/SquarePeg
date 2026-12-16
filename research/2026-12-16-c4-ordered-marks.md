# C4 · Ordering the elegant marks on the earlier arc

**Paper calculation.** Let Γ be positively oriented. Normalize an
elegant triangle so Q=0, C=1, B=i occur in that cyclic order.
Write A=1+i and assume A is off Γ. Use

    P(t)=1+it,        D(t)=t(1+i),        0≤t≤1.

Retain only elegant contacts with the indicated mark, as in
[the elegant slit](2026-12-16-c4-elegant-slit.md). For two marks
we require each four-point restriction separately. No isotopy
fixing both marks simultaneously is assumed.

Take Y on the open positive arc C to B. Test **forward from Y to B**.
Suppose there is a point Y₀ on that arc such that

* the closed subarc between Y and Y₀ misses the entire closed
  normalized square, and
* a simple proper ray from Y₀ into the exterior meets Γ only at
  Y₀ and misses the square.

For each test use signed intersection of the arc against the directed
test segment, the determinant of the ordered columns (arc velocity,
test velocity) at a transverse hit. Thus a P crossing from right to
left has sign −1 with this determinant. In this note **negate**
that determinant sign on both segments, so a P crossing from right
to left has sign +1. Equivalently take degree of arc point minus
test point, in coordinates (arc parameter, test parameter).
Let m denote the resulting signed elegant P count. Then

    m ∈ {0,1},        signed elegant D count = m,
    signed ordered count (P before D) = m,
    signed ordered count (D before P) = 0.

Ordered counts use the product signs with the two equation blocks
and their pairs of variables in the same order. These are degree
statements, so zero does not exclude individual occurrences.

## 1. Why the far endpoint can be replaced

Only the part common to the two arcs starting at Y and Y₀ meets the
tests. Excision therefore preserves all four counts. No access to
the exterior at Y is required.

For the application to physical triangles of leg L tending to zero,
assume |CY|=e with e fixed positive. Take Y₀ farthest on Γ from Q,
using physical distances before normalization. Its distance from Q
is at least half the fixed diameter. The continuation of the ray
from Q through Y₀ lies in the exterior after Y₀ and avoids the
normalized square for small L. Both Y and Y₀ have parameter distance
bounded away from Q by uniform continuity. The arcs B to Q and Q to C
are short uniformly, since the other arc between B and C contains Y
and B,C approach one another. Thus Y₀ belongs to C to B, and the
whole intervening arc between Y and Y₀ stays a fixed positive
parameter distance from Q. By inverse continuity its physical
distance from Q is bounded below. This gives the hypotheses for
all sufficiently small L independently of the chosen Y.

## 2. The signed bound for P

Use the oriented universal covering plane of the plane punctured at
Q,C,B. Lift the actual open arc C to B by the convention of
[the ordered-ray argument, §1](2026-12-15-c4-ordered-ray-contacts.md#1-which-sheet-records-an-elegant-contact).
Namely, start with a lift of the midpoint of the model segment CB
and lift its trajectory in a triangle isotopy from the model to Γ.
Lift the entire actual arc through the resulting point. Lift the
open first quadrant (which misses all three punctures) using the
same initial midpoint lift. This gives the test lifts on P and D
except at their starting punctures.

A contact is elegant exactly when the two lifts there agree.
For either test the model midpoint can be moved to the contact
through the open first quadrant, where 0,1,z,i give a simple
positive polygon, allowing a straight subdivision. Then use the
fixed-mark isotopy criterion from the ordered-ray proof. More
explicitly, any two triangle isotopies give the same lift because
a loop of such embeddings tracks a point of the open arc in a class
peripheral at both C and B, by sliding its parameter to the two
ends. This class is trivial by the winding vector. If the test and
actual lifts agree, the loop tracked by the fourth point after the
reverse model motion followed by the triangle isotopy contracts
in the punctured plane. Correct the isotopy by point-moving
homeomorphisms along this contraction, fixing the three punctures,
to fix the fourth point as well. A correction is obtained by a
finite subdivision and bump translations with support disjoint
from the punctures. The converse follows by using the elegant
isotopy itself. These comparisons also identify the localized
signed degree with the lifted intersection degree, since the
covering projection is locally orientation preserving on each sheet.

Continue the chosen lift of Y₀ to B backwards along the exterior
ray. The result is a properly embedded oriented line from infinity
to the puncture B, since the two ends leave every compact set even
under projection. It separates the covering plane into a left and a
right side. The lifted arc C to Y₀, excluding Y₀, is on the left.
Indeed it is disjoint from the line, and in a small oriented chart
at Y₀ the curve goes from left to right with exterior below. The
line comes from below and turns to the right along Γ. This local
side assertion uses only the cyclic order of the three incident
arcs, so does not require a tangent.

The test P starts on the same side. To see this choose a sufficiently
small punctured disk about C missing the projected line. The initial
part of the actual arc C to Y₀ and the initial part of P lift to
the same component over that disk. In the model this follows by
connecting nearby points inside the open first quadrant near C.
The triangle isotopy transports an initial model point to the actual
arc while staying in this disk if the parameter is sufficiently
close to C, by uniform continuity with C fixed. Its lifted trajectory
ends on the chosen lift of the actual arc, by homotopy lifting on
the open-arc parameter strip. Thus one can truncate P just after C
without losing intersections and its lifted start lies on the left.

For a directed proper line the test's signed crossing count in
our convention equals the final right-side indicator minus the
initial one. This follows by straightening the line by oriented
Schoenflies in the covering plane and computing scalar degree,
or by subdividing into oriented crossing charts and summing
indicator differences. The initial value is zero and A misses the
line. The extension along the exterior ray contributes no contacts.
This proves m∈{0,1}.

## 3. Computing the ordered degrees

We may first compute for a smooth embedding transverse to the tests
on the tested arc. Here is why this suffices. For fixed data the
root sets are compact away from the ends Y,B and from the ends of
the tests. The two segments have disjoint interiors and meet only
at A off Γ, so a simultaneous pair stays away from the order
diagonal. Thus sufficiently close embedding isotopies preserve
the degrees on both order pieces, including their labels by local
mark correction. Use the close smooth approximation through
embeddings of [the elegant slit, §3](2026-12-16-c4-elegant-slit.md),
correcting the three vertices to Q,C,B by small disjoint bump
translations, and make a final small smooth perturbation away
from the marked vertices to ensure transversality. It suffices
to keep Y as the same parameter, staying off the tests.
We only use the approximation for the signed **identities** below.
The bound on m was proved on the original curve.

Write the eligible P hits X_j in order Y to B, with signs s_j.
For each X_j, the signed elegant D count strictly after X_j is

    sum over k>j of s_k  +  [s_j=+1].                         (1)

To prove this deform D from Q to A to the broken path from Q
to a point near C and then to A, keeping its interior in the open
first quadrant. Use the intermediate point 1−ε+iε² for small
positive ε. Throughout the deformation the interior can be kept
strictly to the left of the vertical P line, so the endpoint X_j
of the tested suffix is never hit. The other endpoint B stays off
the path too. Elegance is transported using the polygon model,
and the degree on X_j to B is preserved.

The first piece tends to the segment QC, which misses both endpoints
of the tested suffix. Its limiting label is the transported class
from the upper side as in [the elegant slit, §2](2026-12-16-c4-elegant-slit.md).
Its contribution is zero. Indeed X_j is elegant, so there is an
isotopy fixing Q,C,X_j,B from the polygon Q,C,X_j,B to Γ.
Use its Q-to-C arcs as moving tests against the **fixed** actual
suffix X_j to B. The moving interiors miss Q,C,B,X_j and the
final arc misses the suffix by injectivity. Transport the test
class along this homotopy using local mark trivializations on
the parameter strip as in the cited proof. This is a class over
the strip, with no claim of path independence in the punctured
plane. Intersections are compactly away from the parameter faces.
Thus localized homotopy invariance gives zero. The same proof on
Y₀ to B for the entire QC contribution uses the disk clipping of
the elegant slit in the small-leg application. More generally for
the hypotheses here one can clip away from the exterior ray as
explained below.

The second piece converges to P. By transversality each hit strictly
after X_j persists with its sign and eligibility, and earlier hits
stay excluded. The intersection continuing X_j enters the open
suffix precisely at a right-to-left crossing, because the perturbed
segment lies strictly to the left of P near X_j. It retains the
elegant label. This proves (1). The product rule for the transverse
ordered equations now gives

    sum_j s_j (sum_{k>j} s_k + [s_j=+1]) = (m²+m)/2 = m.

For the D count on the full tested arc, in the small-leg case
apply the elegant slit comparison directly. Under the general
hypotheses one can instead perform its clipping in a closed
Jordan disk containing the square and actual Q-to-C arc in its
interior and avoiding Y₀. Such a disk exists since the exterior
ray from Y₀ avoids both compact sets. For example the complement
of the closed proper ray is an open plane by Schoenflies after
one-point compactification, so a sufficiently large closed disk
in those coordinates works. Use a retraction of the ambient
plane to this disk sending outside points to its boundary. The
moving QC homotopy now misses Y₀, and all interior path points
still miss the three triangle marks. This proves that D has the
same signed count as P. Therefore subtracting the ordered count
from the unrestricted product m² gives zero for D before P.
