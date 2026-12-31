# A common ray marker for both missing-corner signs

**Model-free paper theorem under square exclusion and the existing
odd winding selection.** In the two original nested odd cells with
the SAME fixed cyclic order and true-observer winding vector, both
opposite prediction signs admit a genuine extra boundary mark on
one SAME prescribed ray type, with a choice independent of the
prediction winding vector q. This strengthens
[three opposite-arc marking](observer-markers.md): it marks both
signs, and fixes the ray role before selecting their components.
The additional marks need not agree with one another or with Q.
On a positive ray the mark can be before or beyond Q; a negative
ray is only an auxiliary mark behind its true observer.

## 1. An elementary signed ray formula

Use \(A=0,B=1,C=i,Q=1+i\) after a direct similarity,
\(\epsilon=1\) for positive boundary order ABC and −1 for reverse.
For a true vertex T let \(L_T\) be the positive boundary arc
joining the other two and avoiding T. Let \(n_T\) be the
winding about T of \(L_T\) closed by the return chord.
On \(L_T\) put
\[
 z_T(R)=\frac{R-T}{Q-T},\qquad H_T(R)=\Im z_T(R).
\]
Use the actual increasing boundary parameter, and take the
signed scalar degree at zero of H on the open subsets with
\(\Re z_T>0\) and \(\Re z_T<0\), respectively. Call these
\(\nu_+(T)\) and \(\nu_-(T)\). These counts are well-defined
for arbitrary continuous arcs: the arc misses T, both endpoint
imaginary parts are nonzero, and the zero set on each ray is
compact. They are signed ray crossings, allowing tangencies
and nonisolated crossings. This degree interpretation of winding
can be proved by a uniformly close polygonal approximation of the
closed loop preserving its distance from T and the signs at the
arc endpoints; on each isolated ray neighborhood one-dimensional
degree is preserved. For the polygon, positive-ray upcrossings
count positively and negative-ray upcrossings negatively.

For T=A, the return chord crosses the positive ray at
\(z_A=1/2\). Its scalar crossing degree is −ε:
the geometric chord from C to B crosses H downward, and reverse
order reverses it. For T=B or C the opposite chord misses the
positive ray (both endpoint imaginary parts have the same strict
sign). ALL three opposite chords miss the negative ray. Subtract
the chord contribution from the winding:
\[
 \boxed{\nu_+(T)=n_T+\epsilon\mathbf1_{T=A},\qquad
         \nu_-(T)=-n_T.}
\]
No missing-corner prediction label or angular behavior of the
local arms is used. Both formulas also follow by summing the
segment and beyond-Q fiber degrees in a common physical
orientation, not by identifying two differently oriented fibers.

Every point counted on the positive ray has
\(R=T+\lambda(Q-T)\), \(\lambda>0\). Square exclusion implies
\(\lambda\ne1\); split into \(0<\lambda<1\) and
\(\lambda>1\) without losing any count. Negative-ray marks have
\(\lambda<0\). All such marks are distinct from the three
genuine vertices. In particular, the two other true endpoints
are off the line and T is excluded by the avoiding arc.

## 2. Same fixed ray for both original signs

The original paper-level true-observer identity says
\(n_A+n_B+n_C=(1-\epsilon)/2\).
For positive order the sum of positive-ray degrees is one.
At least one T has odd positive-ray degree, and that choice
depends ONLY on the fixed n. For reverse order some n_T is odd,
so the corresponding NEGATIVE-ray degree is odd. This covers
every fixed n vector without a spiral hypothesis.
There is also a positive-ray option in the reverse case:
its three degrees are \((n_A-1,n_B,n_C)\). If any is odd,
use that ray with mod-two degree. If any is nonzero even,
use the ordinary oriented nonzero degree product (the original
odd integer degree is nonzero). The only reverse vector
with all positive-ray degrees zero is (1,0,0). Whenever
\(n_A+\epsilon\ne0\) one can choose the positive A ray
specifically, producing actual kites when \(\lambda>1/2\).
No assertion is made that it is nonzero for all selected n.

Apply the formulas to each base root of EACH original sign
in the same protected nested cells from
[matched ends](matched-ends.md) and [observer markers](observer-markers.md).
Both signs have odd base degree there by the inherited paper
degree theorem. With the fixed choice of ray, the marked fiber
degree is the SAME nonzero integer at every root; with the odd
choice it is odd for both. Use the same one-scalar product
isolation as in the earlier marker theorem. On compact
positive-size bands, inverse continuity orders the avoiding arc
and gives a continuous parametrization; T never belongs to it.
The line test and its ratio are continuous. At zeros the sign
of Re z and, on a positive ray, the interval separated by λ=1
are locally constant. No marker zero crosses an endpoint or
λ=0, and λ=1 would give a forbidden square. These compact
isolations allow excision and the fiber degree product even
when the number of markers varies. The original same-cell
degree on each sign remains nonzero for the specified ray.
A fixed odd choice works with the existing parity comparison;
for an even nonzero choice one must retain the ordinary integer
degree.

On every compact sufficiently small common positive-side or gap
band, the product of the two marked base selections has
nonzero degree. The same clopen separation/continuation argument
as in the original pairing gives a compact connected family of
PAIRS spanning the band. Both placements have four distinct
genuine marks, and share their chosen T ROLE and ray TYPE
(not the physical marked point, base, or coefficient).
For positive rays a connected selected component cannot change
between \(\lambda<1\) and \(\lambda>1\) under square exclusion.
We do not know that the two signs require opposite coefficient
inequalities. They may both choose the same side of 1.
For negative rays a mark cannot reach Q without the forbidden
collision at T, so this form is an auxiliary constraint.

The original empty-wall cap proof works for each of these
marked selections, since the guard uses only the three genuine
marks and size. On a compact positive band, even an extension
mark has compact clearance and cannot disappear. The
[capped-size synchronization](synchronized-caps.md) therefore
applies to the two fixed-seed continuations. An extension
marker need NOT shrink as the true triple shrinks (the avoiding
arc may be long); no such endpoint conclusion is assumed.
Only the genuine three-vertex scale is synchronized. The
additional geometric proof of shrinking in the
specific exterior 180° selection, where available, needs a
true-observer angle estimate, not this algebra alone.

## 3. Scope and next step

This gives more than a common observer or equal size: BOTH
families now carry a genuine, fixed-type linear incidence to
a ray that also contains their respective missing square
corners. Nevertheless neither their rays nor their base
triangles have been identified at positive size. The negative
ray is not itself a path to Q; the positive ray has two
clopen coefficient regimes under square exclusion. The
original joint degree comparison in Lean and the geometric
conditions linking selected configurations remain active.

The lead derived the ray identity and the marker-pair
application; Euclid independently checked the direct chord ray
calculation and the orientation, odd selections, and failure
of a general shrinking-marker assertion. [RayMarker](../SquarePeg/RayMarker.lean)
contains the integer balance, parity selection and common
orientation algebra, awaiting CI. The Jordan winding-ray
product and connected continuation are paper-level, not Lean
proofs. No unrestricted proof is claimed.

[Exact polygon checks](../tests/test_ray_markers.py) compare both
ray counts with the true-observer winding on positive and reverse
order polygons, including the reverse exceptional vector and the
same-observer I/E polygon. An independent exact integer/BigInt
version of these computations passed; the new Python test awaits
CI (the local executor disconnected). These are local examples,
not globally square-free curves.
