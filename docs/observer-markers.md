# Model-free marked pairing by three opposite arcs

December 30, 2026. **Paper theorem under square exclusion and the
published odd winding input.** No limiting spiral model is required
for this marked selection. The extra mark is not the predicted
fourth square corner.

## 1. Three signed marker counts

Normalize the nondegenerate triangle to A=(0,0), B=(1,0),
C=(0,1), Q=B+C-A by an oriented similarity. Q is off the Jordan
curve by square exclusion. Let epsilon=+1 for positive curve
order ABC and -1 for reverse order. For T=A,B,C use the opposite
boundary arc missing T, oriented in geometric order B→C,
C→A,A→B respectively. These partition the boundary in direction
epsilon. Let n_T and q_T be the windings about T and Q of the
opposite arc closed by its chord, oriented **positively on the
boundary** (reverse the geometric arc before closing if epsilon=-1).
These observers are off their respective closed paths.

On the arc use the continuously lifted argument W_T(R) in turns
of (T-R)/(Q-R), normalized at the initial endpoint to the fixed
residue below. The terminal value is the indicated residue plus
the integer m_T.

| T | Arc | Initial residue | Terminal residue | Signed half-integer count |
|---|---|---:|---:|---:|
| A | B→C | 1/4 | -1/4 | m_A=1+epsilon(n_A-q_A) |
| B | C→A | -1/8 | -1/8 | m_B=epsilon(n_B-q_B) |
| C | A→B | 1/8 | 1/8 | m_C=epsilon(n_C-q_C) |

The straight-chord argument increments at the true observers
are 1/4,1/8,1/8; those at Q are -1/4,1/8,1/8. Subtract and
add epsilon times the winding difference. The signed half-integer
count sums one-dimensional Brouwer degrees of W_T-(k+1/2)
over relevant integers k. A level strictly between the endpoint
lifts has degree +1 or -1 according to endpoint order; others
have degree zero, also for repeated or nonisolated crossings.

At every such root T-R and Q-R are opposite nonzero vectors,
so R is in the open segment TQ, and conversely. The arc excludes
T, its endpoint residues exclude the other two true vertices,
and Q is off the curve. Thus R is a distinct genuine fourth
mark.

The [chord identity](matched-ends.md) gives total true-observer
increment epsilon/2. Subtract the straight increments (sum 1/2)
to get sum n_T=(1-epsilon)/2. The Q increments sum to epsilon*q
by one traversal, with q=1 inside and 0 outside. The straight
increments at Q sum to zero (Q is outside the straight triangle),
so sum q_T=q. Therefore

    sum m_T = 1-q if epsilon=+1, and q if epsilon=-1.

The sum is identically **one** on positive-order exterior
triangles and reverse-order interior triangles.

## 2. Model-free marked pairing theorem

Under the original odd winding and square exclusion, there is
a single p with the fixed order and true-observer winding vector
of [matched-ends](matched-ends.md). In every parameter neighborhood
and for every sufficiently small common positive gap (or side),
exact triples of both prediction signs occur there. One sign,
exterior for positive order or interior for reverse, has a
distinct extra boundary mark R strictly in (T,Q) on one of
its three opposite arcs. On every compact band of such values
there is a compact connected family of pairs spanning the band
with that sign marked. The marker type is fixed on the band
component. Each placement retains positive side and prediction
clearance on the band; all four marks of the marked placement
are distinct. No distinctness between the paired placements
is asserted.

**Proof.** Use the original nested odd cells at p (same order
and n vector). In the selected sign the sum of marker counts
equals 1 at EVERY base root. Add scalar marker equations on
three disjoint copies of the base root domain, over marker
parameter [0,1]. On a compact base band the normalized
argument lifts depend continuously on the base and arc parameter:
the ratio has no zeros or poles, and unique path lifting from
the fixed starting residue works in a finite subdivision of
the interval. The lift extends to neighborhoods of the base
roots by choosing the nearby principal starting branch. End
values on exact base roots never equal a half-integer.

Refine the compact base roots into finitely many clopen q
classes; their lift ranges are bounded and only finitely many
half-integer levels occur. Use separate copies for the levels.
In isolating product neighborhoods deform each scalar equation
to the affine interpolation of its endpoint values, then to a
fixed affine function with the same endpoint signs. The base
equations do not change. No selected root crosses the boundary
of the base domain or marker endpoints; shrink the neighborhoods
so signs there persist. Excision and the product rule thus
multiply the base degree by that level's fiber degree, including
the zero case. Sum levels for each type, then sum types and
classes: each class is multiplied by sum m_T=1. Modulo two
this comparison holds independently of chart orientation. It
holds for each original odd cell, not just the entire curve.
Equivalently the determinant restricted to the open segment
is -|T-R||Q-R| sin(2*pi*W_T); near an odd level its local sign
agrees with the level equation. The segment condition cannot
escape through T (order) or Q (square exclusion).

The marked selected-sign degree is odd on each original gap
slice, and the opposite-sign unmarked degree is odd there too.
The product over one common gap has odd degree. For equal
physical side use the independent radial equations and
slice homotopy of matched-ends §6. On a compact positive band,
the selected paired root set is compact in an isolating domain:
side, labels, prediction signs, order and marker ends retain
clearance. If no component met both end faces, clopen separation
would isolate the first face from the last, contradicting degree
invariance. Thus a compact connected component spans the band;
it chooses one marker type and level, though different bands
may choose differently.

This retains the SAME original p, not a potentially different
collapse point of a refined q class. R is a convex combination
of T and Q and therefore tends to p with the base vertices;
inverse continuity gives parameter proximity. Shrinking the
initial neighborhood if needed puts all four marks in the
requested arc. Compactness and distinctness give positive
minimum pairwise distances within the marked placement on
each compact positive band.

## 3. Exact local profiles

[test_observer_markers.py](../tests/test_observer_markers.py)
checks simple positive polygons using integer winding and
rational segment intersections, not square-free examples.

* Positive triangle ABC: exterior Q, diagonal marker at the
  midpoint of BC. It can itself be a supporting mark.
* Polygon B,A,(5,3),C,(-3,3),(-7,-1),(-3,-5),(1,-1):
  reverse order of the three true marks, interior Q, counts
  (0,1,0). BQ has a mark at fraction 3/5, but AQ has none
  on its opposite arc.
* Convex pentagon A,B,(2,1),(1,2),C: positive order, inside
  Q, no marker of any type. Thus both the correct sign and
  the allowance of three types matter.

## 4. Next target

R=T+lambda(Q-T) has 0<lambda<1, not lambda=1. The original
216-degree proof needs interior Q, a diagonal marker,
specific wide observer labels and starting attachments.
None follows automatically. Exterior-positive marking does
not inherit interior support barriers. Reverse-interior
has at least one true-observer absolute turn greater than
180 degrees (sum n_T=1), and its open-segment marker is
inside the convex hull because Q is interior, but the
270/405 labels and attachment orders remain unproved.
Reflection/relabeling does not change Q's inside/outside
sign. Exploit the actual model-free marked pairing to force
lambda=1 at positive side or a different square, preventing
lambda=0 and whole-triangle collapse.

Euclid derived and checked the arc identities, exterior
extension and clopen product argument; lead integrated the
pairing and exact polygon checks. These are paper-level
Jordan and degree arguments, not their full Lean formalization.
See [wider seed profiles](seed-profiles.md) and
[joint degree](joint-degree.md). The unrestricted theorem is open.


## 5. Empty-wall cap without a limiting spiral

Fix one nested odd parameter cell J and a gap r_* in the guarded
small-gap regime of its two tangent-disk cuts from matched-ends.
Choose b>0 below the positive minimum physical side on the
fixed gap r=r_* and within the small-side degree range.
Let U have middle parameter in the interior of J and gap r<r_*.
At side s<=b no selected root is on the cell cuts or at r=r_*.
This gives an empty lateral wall without controlling radius/side.

Fix 0<d<b where the selected marked degree in U is odd.
For 0<e<d take the compact marked space with s>=e and
(s>=d or outside U), retaining the original labels. Its inner
face s=d in U has odd degree. The possible ends are that
inner face and s=e outside U, since the lateral wall below
d is empty and positive-side collisions and Q-contact are
excluded. For any clopen piece missing the outer face,
its inner-face charge is zero by the slice-jump argument of
[side-passage §2](side-passage.md): the count starts at zero
below d and ends at zero above the diameter, and only the
inner face can create a jump at d.

The nested active-component construction of that section
applies with nonzero modulo two in place of positive charge:
finite clopen additivity, compatible inclusions, and compact
isolation work unchanged. A single seed at s=d has nested
connected continuations meeting arbitrarily small sides
outside U. A departure from U on this continuation must pass
through side b first because its lateral wall is empty in
the positive band. This establishes a genuine positive-size
excursion without a specified spiral opening.

Unlike the original radial cap, the outer collapse need not
have a different physical limit from p: it could use the
other gap end r→1 even if all marks approach p. Distinct
physical limits, phase/ratio attachment orders and noncollapse
at a forced fourth contact remain open.

## 6. Formalization boundary

[ObserverMarker.lean](../SquarePeg/ObserverMarker.lean) adds the
two integer balance equations, the nonzero-count disjunction,
and the strict half-integer intermediate level for continuous
lifts with the endpoint residues. This source is awaiting Lean
CI. It is NOT a formal proof of the geometric chord identity,
clopen product degree, marked pair or nested cap selection.
