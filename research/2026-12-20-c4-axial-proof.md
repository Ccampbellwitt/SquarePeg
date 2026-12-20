# Reading the same marked arc twice

**Conditional theorem on paper.** Use the [recut hypotheses](2026-12-20-c4-recut.md)
on one increasing union of compact connected genuine families with
the specified two real limits. D is the right vertex, B,C the acute
vertices and P the missing corner, strictly inside the Jordan domain.
In each oriented frame D=0, B=1, C=i and P=1+i. Set Q=P/2 and J=B→C.

When Q is absent from J, let N be the index of J closed via D at Q.
For N≠0 the two ordered recut tests each have nonzero degree.
They can be realized over the same parents. Their marked vertices
need not agree. For N=0 the calculation below forces a single
surviving near crossing, at an integer level k. This is a statement
about cancellation, allowing other genuine contacts. The
[filtered variant](2026-12-20-c4-axial.md#7-optional-canonical-midpoint-filter)
needs only absence of a midpoint with the specified lifted angle
about D. Its N is evaluated at a supporting D.

By reflection one may take k≥1. For k≥2 there is a connected marked
exhaustion with actual points X and pairs A_j,T_j simultaneously
for 1≤j<k. Their two orders are

    B < A_j < X < T_j < C      on J,
    D, T_j, A_j, Q, X, P       along the straight segment DP.

These contacts are distinct except for the deliberate reuse of X.
The [paper proof](2026-12-20-c4-axial.md) gives the selection.
The neutral levels k=0,1 do not give these pairs.

## Exactly what Lean proves

1. **Signed counts.** Each crossing has a label and a sign. The
   [ordered coefficient](../SquarePeg/AxialCount.lean) sums products
   of signs over all occurrences of a target list in increasing
   positions. Adjacent inverse crossings can be removed for any
   target with consecutive labels distinct. For a
   [walk on unit cells](../SquarePeg/AxialWalk.lean), reduction
   preserves its cells. The full reduced list has distinct neighbors,
   so it tests on the original walk with coefficient ±1.
2. **Geometric input.** [AxialMarks](../SquarePeg/AxialMarks.lean)
   uses one preconnected base with a continuous periodic injection
   modulo one, an actual bearing lift on the intervening arc and
   a sequence taking both real ends to the same tip. Each chosen
   mark has a continuous parameter and the indicated level. The
   inner and outer halves use the same point P and ray PD. The
   [half-turn test](../SquarePeg/OuterTurns.lean) puts P behind
   the arc in every direction if two of the three levels differ.
   At a strict radial peak both endpoints would then be behind
   the arc too, contradicting the [common interval](../SquarePeg/OuterGap.lean).
   Thus an X,Z,X sublist in traversal order must have three equal
   levels. This requires a joint realization of the tested list.
3. **The first reading.** Under this condition the retained X signs
   [agree](../SquarePeg/AxialPeak.lean). Zero X total gives
   [the empty reduced list](../SquarePeg/AxialNormal.lean). When
   the total is one, [selected_test](../SquarePeg/AxialSelection.lean)
   gives the full normal form, the single-level counts and the
   [prefix-restricted count](../SquarePeg/AxialPrefix.lean) +1.
   The latter counts X_k only when the earlier signed X_j totals
   all vanish for 1≤j<k.
4. **The second reading.** Fix a level j. Use an alternating
   signed list in order of increasing distance from P. The
   [prefix test](../SquarePeg/RadialWord.lean) ends at the last
   central hit, allowing an arbitrary tail of outer hits. The
   [marked hypotheses](../SquarePeg/RadialMarks.lean) specify the
   same curve, the order around X, two endpoint limits and the
   angular changes to and from X. Realizing this prefix in strict
   radial order rules out an [outer mark](../SquarePeg/RadialArms.lean)
   closer to P than a far hit on the corresponding central arc.
   The [finite count](../SquarePeg/RadialFront.lean) uses both
   alternating signs and separation of adjacent classes. Given
   near totals zero and far totals +1 and −1 in traversal order,
   [joint_test](../SquarePeg/RadialSelection.lean) yields the signed
   radial pair count −1 on the original list and two actual marks
   at level j with the strict orders above.

The construction of the lists from the Jordan family, sign
calibration, transfer by localized degree, and selection of
simultaneous continuous marks are paper steps. In particular the
two Lean selections take separate inputs. The paper proof supplies
the link for one j and the product argument across different j.

## Review and next step

Degree checked the directed incidence and endpoint alignment in
[the probe calculation](2026-12-20-c4-probes.md). Scale and Connector
checked Degree's midpoint filter. Euclid developed the two readings
and supplied the direct radial calculation after independent checks
by Degree and Turn. Scale checked the interface to the two arms.
The radial calculation uses the prefix ending at the last central
hit to avoid losing an outer mark through D. The lead verified
the implications above in Lean.

The next step is to use this order through repeated returns or
to force two genuine recuts to complete the same square. Selection
of the input families is still conditional. None of the additional
marks is identified with P. C4 and ROOT remain open.
