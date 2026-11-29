# Noncollapse gap audit (after PR #17)

## What is established

The Lean modules `SubsequenceExtraction`, `ConditionalExtraction`,
`ClosedCurveLimit`, and `MovingCurveExtraction` provide compactness
and limit transfer **conditional** on a positive squared-side-length
lower bound. They do not establish the unrestricted Square Peg conjecture.

In particular, if `s n = ((a_n,b_n),(u_n,v_n))`, boundedness allows
a subsequence with limit `((a,b),(u,v))`, but it does not imply
`u² + v² > 0`. All four vertices can coalesce when `(u,v)=(0,0)`.

## The actual missing assertion

For a sequence of approximating Jordan curves `C_n` with inscribed
squares `Q_n`, we need a **justified choice** of squares such that a
subsequence has nonzero limiting side length, or an alternative
topological/degree argument that forces a square directly on the limit
curve.

It is not enough that each `C_n` has *some* nondegenerate square.
The selected squares might have side lengths tending to zero.

It is also not enough to assume `C_n` converges uniformly to `C`.
Uniform convergence alone does not furnish a lower bound on the sizes
of a chosen family of inscribed squares.

## What the local graph obstruction proves

`LocalGraph.lean` excludes three relevant square vertices from a
single chart with a common graph Lipschitz constant `L < 1`.
This can rule out collapse **at points where such a uniform chart
hypothesis is available for the approximating curves**.

It does not cover arbitrary Jordan curves. In particular:
- a Jordan curve need not admit a locally Lipschitz graph chart at
  every point;
- a Lipschitz constant below 1 is coordinate-dependent, and a single
  chart need not work uniformly along an approximation sequence;
- ruling out collapse at regular points does not rule out collapse
  at exceptional points.

Therefore, a proof that only invokes the local graph barrier cannot
claim the general conjecture.

## Next mathematical proof obligations

1. **Localize hypothetical collapse.** Show that if the square side
   vectors tend to zero and base points tend to `p`, then all four
   corners eventually lie in any neighborhood of `p`. The existing
   `CollapseDiagnostics` results already provide the convergence
   needed for this deduction.
2. **Conditional exclusion at a regular point.** If the approximating
   curves share a local chart around `p` with graph constant
   `L < 1`, deduce that a family of nondegenerate inscribed squares
   cannot collapse to `p`. This is a useful corollary, not a global
   result.
3. **Exceptional-point analysis.** Determine whether the set of points
   without usable charts admits a global topological obstruction,
   e.g. via a configuration-space degree/intersection invariant.
   A proposed invariant must be defined, shown stable under
   approximation, and shown not to disappear entirely into the
   diagonal of coincident vertices.
4. **Avoid circularity.** Do not assert a uniform positive lower bound
   unless it has been independently proved for the selected squares.
5. **Finish only after a genuine global lemma.** Once a noncollapse
   mechanism is established for arbitrary Jordan curves, combine it
   with the existing compactness and limit-transfer machinery.

## Research checkpoints

- A verified *conditional* theorem is progress in formalization, not
  a proof of the conjecture.
- A plausible degree or winding argument is a conjectural strategy
  until its boundary behavior at the collapsed-square diagonal is
  controlled.
- Any proposed global noncollapse lemma should be challenged with
  rough/fractal Jordan curves before being formalized.

**Status:** The general Square Peg conjecture is still open.
