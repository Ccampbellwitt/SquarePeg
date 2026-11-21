# Local geometry, bounded turning, and compactness

## Monotone projection

An arc on which an appropriate linear projection is strictly monotone cannot contain four cyclically ordered points forming a nondegenerate parallelogram with the required forward-chord pattern. This local obstruction was used to exclude small rhombi/squares on sufficiently regular graph arcs.

## Turning of collapsing rhombi

The research derived a necessary pattern for collapsing ordered rhombi: oppositely directed forward chords, forcing at least `pi` total turning on arbitrarily small scales in a suitable sense. Turning is **necessary in this argument, not sufficient**: cusp examples with high turning can still exclude rhombi.

## Bounded-turning threshold

For a bounded-turning arc satisfying

```text
diam(arc[a,b]) <= K |a-b|
```

the project derived an obstruction when `K < sqrt(2)`: no inscribed square can have all its vertices in such an arc. The threshold `sqrt(2)` is sharp for the geometric inequality used.

For an approximate square with side `ell` and vertex-position error at most `delta`, a recorded estimate was

```text
(sqrt(2)-K) ell <= 2(K+1) delta .
```

Thus under uniform local bounded-turning control with `K<sqrt(2)`, any collapsing approximant square has `ell=O(delta)`. This is useful only when the necessary uniform hypotheses actually hold.

## Smooth approximation and noncollapse

Approximate a Jordan curve uniformly by smoother Jordan curves. If every approximant has an inscribed square and there is a common positive lower bound on square side lengths, a subsequence yields a square on the limit. Without that lower bound, squares can collapse.

The research found that:
- Partial vertex collisions are ruled out by the square geometry.
- Total collision is the remaining compactness obstruction.
- Controlled `C^1` approximation localizes potential collapse to the singular set.
- Arbitrary `C^0` approximation can generate microscopic squares and does not preserve a useful scale bound.
- Normalized collapsing square configurations have subsequential *shape* limits, but this does not imply nonzero limiting size on the original curve.

## Essential rhombus cycles

A proposed approach tracks essential loops of rhombi and their first-vertex parameter. Under uniform convergence of Jordan parametrizations, an entire essential cycle cannot shrink uniformly to zero scale: let

```text
m = min{|gamma(t)-gamma(u)| : circle-distance(t,u) >= 1/8} > 0 .
```

The earlier analysis obtained a scale lower bound of order `m/8` somewhere on a nearby essential cycle, subject to the precise cycle assumptions. **A square crossing on that same cycle can still occur at arbitrarily small scale.** Existence and finite-scale localization of the necessary cycles remain unproved.

## Caution

These are local and conditional compactness results. No universal lower bound on the size of inscribed squares for all Jordan curves was established.
