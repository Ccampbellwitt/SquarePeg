# Winding, parity, orientation, and topology

## Research objective

Convert local square-detection sign information into a global topological invariant that survives degenerations and guarantees a positive-size square.

## Fixed-gap winding

Two-point square maps and fixed-gap winding functions were studied. For a particular construction the research considered a map `G=(d(Q_1),d(Q_2))` and a winding number of `G_h`. Under finitely many singular parameters and regular-arc control, a localization formula was proposed:

```text
wind(G_h) = sum_j w_j(h).
```

The exact map and assumptions need to be supplied before this can be used as a general theorem. Simple cusp and corner models were found to contribute zero local winding under the tested definitions.

## Why naive degree fails

The circle supplies a warning: fixed-gap winding can behave differently from a purported universal square index. In a labeled configuration space, cyclic permutation reverses the gap-simplex orientation, and certain detector residuals reverse sign. This makes signed contributions alternate, allowing cancellation.

Likewise, ordinary Jordan crossing parity is valid as a topological principle but does not automatically furnish a square-specific odd-parity count.

## Near-circle perturbation

For a radial perturbation represented by `f(theta)`, the first-order square-selection residual included

```text
H(theta) =
  f(theta)
- f(theta + pi/2)
+ f(theta + pi)
- f(theta + 3*pi/2).
```

It obeys `H(theta+pi/2)=-H(theta)`. Appropriate simple zeros lead to nearby squares under the perturbative hypotheses. This cannot simply be extended to arbitrary Jordan curves.

## Band conservation and collision boundaries

A multiscale mod-2 defect degree and conservation between scales were explored. The decisive missing theorem is a **collision-boundary/no-escape law** showing that topological charge cannot disappear entirely into zero-size configurations. A naive normalized-defect boundary extension was found to be inadequate.

## Orientation and centers

The orientation of a nondegenerate square cannot flip continuously without passing through a degeneracy under a fixed labeling convention. However, this fact alone supplies no protected global parity. Polygon examples showed that the center of an inscribed rhombus/square can lie outside the Jordan domain; therefore a simple center-index argument is invalid.

## Conditional special cases

The research investigated centrally symmetric Jordan curves using a cylinder/nesting argument and regular curves with controlled singular sets using odd-winding localization. These conditional arguments are not a replacement for a general arbitrary-Jordan theorem.

## Open target

Find a well-defined equivariant or mod-2 invariant on a compactified configuration space, together with a rigorous collision-boundary calculation that preserves nonzero obstruction at positive scale.
