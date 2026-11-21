# Square detectors and configuration space

## Four-point square detector

For four ordered curve points `P_1,P_2,P_3,P_4`, a proposed two-vector detector used in the project is

```text
F = (P_1 + P_3 - P_2 - P_4,
     P_3 - P_1 + J(P_4 - P_2))
```

where `J(x,y)=(-y,x)`. The first vector enforces equality of diagonal midpoints; the second enforces the perpendicular equal-diagonal relation (with a specified orientation). When the four points are distinct and appropriately cyclically ordered, a zero gives a square. **At total collision the detector also vanishes trivially**, so configuration boundaries require separate treatment.

An alternative scalar/vector residual recorded in the research is

```text
u = P_2 - P_1
v = P_4 - P_1
F_alt = (P_1 + P_3 - P_2 - P_4,
         u dot v,
         |u|^2 - |v|^2)
```

The vanishing conditions enforce a parallelogram with perpendicular equal adjacent sides. Nondegeneracy and labeling still matter.

## Cyclic relabeling

The cyclic permutation `T(P_1,P_2,P_3,P_4)=(P_2,P_3,P_4,P_1)` changes certain residuals by a sign. On the three-dimensional gap simplex, cyclic permutation reverses orientation. Consequently, signed counts of *labeled* transverse zeros can cancel. A raw signed degree cannot be assumed to be the sought odd square count.

The research distinguished positive/negative orientation equations of the form

```text
w + u = 0
v - J u = 0    or    v + J u = 0
```

with consistent definitions of `u,v,w` required for any formal implementation.

## Collision classification

An important project deduction: for a convergent family of cyclically ordered inscribed squares, a limit with only a proper subset of the vertices colliding cannot remain a positive-side square. A nondegenerate limiting square persists when side lengths stay bounded below. Thus the dangerous boundary for a disappearing square is **total collision** of all four vertices.

This observation does not prevent total collision on arbitrary Jordan curves.

## Differentiability and local noncollapse

At a regular `C^1` point with nonzero derivative, a sufficiently small arc is well approximated by a line and cannot contain a nondegenerate square. This supplies a local noncollapse mechanism on regular arcs. Global compactness still needs control near singular points.

## Status

These are configuration-space formulations and local arguments from prior sessions, **not** a global proof. Any claim about orientation signs or Jacobians must fix the coordinate and labeling conventions before formal publication.
