# Square Peg conjecture — research overview

## The problem

The **Square Peg (Toeplitz) conjecture** asks whether every planar Jordan curve contains four distinct points forming the vertices of a nondegenerate square.

The project explores the general continuous Jordan-curve case. It does **not** claim a proof of the conjecture. Established special-case theorems and research notes below should not be confused with a general solution.

## Working strategy

1. Express squares as zeros of a configuration-space detector.
2. Analyze how squares on approximating smooth curves might shrink to zero.
3. Identify local geometric conditions that forbid collapse and singular models that permit it.
4. Investigate whether a global topological invariant can force a noncollapsing square, despite cyclic relabeling and collision boundaries.
5. Separate rigorous deductions, model-specific computations, conjectures, and numerical evidence.

## Research map

- [Configuration-space equations](01-square-detectors.md)
- [Local geometry and compactness](02-local-geometry-and-compactness.md)
- [Singularities: cusps, spirals, oscillations](03-singular-models.md)
- [Topology, winding, orientation, and parity](04-topology-and-degree.md)
- [Computations, experiments, and counterexamples](05-computational-investigations.md)
- [Open problems and next proof steps](06-open-problems.md)
- [Chronology and provenance](07-research-log.md)

## Scope and provenance

This archive reconstructs the mathematical work discussed in earlier ChatGPT research sessions, especially October 14–28, 2026. It is a **curated synthesis**, not a verbatim export of all chat messages or a copy of every prior generated file. Some original calculations and computer certificates were described in earlier sessions but their raw data/scripts are not present here. Recheck any such claim before citing it as an independently verified theorem.

## Notation

- A Jordan curve is a continuous injective map from the circle to the plane.
- `J(x,y)=(-y,x)` denotes a quarter-turn.
- A *collapsing square* is a sequence of inscribed squares whose side lengths tend to zero.
- `C^0` convergence refers to uniform convergence of parametrizations; `C^1` control is stronger.
