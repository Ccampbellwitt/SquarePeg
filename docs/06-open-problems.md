# Unresolved proof obligations and proposed next steps

**Status: the arbitrary-Jordan Square Peg conjecture is not proved by this project.**

## Main obstacle: total collision

Smooth approximants may have inscribed squares whose side lengths tend to zero. Uniform convergence of curves does not rule this out. Partial collisions are geometrically excluded; **total collision** is the dangerous configuration-space boundary.

## Missing global theorem

We need a topological/geometric mechanism forcing at least one square to remain at positive scale as approximants converge, or an alternative direct existence argument.

Candidate routes:

1. **Equivariant compactification.** Build a compactified ordered four-point configuration space and calculate the correct collision-boundary contribution under cyclic relabeling.
2. **Finite-scale localization.** Prove an essential rhombus loop must intersect the square condition at a scale bounded below by the limiting Jordan embedding.
3. **Multiscale charge conservation.** Define a valid defect degree and prove a no-escape/collision-link law across every scale.
4. **Tangent and beta-number obstruction.** Classify blow-up limits supporting collapsing squares, then prove that such singularities cannot absorb all global square forcing.
5. **Strand/contact networks.** Analyze how multi-strand singularities and opposite-polarity contact families interact with Jordan cyclic order.
6. **Validated computation.** Reproduce model certificates, then use them to test candidate lemmas, not as substitutes for a universal proof.

## Ideas explicitly not established

- A universal positive lower bound on square size across all Jordan curves.
- That arbitrary approximate squares imply exact squares at nonzero size.
- That ordinary labeled signed degree is odd.
- That center location inside the Jordan domain can force existence.
- That large rhombi somewhere on an essential cycle force a large square.
- That local turning alone guarantees a rhombus.
- That local zero-winding neighborhoods imply cancellation of all local square defects.
- That an odd fixed-gap winding for one model persists for arbitrary curves.

## A useful abstract warning

The earlier project used an abstract parameter model

```text
lambda = cos(theta)
s_n = cos(theta)^2 + n^(-1) sin(theta)^2
```

to illustrate how square-condition crossings can move toward zero scale even when an essential family contains positive-scale configurations.

## Research discipline

For every new lemma: write precise hypotheses; separate a formal proof from a sketch; check degenerate and singular cases; attempt adversarial counterexamples; and record exactly what it contributes toward the universal case.
