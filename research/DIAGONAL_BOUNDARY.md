# The collapsed-square diagonal: a concrete research target

## The configuration space

Represent an oriented square by its base point `z ∈ ℝ²` and
side vector `w ∈ ℝ²`. Its corners are
`z`, `z+w`, `z+w+Jw`, `z+Jw`, where
`J(x,y)=(-y,x)`.

For a closed curve `C`, define

`S(C) = {(z,w) : z,z+w,z+w+Jw,z+Jw ∈ C}`.

The nondegenerate square configurations are `S(C) ∩ {w ≠ 0}`.
The **collapsed-square diagonal** is
`D(C) = {(z,0) : z ∈ C}`.

Crucially, `D(C) ⊂ S(C)` for every curve `C`: zero-size
squares automatically satisfy all four incidence conditions.
Thus compactness of `S(C)` alone cannot prove a nondegenerate square.

## Why an invariant must control the diagonal

Suppose `C_n` converges uniformly to `C`, and we select
`(z_n,w_n) ∈ S(C_n)` with `w_n ≠ 0`.
Even when the parameters are bounded, a convergent subsequence may
have `w_n → 0`, so its limit lies in `D(C)`.

A degree, parity, or intersection-number argument must therefore
work in a configuration space **with a controlled boundary near
`w=0`**, not simply count solutions for each `C_n`.
In particular, one cannot assume that an intersection number
survives if intersections are allowed to escape into the diagonal.

## A candidate boundary-exclusion strategy

Fix a scale `ε>0` and consider the truncated configuration space

`S_ε(C) = {(z,w) ∈ S(C) : |w| ≥ ε}`.

For a *fixed* curve and scale, compactness can be useful. But to
pass to a rough limiting curve, one needs an `ε` that works
uniformly along a suitable sequence of approximating curves, or
an invariant with a limit that is nonzero despite the diagonal.

The central open obligation can be stated as:

> Find an approximation-stable invariant or selection principle
> which forces nondegenerate square configurations to remain outside
> an arbitrarily small neighborhood of the collapsed diagonal.

This is a **research target**, not a theorem established here.

## Local regularity versus singular points

The Lean theorem `no_eventual_squares_in_uniform_graph_chart`
excludes a family of nondegenerate squares when three vertices
eventually occupy a common chart with a Lipschitz constant `L<1`.
This gives a conditional *local* obstruction to diagonal escape.

The following gap remains: a Jordan curve can have points without
such a chart, and the approximating curves may not share uniform
chart constants even where the limit is regular.

A useful next step is to classify possible diagonal escape
locations under explicitly stated chart assumptions. Any claim
about **all** points of arbitrary Jordan curves requires an
additional argument, not just the local chart lemma.

## A falsification checklist for candidate arguments

1. Does the argument accidentally count zero-size squares?
2. Is the proposed invariant defined at or near the diagonal?
3. Does it remain invariant under the chosen curve approximation?
4. Are boundary terms introduced by cutting off `|w|<ε`?
5. Does it apply to nonrectifiable and fractal Jordan curves?
6. Does it require a uniform regularity bound that the limit curve
   does not provide?
7. Is there a noncircular reason the selected squares stay away
   from the diagonal?

## Current status

The existing Lean results rigorously handle compactness, conditional
positive-size limits, and local graph exclusions. They do not solve
the global diagonal-escape problem. The Square Peg conjecture for
arbitrary Jordan curves remains open.
