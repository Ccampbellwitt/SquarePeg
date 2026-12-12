# C4c · Radial variation and repeated crossings forced by distributed winding

Paper-level consequence of [the two-band transfer, §3](2026-12-11-winding-turnaround-consolidation.md)
and [the nearby-band argument, §§1 and 4](2026-12-11-phase-rank-global-winding.md).
This extends the distributed-window obstruction to paths with radial backtracking.
See also the [nested concentration argument](2026-12-12-concentration.md).
Neither argument extracts distributed windows from paired winding.

Fix a hypothetical square-free Jordan curve Γ. Let R tend to zero, with centers q
allowed to move, and put s(z) = |z−q|²/R² and L = 1 + log(1/R).
Fix two windows [l₁,u₁], [l₂,u₂] with 0 < l₁ < u₁ < l₂ < u₂ < 3l₁/2.
Suppose each window contains in its s-range a genuine compact subarc of Γ
on which the lifted angle about q has oscillation at least H. Neither graph
structure nor any endpoint conditions are imposed.

There are constants C,c > 0 depending only on Γ and the windows such that,
for all sufficiently small R, **one of the two subarcs** has the following
properties. Write K = CL, δ = c/L and N = floor(H/K).

* Every subpassage of angular oscillation at least K has s-range wider than δ.
* For each real p ≥ 1 the supremum of sums of absolute s-increments to
  power p over temporal partitions is at least N δ^p.
* If N > 0, a single squared-radius grid cell in that window, of physical
  width R²δ/3, has at least N / (1 + 3(u₂−l₁)/δ) pairwise disjoint
  genuine proper crossings. At least half run in the same radial direction.

In particular if both normalized radial p-variation sums are bounded uniformly
for a fixed p, then H = O(L^(p+1)). For H much larger than L² the crossing
count is Ω(H/L²). The cost is measured on the original curve.

## Proof

Suppose each subarc contains a subpassage of angular range at least K and
s-width at most δ. Use its actual minimum and maximum to define the midpoint
and half-width of each physical band, enlarging a zero half-width slightly
if necessary. The centers b < a have gap g ≥ (l₂−u₁)R² and g < b/2.
The preliminary doubling count J = ceil(log₂(b/(2g))) is uniformly bounded.
The subsequent step count up to S = diam(Γ)²/16 is bounded by an integer
M = O(L), for example ceil(log base 4/3 of S/(l₁R²)).
Take the least power of two T ≥ 16(M+1). Since T = O(L), choose c so
that δR²/2 ≤ g/(6300T). The nearby-band lemma then gives relative widths
at most 1/(2100T) at the start of the second stage. All required outer
crossings exist by continuity. The first target's lower edge lies above a,
later targets advance outward, and the maximum squared radius is at least
4S by the triangle inequality. Target upper edges stay below 4S.

The two-band transfer gives a last passage of angular range at least
K−4π(J+M) at squared radii ≥ S/2. Its angular range is uniformly bounded
in q by partitioning the fixed Jordan parametrization into finitely many
pieces of diameter less than half of √(S/2). Each piece meeting this
passage stays in an angular half-plane about q. Choosing C large enough
gives a contradiction, proving the first assertion.

On the selected subarc traverse between lift extrema in increasing order
of angle at the endpoints, reversing time if needed. First hits of the
successive lift levels minimum + jK, 0 ≤ j ≤ N, give N temporally ordered
blocks with disjoint interiors. Each contains two times in its interior
with s-values differing by more than δ, by continuity and the first
assertion. Inserting those ordered pairs in a partition proves the
variation estimate. A grid of spacing δ/3 starting at the lower window
edge has a full closed cell strictly between each pair of values.
Select one such cell per block. Pigeonholing gives the stated count.
Between the selected times use the first hit of the destination edge
and the last prior hit of the starting edge. This produces proper
crossings even with arbitrary oscillations.

The argument supplies no upper bound for crossing counts of shrinking
annuli on a general Jordan curve. It also leaves hollow winding confined
to a single thin layer unresolved. C4 remains open.
