# C4c — multiscale concentration with radial returns

Paper-level deduction using the four-contact transfer of [PR203 §3](2026-12-11-winding-turnaround-consolidation.md) and nearby bands of [PR204 §1](2026-12-11-phase-rank-global-winding.md). The conclusion is necessary under square-freeness. It does not exclude arbitrarily thin concentration or uncontrolled radial returns. All passages below are on the same fixed Jordan curve. No change of center or passage to approximants occurs during the iteration.

## 1. A single cluster at each resolution

Suppose the Jordan curve Γ is square-free. Set S = diam(Γ)²/16. For any center q, the maximum squared distance from q on Γ is at least 4S by the triangle inequality. Write B for a uniform bound on lifted angular oscillation about q on any subarc with squared radii at least S/2. This exists independently of q. Partition the parameter circle into finitely many arcs of diameter less than √(S/2)/2 by uniform continuity. Each portion of a given subarc in one such piece lies in an open half-plane through q by comparison with its first point, so summing π per piece (allow one extra at the cut) suffices.

Fix a genuine subarc with squared radius function s in I₀ = [b,b+L], with 0 < b < S/4 and 0 < L ≤ b/2. Write H for the oscillation of a continuous real lift of its angle. Set

    M = ceil(log_(4/3)(S/b)),   T = smallest power of two ≥ 16(M+1),
    D = 100000 T,               L_j = L / 4^j,
    d_j = L_j / D,              J₀ = ceil(log₂(b/d₀)),
    A = B + 4π(M+J₀),           U_j = A + 8πj.

At level j consider any finite family of subpassages confined to squared-radius distance d_j from their respective starting levels. Mark those with angular oscillation strictly greater than U_j. **Any two marked starting levels differ by less than 6300 T d_j.** Hence all marked squared-radius images together have span less than L_j/8, since 8(6300 T + 2) < D.

To see this, write c and c+g for two marked starts with g ≥ 6300 T d_j. Then g ≤ b/2 ≤ c/2. Use both half-widths d_j. Hold the inner band at c and iterate the PR204 nearby-band construction for

    J = ceil(log₂(c/(2g))) ≤ ceil(log₂(b/d_j)) = J₀ + 2j

steps. The outer center at step i is c + 2^i g and its half-width is (3·2^i − 2)d_j. This is at most 2^i g/(2100 T). The next target half-width is twice the current one plus twice d_j, strictly bracketing the signed sum of the three reference squared radii. The target lower edge exceeds the current outer center. All these centers are below 2c ≤ 3b < S. At step J the center ratio lies in (1/2,2/3] and both relative widths are at most 1/(2100 T).

Use PR203 from here to the first center at least S. The block argument permits this common T because the remaining number of steps is at most M, the bound 7 exp(12M/T) < 21 still holds, and the block ratio estimates use only T ≥ 16. Thus relative widths stay at most 1/(100 T), each center increases by a factor at least 4/3 and at most 2, and each target lower edge exceeds the preceding center. For coverage at every step, Γ has a point at the original inner start c and a point of squared radius at least 4S. Every requested band lies between these levels, including the last one with center at most 2S. Continuity and a last lower hit before a first upper hit supply a genuine confined crossing. Each transfer loses at most 4π from the common lower bound on angular oscillation, including when a prior reference is reused. The last crossing has oscillation greater than U_j − 4π(J+M) ≥ B at squared radii above S/2, a contradiction.

## 2. Iteration without a radial graph

For each j let P_j be the maximum number of parameter intervals with pairwise disjoint interiors on the original subarc whose s-images all contain a **common** interval of length d_j/2, taking at least 1 by convention. This is finite by uniform continuity and nondecreasing in j. It allows arbitrary finer oscillations. An upper bound P on the number of visits to almost every squared radius implies P_j ≤ P for P ≥ 1 by taking a level inside the common interval off the finitely many endpoint values.

For every n ≥ 1, either H is at most

    E_n = Σ_{j=0}^{n−1} (2 D P_j + 2 P_j + 1) U_j,

or some genuine subarc confined to a squared-radius interval of length L_n has angular oscillation at least

    (H − E_n)/(2 P_{n−1} + 1).

In fact the surviving passages share a single interval of length L_n and their oscillations sum to at least H − E_n.

Start with the original subarc. At step j the retained passages have disjoint parameter interiors, all in one interval I_j of length L_j. There are at most 2 P_j + 1 of them by induction and monotonicity of P_j. Partition each by successive first displacements of magnitude d_j in s from the last stop, retaining a final unfinished piece if needed. Every completed piece covers a full cell of the grid of 2D equal cells on I_j, even when the start is off-grid. Assign it to one such cell. At most P_j pieces can be assigned to any cell, hence at most 2 D P_j pieces are completed. There is at most one unfinished piece per passage.

Mark pieces as in §1. If none is marked, all the remaining oscillation is charged at this step. Otherwise the hull of their squared-radius images fits in a child I_{j+1} of length L_j/4 inside I_j, with padding at least L_j/16 on both sides except where the child meets a parent edge. Indeed center the child on the hull midpoint and shift just enough to fit it in the parent. In each retained passage keep the span from the first to the last marked piece, splitting it across every intervening gap of unmarked pieces that leaves the closed child. Discard these gaps and unmarked prefixes and suffixes. This retains whole marked pieces and includes all intervening pieces that stay in the child. Every discarded piece has oscillation at most U_j. Oscillation on a concatenation is at most the sum of the oscillations on its parts, so the loss is bounded by the j-th summand in E_n.

The resulting count has no multiplicative accumulation across stages. Maintain the invariant that between consecutive retained passages at the start of step j the original subarc has squared-radius span at least L_j/4. This is vacuous initially. Each newly split gap has span at least L_j/16 by the padding, since it stays in the parent and therefore cannot exit through a coincident edge. A gap inherited from different parents contains an old gap and has span at least L_j/4. This proves the next invariant since L_{j+1}/4 = L_j/16.

To count the new gaps, both endpoints of each gap are in the marked hull. A newly split gap reaches at least L_j/16 beyond that hull on one side. An inherited gap does too, since its span is at least L_j/4 and the hull has length less than L_j/8. Thus each gap covers one of the two fixed intervals of length d_j/2 immediately outside the hull. At most P_j gaps cover each, giving the claimed count of at most 2 P_j + 1 survivors. This completes the induction. In particular the argument never sums first-hit angle increments across unaccounted returns.

## 3. Consequences for high winding

If P_j ≤ P through the n steps, then

    E_n ≤ (2 D P + 2 P + 1) [n A + 4π n(n−1)].

For monotone s there is a sharper version with prefactor D+1 and no division of the surviving oscillation. Each step has at most D completed displacements and one remainder, and the entire span between first and last marked pieces stays in the child by monotonicity. The angle can backtrack arbitrarily.

In particular, consider b tending to zero on a fixed hypothetical square-free curve, H ≥ c/b with fixed c > 0, and bounded crossing counts P through the scales considered. We may enlarge I₀ to [b,3b/2] before starting. Now D and A are O(log(S/b)). Choose

    n = floor(κ / √(b log(S/b)))

with κ > 0 sufficiently small depending on c, P and Γ. The linear term in the loss is o(1/b) and the quadratic term is O(κ²/b), so E_n ≤ H/2 eventually. One passage carries at least H/(4P+2) angular oscillation in squared-radius width at most

    2b exp(−κ log(4) / √(b log(S/b))).

Equivalently, if no such concentration occurs, some common interval of length d_j/2 for j < n is crossed more than P times. This is a necessary alternative on a single band, with neither a preselected second reference nor a limiting phase profile. For complementary estimates on two separated windows see [crossing cost](2026-12-12-crossing-cost.md).

The input H ≥ c/b in a comparable-radius band is not asserted to follow from the signed-area defect. Even with that input a Jordan arc can have very large crossing counts, and the thin surviving layer may remain hollow. The next C4c issue is to exploit the genuine continuations of such layers or returns. The concentration estimate alone supplies neither an inner reference nor an exact fourth contact.

## 4. Clearance of genuine three-contact completions

The thin layer controls the *entire* circle of prospective fourth contacts in one direction. Suppose a surviving passage has angular oscillation greater than 4π and squared-radius span w ≤ b/8. Fix any ray from q and use two independent adjacent contacts and an opposite contact on this passage in the PR203 reconstruction. For squared radii m,n,p in [u,u+w] with u ≥ b the predicted fourth squared radius ρ² lies in [u−w,u+2w]. In particular ρ² ≥ 7b/8, and |X| ≤ w/(2ρ) < min(ρ,√p). The three relative angle offsets about the fourth direction each lie in a fixed open interval of length π by the half-plane tests. Rotate the predicted fourth ray to the chosen ray. With the reference parameters running between angular extrema, each of the three angular equations can be shifted by an integer multiple of 2π to have strict opposite signs on its own two faces. Three-dimensional Miranda therefore yields three genuine vertices, with side at least ρ/√2 > √b/2. No fourth radial equation was imposed.

Thus for **every** ray a fourth completion lies on that ray at squared radius in [u−w,u+2w]. The passage also meets each ray. The distance along the ray to any such passage contact is at most 2w/√b by rationalization. In particular, writing δ(t) for the distance of Γ to all fourth completions of squares of side at least t with three vertices on Γ, the bounded-return case of §3 forces

    δ(√b/2) ≤ 4√b exp(−κ log(4) / √(b log(S/b)))

eventually. This does not furnish a continuous choice of completions, or a uniform lower bound on δ at changing scales. It quantifies how fast the square-free clearance would have to vanish.
