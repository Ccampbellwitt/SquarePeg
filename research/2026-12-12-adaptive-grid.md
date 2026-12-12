# C4c — an adaptive radial grid with additive return cost

This is a paper-level strengthening of [multiscale concentration, §§1–3](2026-12-12-concentration.md). It uses the same hypothetical fixed square-free Jordan curve, genuine simple subarc, center, squared-radius function s, lift θ, oscillation H and constants b,L,D,T,M,B,A,d_j,L_j,U_j,P_j. In particular D = 100000 T, L_j = L / 4^j, d_j = L_j/D, and U_j = A + 8πj. The lift is defined throughout because b > 0. We obtain a constant fraction of the winding without division by the number of returns, and charge only an absolute angular cost per complete grid step.

## 1. Statement

For every n ≥ 1 there is a closed interval F of squared radii of length at most 3 L_n such that

    H ≤ 5 H_F + (3D+2) [n A + 4π n(n−1)] + 3π N,
    N ≤ D Σ_{j=0}^{n−1} P_j + P_{n−1}.

Here H_F is the greatest angular oscillation on a single subarc confined to F, or zero if none exists. The maximum exists by compactness of the allowed ordered parameter pairs, since containment of the intervening image in a closed interval is closed under endpoint limits. N counts actual complete crossings of the adaptive cells defined below, between two parameter values attaining the angular extrema. It need not be replaced by its upper bound. In particular no factor U_j multiplies P_j.

## 2. Building the grid before traversing the arc

Begin at I₀ = [b,b+L]. At step j subdivide I_j into D equal closed cells. Consider each cell and each union of two adjacent cells. Mark the entire tested interval if it contains the s-image of any subarc with angular oscillation greater than U_j. Use witnesses on the original subarc, with no restriction on their parameter order.

All marked intervals fit within D/4 consecutive cells. Indeed choose one witnessing subarc for each. Its squared radii are within 2d_j of its starting level. The argument of [§1](2026-12-12-concentration.md) with half-width 2d_j shows that no two marked starts differ by at least 12600 T d_j. The preliminary step count is still at most ceil(log₂(b/d_j)) since the allowed gap is now larger. The entire marked intervals, including portions outside their witnesses, therefore have combined span at most (12600 T + 4)d_j < L_j/4. Their endpoints lie on the grid, so they can be covered by D/4 consecutive cells in I_j. Choose such a block I_{j+1}, arbitrary if there are no marks, and retain all cells outside it as final cells of depth j. Here outside refers to disjoint interiors. Only the block is subdivided at the next step.

After n steps keep I_n as one unresolved cell. Let F be its union with those immediate neighbors whose width is at most L_n. Thus F has length at most 3 L_n.

Call the union of the cells incident to a grid vertex its star (one cell at an outer endpoint). Every final cell other than I_n is unmarked at its own depth. A star containing I_n and no wider neighbor is contained in F. For any other star let j be the least incident depth, regarding I_n as depth n. Its cells are contained in I_j, and each has width at most d_j. This holds even for I_n in this case, since its neighbor is wider. A shared endpoint of the two cells is on the depth-j grid because one cell has depth j. Thus the star fits in a single cell or two adjacent cells of the subdivision at depth j. This test interval is unmarked because it contains a final depth-j cell with interior outside I_{j+1}. At most D cells and 2D stars are charged to any depth j < n. At most one cell and two stars need the bound H_F.

## 3. Two facts about lifts

A simple subarc between distinct points on a circle, staying on one closed side of that circle and avoiding its center, has absolute angular increment less than 2π. Close it by either of two simple paths strictly on the opposite side except at the endpoints. Use short radial segments and the two complementary arcs of a slightly displaced circle. The two Jordan indices about the center differ by one, each belonging to {−1,0,1}. The closing increments have opposite signs and absolute values less than 2π. Substitution gives the bound. This is the [one-sided excursion estimate](2026-12-11-connector-continuation-audit.md).

Two disjoint simple proper crossings of a common annulus, both oriented outward, have angular increments differing by less than 2π. Lift to the strip with coordinates (s,θ), translating the second lift so its lower endpoint is strictly between the first and its translate by 2π. Its upper endpoint is also strictly between theirs by planar separation of proper crosscuts, applied inside a large rectangle containing the three compact lifts away from the lateral edges. Subtracting the two endpoint differences proves the estimate. In particular a pair of traversals in opposite directions costs at most 2π in the absolute value of their **signed sum**.

## 4. Counting overlaps instead of trimming returns

Restrict to the span between angular extrema, so the absolute signed advance is H. If this span encounters at most one distinct grid vertex, it lies in one cell or star and the estimate follows with N = 0. Otherwise record the first vertex hit and repeatedly take the first hit of a different vertex. Every move is to an adjacent vertex. Uniform continuity and the positive minimum cell width make the number N of moves finite. For each move take the subarc from the last hit of the source before the recorded destination hit to that destination. These are proper cell crossings C₁,…,C_N with pairwise disjoint parameter interiors. Each depth-j cell can be traversed at most P_j times since every crossing covers its full width d_j. The unresolved cell has width L_n ≥ d_{n−1}/2 and costs at most P_{n−1} crossings. This proves the stated estimate for N.

The portion dropped before a proper crossing can oscillate on **both** sides of the source. The one-sided excursion estimate cannot be applied to that portion. Instead use the following exact identity, writing Δ for signed angular increment. Let Q_i run from the start of C_i through the end of C_{i+1}, including the intervening returns. Let E run from the initial extremum through the end of C₁ and G from the start of C_N through the final extremum. Then

    Δ(total) = Δ(E) + Δ(G) + Σ_{i=1}^{N−1} Δ(Q_i) − Σ_{i=1}^N Δ(C_i).

Indeed every proper crossing is counted twice before subtraction, and every other portion once. This includes N = 1. E and G each lie inside a star, respectively at the first and last recorded vertex. They cost at most 2 H_F + 2 Σ_{j<n} U_j together.

For each consecutive triple of recorded vertices x,y,z, the corresponding Q_i lies in the star of y. Between the end of C_i and the start of C_{i+1} the path can revisit y but cannot hit a different vertex. Thus if x = z the entire Q_i is a one-sided excursion at x, costing less than 2π. If x ≠ z, Q_i is a proper crossing of the star from x to z. For each fixed interior vertex y these through-crossings alternate in direction. Indeed the successive visits to the two neighbors switch sides exactly at such passages through y. Two through-crossings centered at the same y have disjoint parameter interiors since their indices differ by at least two. Pair them successively. The two annular crossings in a pair are disjoint including endpoints: to reverse direction they must visit the common outer or inner boundary twice. If the visits coincide, the two arcs instead share that one endpoint. In this latter case restrict both crossings to a slightly smaller annulus by moving only that common boundary inward toward the interior of the annulus. Stop each arc, oriented toward the shared endpoint, at its first hit of the new boundary. The truncated crossings are disjoint and proper, and their endpoints converge to the shared endpoint by properness and compactness. Thus the bound ≤ 2π on the paired cost holds also in the limit.

The single crossings C_i of each fixed cell likewise alternate in direction. The same pairing argument applies, including the shared endpoint case. Hence at most one unpaired through-crossing per star and one unpaired single crossing per cell remain. By §2 these cost at most 3 H_F + 3D Σ_{j<n} U_j. Reflections and paired through-crossings together cost at most 2π(N−1), and paired single crossings at most πN. Taking the absolute value in the overlap identity gives §1 since Σ_{j<n} U_j = n A + 4π n(n−1).

## 5. Consequence and limit

Take L = b/2, H ≥ c/b for fixed c > 0 as b tends to zero and use

    n = floor(κ / √(b log(S/b))).

For sufficiently small fixed κ > 0 depending on c and Γ, the depth term in §1 is at most H/4 eventually by D,A = O(log(S/b)). Thus either N ≥ H/(12π) or a single passage carries at least H/10 oscillation in width at most 3 L_n. In particular the second outcome holds if P_{n−1} = o(1/√(b log(S/b))), allowing unbounded return counts. The first outcome counts traversals on one grid with many cell widths, not necessarily repeated crossings of a fixed macroscopic interval.

The linear return cost cannot just be discarded using the single-cluster property and planar simplicity. For integer m ≥ 1 take the embedded angular graph

    s(θ) = b [5/4 + sin(θ)/8 + θ/(32πm)],    0 ≤ θ ≤ 2πm.

It stays in [b,3b/2] and radii at equal ordinary angles increase strictly turn by turn. Every full turn spans at least b/4 − b/(16m) in squared radius. Thus no interval of width below b/8 supports even one full turn, so every narrow grid test is unmarked despite H = 2πm. This example is **not** asserted square-free. Further progress requires square-specific control of the returns or an argument against the thin surviving layer. C4 remains open.

## 6. Stronger cost in separated windows

Use the notation of [the distributed crossing-cost estimate](2026-12-12-crossing-cost.md) within this section. In particular s is now normalized by R² and L = 1 + log(1/R). On the selected window of width W, every passage with s-span at most δ = c/L has angle oscillation less than K = CL. Subdivide it into m = ceil(2W/δ) equal cells. For sufficiently small R their common width lies in [δ/3,δ/2], so every grid star has oscillation bound K on every confined passage.

Applying the overlap identity of §4 to this uniform grid gives

    H ≤ (2m + 3) K + 3π N,

where N here counts complete grid steps between angular extrema. There are m cells, at most m+1 stars and two end terms. Each proper step contributes at least (δ/3)^p to a common partition sum for the normalized radial p-variation, and some cell is crossed at least N/m times with disjoint parameter interiors. At least half of these crossings have the same orientation and are pairwise disjoint even at the endpoints, by alternation.

Consequently when H/L² tends to infinity, N is Ω(H), the normalized radial p-variation sum is Ω(H/L^p), and a cell has Ω(H/L) disjoint proper crossings. If both windows have uniformly bounded normalized radial p-variation sums, then H = O(L² + L^p) for fixed p ≥ 1. These conclusions use only the narrow-passage exclusion from the distributed estimate together with simplicity. They do not give existence of the two windows.
