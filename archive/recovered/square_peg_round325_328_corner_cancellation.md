# Square Peg Project — Rounds 325–328: Corner cancellation, polygonal small-scale winding, and a rough-curve certificate

Date: 2026-10-19. These are special-case deductions from the established odd wrapping theorem of Cole Hugelmeyer (2023), *Inscribed Squares and Relation Avoiding Paths*, Lemma 1. They **do not** solve the general Square Peg Conjecture.

## 1. Square-completion setup

Orient a Jordan curve counterclockwise and let rho_D(x) be signed Euclidean distance from x to its boundary (negative inside D, positive outside). For distinct ordered points a=gamma(t), b=gamma(t+delta), set J(x,y)=(-y,x), c=a+J(b-a), d=b+J(b-a), and G_delta(t)=(rho_D(c),rho_D(d)). For square-free curves G never vanishes on the off-diagonal cylinder, and its winding for every essential loop is odd (Hugelmeyer, Lemma 1). Consequently, the existence of an essential zero-free loop with winding zero certifies an inscribed square somewhere, by contradiction.

## 2. Two-ray obstruction (rigorous)

Let L be the union of two rays based at O, with distinct non-collinear directions. No positive-side square has all four vertices in L. Three distinct vertices cannot be collinear, so exactly two must lie on each ray. In a square, a partition into two unordered disjoint pairs consists either of opposite sides (parallel supporting lines) or of the two diagonals (perpendicular supporting lines through their common midpoint). Opposite sides cannot lie on different nonparallel ray supports. If pairs are diagonals, their supporting lines meet at O, forcing O to be the square center; however two distinct points at strictly positive distances on a common ray cannot have midpoint O. If a square vertex equals O, at least one ray would contain three vertices by pigeonhole, also impossible. The straight-line limit at angle pi is likewise square-free.

## 3. Local corner index vanishes

Take an oriented infinite wedge boundary that runs inward along an incoming ray to O and outward along the second ray. Parametrize each ray with any fixed positive constant speed. For delta=1, write its two-point square-completion map H_theta(x), x in R, using the signed distance to the wedge domain. Because the wedge boundary is only the two rays, the two-ray lemma ensures H_theta(x) != 0 for all x. For sufficiently negative or positive x, a and b lie on one ray at distance large compared to their chord: c and d then lie strictly in the interior wedge, making both components negative. Hence H_theta is a based loop after joining its two tails within the negative-negative quadrant.

Continuously deform the opening angle theta within (0,2pi) to theta=pi (maintaining positive incoming/outgoing speeds). Each map remains zero-free by the two-ray lemma. On a compact interval of angles joining theta to pi, one can choose the common tail cutoff large enough that the target remains in the negative-negative quadrant for all deformations. The loop's integer winding is constant under this deformation. At theta=pi the two rays are the same straight line with the upper half-plane on the left, so H_pi(x) remains in the negative-negative quadrant: winding zero. Therefore every polygonal corner has **local winding zero**, including arbitrarily acute convex corners and all reflex corners.

## 4. Every polygon has a zero-winding short-chord loop (rigorous)

**Theorem.** Let P be any simple (possibly nonconvex) polygon with a fixed piecewise-linear, orientation-preserving boundary parametrization gamma_P. Then there is delta_P>0 such that for all 0<delta<delta_P, the two-point square-completion loop G_delta is zero-free and has winding 0.

**Proof.** Fix disjoint small neighborhoods of the finitely many polygon vertices such that in each neighborhood the polygon boundary is exactly the union of the two adjacent ray segments, and the polygon domain coincides there with its corresponding local wedge. The boundary segments between these neighborhoods are straight; for sufficiently small delta their completed square corners lie strictly to the interior side of the segment, so G_delta lies in the negative-negative quadrant. Chords with an endpoint near a vertex have all four square corners within O(delta) of that vertex whenever they could leave the local negative-negative quadrant. Rescale positions and signed distance by delta; the resulting target path is exactly the corresponding infinite-wedge loop for x in a fixed compact interval. The remaining portions are contained in the negative-negative quadrant. The winding of the full target loop is the sum of the local corner indices, all zero by Section 3. For sufficiently small delta none of these target pieces hits the origin. QED.

The theorem does NOT imply an existence proof for every Jordan curve by polygonal approximation. The safe separation delta_P and the target's zero-free margin both depend on P and can tend to zero faster than the approximation error.

## 5. Exact rational diagnostics: no square enumeration

The attached `square_peg_round325_328_corner_cancellation.py` uses Fraction-only arithmetic, imports the existing `square_peg_round323_exact_winding.py`, constructs the exact piecewise-affine two-point map for each *convex* test polygon, and computes its winding via ray crossings. It also computes the exact minimum squared distance of the whole piecewise-linear target from the origin.

- Triangle (0,0),(2,0),(7/4,1), minimum corner angle about 29.7 degrees: delta=1/20 gives degree 0 and min|G_f|^2=256/726025; delta=1/2 gives degree +2 and min|G_f|^2=1/6866.
- Thin triangle (0,0),(2,0),(199/100,1/100), corner angle about 0.288 degrees: delta=1/100 gives +2; delta=1/1000 gives 0.
- Extremely thin triangle (0,0),(2,0),(1999/1000,1/1000), angle about 0.0287 degrees: degrees at delta=1/1000, 1/2000, 1/3000 are respectively +2, +1, and 0.
- Convex hexagon (0,0),(4,0),(5,1),(4,4),(2,5),(-1,3): all tested short separations 1/20,1/100,1/1000 give 0.

The very thin triangle illustrates why a **fixed universal scale** cannot be inferred from the polygon theorem. The difference in winding across separation scales forces square configurations by degree transport, but no squares were found or counted here.

## 6. Quantitative persistence under arbitrarily irregular perturbations

**Stability lemma.** If gamma_1, gamma_2 are positively oriented Jordan parametrizations with sup_t |gamma_1(t)-gamma_2(t)| <= eta, let rho_1,rho_2 be their signed Euclidean boundary distances. Then for all x,

    |rho_1(x)-rho_2(x)| <= 2 eta.

**Proof.** Their boundaries are Hausdorff-close by eta, so unsigned distances differ by at most eta. If x lies on the same side of both curves, the same bound applies to the signed distances. If it lies on opposite sides, the straight-line homotopy between the parameterizations avoids x whenever x is farther than eta from either boundary. By invariance of winding about x, opposite sides imply that x is within eta of both boundaries, whence |rho_1(x)-rho_2(x)| <= 2eta. This proof does not require the straight-line homotopy to consist of embeddings.

The square-completion formulas are linear in endpoints with operator norms sqrt(2) and 1, so under the above bound both c and d move by at most (1+sqrt(2))eta. Since signed distance is 1-Lipschitz as a function of x, the target maps obey

    sup_t |G_1(t)-G_2(t)| <= sqrt(2) (3+sqrt(2)) eta.

Thus if the target loop of gamma_1 has a certified positive radial clearance m= min_t |G_1(t)| and m > sqrt(2)(3+sqrt(2)) eta, the two loops are homotopic without passing through 0 and have identical winding.

**Explicit rough-curve theorem.** Let P(t) traverse the triangle (0,0),(2,0),(7/4,1) linearly on each edge in periods of 3. Every Jordan parametrization gamma of the same orientation with

    sup_{t in R/3Z} |gamma(t)-P(t)| < 1/1000

has an inscribed square.

**Exact margin proof.** Take f_P(x,y)=max{-2y, x+y/4-2, -x+7y/4}. The exact rational certificate above gives |G_{f_P,1/20}(t)|^2 >= 256/726025, hence |G_{f_P,1/20}(t)|>1/54. The norms of the affine constraint gradients are 2, sqrt(17)/4, and sqrt(65)/4, all <21/10. For all x, |rho_P(x)| >= |f_P(x)|/(21/10); consequently

    min_t |G_{rho_P,1/20}(t)| > (1/54)/(21/10)=5/567.

For eta=1/1000,

    sqrt(2)(3+sqrt(2))eta < (3/2)(9/2)/1000 = 27/4000 < 5/567.

The perturbed loop therefore also has winding 0, contradicting the odd-winding theorem if the curve were square-free. QED.

This includes curves of **infinite p-variation for every finite p**. For example, modify only the interior of the bottom edge into the graph of a continuous nonnegative function h(t), supported on disjoint small intervals accumulating at an interior edge parameter. On the nth interval use a triangular wave of amplitude a_n=10^-4/log(n+2) with 2^(n^2) oscillations, returning to zero at the interval endpoints; arrange the disjoint support lengths to tend to zero. The function is continuous since a_n->0; x-coordinate remains strictly monotone so the bottom edge stays injective, and with this tiny vertical amplitude it remains disjoint from the other two edges. Its p-variation is at least sum_n 2^(n^2)(2a_n)^p, infinite for every finite p. All perturbations remain <1/1000.

## 7. Proposed next principle and caveat

The new productive object is **zero-winding clearance**, not literal matching of individual exterior episodes. Individual episodes may appear, split, or vanish in rough perturbations; their aggregate degree stays zero whenever the whole target loop maintains positive clearance from zero. For the triangle we now have an explicit *scale-dependent clearance inequality*. A general proof would need to produce a zero-winding certificate at some scale for every Jordan curve or otherwise derive a contradiction from odd winding at all scales. The polygon theorem alone cannot provide this because its safe separation and clearance may collapse under arbitrary uniform approximation.

Source: Cole Hugelmeyer, https://arxiv.org/html/2301.01340v1 (Section 2, Lemma 1).

## 8. Quantitative multiscale geometric criterion (new conditional reduction)

**Linear corner clearance.** Under the hypotheses of the polygon theorem, there are positive constants `delta_P` and `c_P` such that for every `0<delta<delta_P`,

    min_t ||G_{P,delta}(t)|| >= c_P * delta,

with G formed from signed Euclidean distance to P. Reason: after dividing by delta, each bounded corner region is exactly a fixed nonvanishing wedge target loop, and away from corners the rescaled target is a nonzero constant in the negative-negative quadrant. Finitely many corners give a positive minimum over finitely many compact normalized intervals, and the straight-edge contribution also has a positive lower bound.

**Scale-matched polygon approximation criterion.** Let gamma be any positively oriented Jordan curve. Suppose P_n are positively oriented simple polygonal parametrizations converging uniformly to gamma, eta_n=sup_t|P_n(t)-gamma(t)|, and delta_n are chosen so that G_{P_n,delta_n} has winding 0 and certified nonzero clearance `m_n=min_t||G_{P_n,delta_n}||`. If for **one n**

    eta_n < m_n / (sqrt(2)*(3+sqrt(2))),

then gamma contains an inscribed square. Equivalently, if the inequality holds along any subsequence it provides a certificate. By linear corner clearance, a sufficient (not necessary) check is eta_n < c_{P_n} delta_n / (sqrt(2)*(3+sqrt(2))).

Proof: use the signed-distance stability bound of Section 6 to transfer zero winding from P_n to gamma without a target zero; then apply Hugelmeyer's odd-winding obstruction. This is a genuinely *scale-dependent*, *curve-dependent* certificate; no side-length lower bound is assumed for all inscribed squares.

**Limitation.** Uniform C0 approximation by polygons does not itself imply the needed inequality: as polygon features become increasingly tiny or sharp, both delta_P and c_P can become arbitrarily small. Establishing such an inequality for every Jordan curve would solve the conjecture, and we do not have it. The construction isolates the exact quantitative obstacle rather than proving it away.