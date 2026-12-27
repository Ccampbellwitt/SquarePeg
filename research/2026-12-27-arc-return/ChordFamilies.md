# Chord families and a four-ray test for inscribed squares

27 December 2026. This is a partial result on Toeplitz’s problem. A square means four distinct boundary points at the vertices of a Euclidean square. Its sides and interior need not belong to the Jordan domain. No regularity beyond a Jordan parametrization is assumed in sections 1–6. Sections 7–8 impose additional geometric hypotheses.

## 1. The main geometric implication

Let Γ enclose the open set Ω, let O be any point of Ω, and put r = dist(O,Γ) > 0. For a direction t let m(t) and M(t) be the least and greatest radial distances from O to Γ in that direction. Both exist by compactness and the fact that each ray exits Ω. They need not be continuous.

**Four rays.** If Γ inscribes no square, there are four points on Γ on successive rays in counterclockwise order at angles t, t+45°, t+90°, t+135°, with radii b, f, d, a, respectively, satisfying

    d > √2 a + b,                 f > a + √2 b.

Indeed, the points of radii d and f lie farther out than two specific points strictly inside Ω. The conclusion holds separately at every O. The ray directions can depend on O. This is the theorem four_rays in SquarePeg/ArcReturnRays.lean, with the last ray as the complex unit e.

**Boundary test.** Consequently Γ inscribes a square if there is even one O such that for every angle t at least one of the following holds (write s = 45°).

    M(t+s)  ≤ m(t+3s) + √2 m(t)
    M(t+2s) ≤ √2 m(t+3s) + m(t)

In particular, a square is forced if no two boundary points at distances strictly greater than (1+√2)r lie on rays exactly 45° apart. This last implication is square_of_no_far_pair. The extremal formulation follows on paper by choosing the nearest outer-ray contacts and farthest middle-ray contacts. More precisely it is equivalent to failure of the FourRays predicate, since those four independent extrema are attained.

The enclosing annulus with outer radius (1+√2)r is an immediate special case, including equality. This annulus result is already [Gregory Chambers, On the Square Peg Problem, Theorem 1.2](https://arxiv.org/pdf/2203.02613). The proof here uses a different argument. No priority claim is made for any of these criteria. A geometric example for the directional test is a positive continuous radial graph around O with radius 1 outside an angular interval of length 30° and radius at least 1 inside it. The maximum radius on that interval is unrestricted. All points beyond the threshold have directions confined to 30°. The argument with far rays also allows multiple boundary hits on a ray.

## 2. Two inputs from topology

Choose a counterclockwise continuous injection γ from the unit circle onto Γ and the signed distance ρ, positive in Ω, negative in the exterior and zero on Γ. This function is continuous, since its absolute value is distance to a closed set and its sign is locally constant away from that set. For an ordered pair of distinct points U,V in Γ let

    Y = U + i(V−U),     Q = V + i(V−U),     F = ρ(Y),     G = ρ(Q).

A simultaneous zero yields the required square with cyclic order U,V,Q,Y. Under square exclusion the direction H of F+iG is defined on every distinct ordered pair. Two facts supply the explicit hypotheses in the Lean statements.

* The [Jordan winding theorem, Theorem 1 in these notes](https://www.math.ntnu.no/emner/TMA4175/2011v/continuousLogs2.pdf) gives change of argument 2π around any interior point, from any starting parameter. The notes state this standard result without proof. Lean calls this Positive. Reversing the displacement vector everywhere does not change the total turn.
* [Cole Hugelmeyer, Inscribed Squares and Relation Avoiding Paths, Lemma 1](https://arxiv.org/pdf/2301.01340) gives odd degree of the residual direction on the ordered pair cylinder under square exclusion. The opposite choice of sign for both coordinates just rotates H by π. The half-turn loop (z,−z) generates the cylinder since projection to the first parameter has contractible interval fibers in the gap coordinates below. Thus H restricted to that loop has no continuous real argument. In Lean this last implication is the hypothesis wrap.

The proof below is a mathematical deduction from these results. The supplement proves the implications in Lean with the two inputs visible. It does not formalize the external results or verify them from a definition of Jordan domain.

## 3. Forcing an essential connected family

Write U = γ(z) and V = γ(z exp(2πih)) where 0 < h < 1. For each fixed h the loop H has no continuous real argument since the loops are homotopic through distinct pairs. Call a circle map with no continuous real argument essential.

**Separator lemma.** Let L(h,z) be continuous and strictly negative at h = 0 and strictly positive at h = 1 for all z. The level L = 0 contains a compact connected family on which H is essential. The Lean statement front uses a function defined on all real gaps. A separator on the closed band can be extended by holding its endpoint values constant.

Choose b < 1, b ≥ 1/2 with L(b,z) > 0 uniformly, possible by compactness. In the band [0,b] the set L ≥ 0 avoids the collapsed end, so H is continuous there. If H had an argument on the compact zero level, extend it by Tietze to a continuous real function on the band. Paste its circle exponential on L ≤ 0 to H on L ≥ 0. This gives a homotopy between a loop having a continuous argument and the essential loop at b. This is impossible. The repository’s [essential_component theorem](https://github.com/Ccampbellwitt/SquarePeg/blob/892366500f6756f55698ac64aad3c16e60ddf1f0/SquarePeg/ContactPasting.lean) gives a connected component of the level on which H is still essential. Its projection to ordered pairs remains compact, connected and essential, since any argument there would pull back. No parameterized path or continuous choice of chord is required.

**Angular consequence.** Fix O and 0 < θ < 2π. Let L be the change of the continuous argument of γ−O along the arc of gap h, minus θ. Dependence on z and h is continuous by lifting the argument change starting from zero. The end values are −θ and 2π−θ. Thus there is a family as above with angular displacement θ. This uses total turn and works with repeated crossings of the same ray. On that family H is onto, since omitting a point of the circle permits a real argument. In particular it takes the direction of 1+i, so Y and Q are strictly inside at equal positive distances. This already suffices for sections 4–5.

## 4. The angular calculation

Use θ = 5π/4. Choose the inward pair above. Write U−O = a e and V−O = b λ e with a,b > 0, |e| = 1, λ = exp(5πi/4). Direct computation gives

    Y−O = (1−i)a e + ib λ e = (√2 a + b)iλ e
    Q−O = (1+i)b λ e − ia e = (a + √2 b)(−i)e.

Indeed √2 iλ = 1−i and (1+i)λ = −√2 i. As seen from O the directions of V,Y,Q,U lie at −135°, −45°, −90°, 0° relative to e, respectively. In increasing angular order these are V,Q,Y,U. The radius of Q is a+√2 b and the radius of Y is √2 a+b. Extend the ray from O through each interior point past it until it meets Γ. The extensions are strictly positive because Ω is open. This supplies the two strict inequalities, in the angular order of section 1.

## 5. Through-chords and convex containers

Taking θ = π instead puts O strictly between U and V. In particular the chord length equals |U−O| + |V−O|. The two predictions are strictly inside Ω. Every convex container K of Γ contains Ω in its interior, since a line through an interior point meets Γ on both sides and Ω is open.

Let D = i(V−U). Translate the four vertices by εD for sufficiently small ε > 0. The translated Y,Q remain in the interior of K by openness. The translated U,V lie on the open segments from U to Y and V to Q, hence in the interior of K by convexity. The translated square can now be enlarged slightly about one vertex while remaining in K. Thus **under square exclusion K contains a square strictly larger than a chord through O**.

In particular, if every boundary chord through O has length at least d and every square in K has side at most d, then Γ inscribes a square. For K the convex hull and d = 2r this gives square_of_clearance. The cap holds, for instance, if Ω contains an open disk of the inradius of its own convex hull, because a square of side greater than twice that inradius would contain a larger disk. A cap on squares in K is a sufficient hypothesis. The proof does not give d as a lower bound for an inscribed square.

## 6. Prescribing lengths and contact types

For every t in (0,min_z |γ(z)−γ(−z)|] one can use the level |U−V| = t separately on each half of the cylinder. Start at the collapsed end and finish at h = 1/2. The same pasting argument works with a weak inequality at the last loop because the original phase is defined on the entire closed side |U−V| ≥ t. The minimum is positive by compactness and injectivity. The statements fixed_length_carrier and all_small_lengths formalize this.

Another consequence on paper uses L = max(|U−V|−t, turn about O − π). For 0 < t ≤ 2r this is a separator. If its second entry is zero then the chord passes through O and its length is at least 2r. Therefore wherever L = 0 its first entry is zero. This gives an essential connected family at each such length, without requiring that the same family also have a prescribed angle. The different length and angle constraints must not be imposed on one pair without a new argument.

On any one such essential family C, choose signs j,k in {−1,1} and write A = jF and B = kG. Let ℓ be any continuous real function of the ordered pair. Multiplying F by exp(ℓ) preserves essentiality by homotopy through exp(sℓ), 0 ≤ s ≤ 1. Hitting the direction of j+ik gives a pair with A,B > 0 and exp(ℓ) A = B.

Let K be the closure of the strict sector A,B > 0 in C. A compact connected subset of K joins the set B = 0 to the set A = 0. To prove this, suppose no component met both. In a compact metric space components are intersections of their clopen neighborhoods. By compactness there is then a clopen subset containing all zeros of B and no zeros of A. Let T be its indicator. The function

    W = (B+T)/(A+1−T)

is positive and continuous on K. It satisfies WA > B when T = 1 and WA < B when T = 0. Extend log W by Tietze to the entire pair space and use it as ℓ, contradicting the required hit. This proves the claim in each of the four sectors. At the two kinds of contact exactly three square vertices lie on Γ under the assumption of no square. A connected set meeting both axes may still avoid their intersection.

## 7. A connected vertical family near a split end

Use the setting of SplitEnds.md. The normalized curve is between x = 0 and x = 1, going from X = (0,0) to Z = (1,0) on the lower arc and back on the upper arc. At the right end rotate by π to put the selected end on the left. The parameter coordinate C is Re z at X and −Re z at Z. At either end use the resulting local coordinates

    U = (u,−a),    V = (v,b),     a,b ≥ 0,      D = a+b,
    Y = (u−D,−a+v−u),     Q = (v−D,b+v−u).

The following details strengthen the existence of individual vertical pairs in the previous proof.

**One end for all weights.** Apply the [connected level theorem](https://github.com/Ccampbellwitt/SquarePeg/blob/892366500f6756f55698ac64aad3c16e60ddf1f0/SquarePeg/PhaseLocalization.lean) on each band 1/2 ≤ h ≤ b₀ < 1 to the direction of exp(ℓ)F+iG, at direction 1+i. The weighted map is still essential at the half-turn. The connected sets spanning the band have exp(ℓ)F = G > 0. The marked point exclusions, assignment of the two semicircles and limiting argument in SplitEnds.md section 3 apply since they use only interiority. For a given weight a subsequence selects one end as b₀ tends to 1.

Call a continuous pair function P a gate at that end if it is positive at the collapsed tip and P ≥ 0 implies both parameter coordinates C exceed 1/2. Each such gate is negative at the half-turn, positive at the far end of a sufficiently late family and therefore hits zero at a strict inward placement. In fact one end works for every weight and gate. Otherwise choose a failing weight and gate for each end. Combine the weights' logarithms by a continuous cutoff in Re z, agreeing with the chosen logarithm at the left when Re z ≥ 1/2 and at the right when Re z ≤ −1/2. Its selected end contradicts the failure there. This is balanced_end.

Apply the clopen argument of section 6 to the closure of the strict inward hits on each fixed gate at this end. We obtain a connected compact set meeting both residual axes. For example take P equal to t minus the maximum of u,v,|a|,|b|. This is a gate for all sufficiently small t by compactness and injectivity. At strict inward hits u,v > D, so the maximum equals max(u,v).

**Vertical alignment.** Choose a sufficiently small t. Use the lower and upper height records from section 4 of SplitEnds.md, at parameter coordinates α and β sufficiently close to 1 that on either arm C ≥ min(α,β) implies horizontal distance < t. A record having horizontal distance at least its partner's is impossible at a strict inward placement. For example, if v ≥ u for an upper record, then Q is at height b+v−u ≥ b and strictly below v since u > D. Move it slightly upward below v and then left to Γ. This gives a strictly larger height in the record's box. The lower record works by reversing roles and vertical signs.

Set A = C(z)−α, B = C(w)−β, d = u−v. Use the gate

    P = min(t−extent, max(min(A,B), min(A,d), min(B,−d))).

At a strict inward zero the maximum is nonnegative. Either u ≥ v and A ≥ 0 or v ≥ u and B ≥ 0. Thus extent < t, and the maximum is exactly zero. If d > 0 we must have A = 0, forcing the lower record to lead. If d < 0 we must have B = 0, forcing the upper record to lead. Both are excluded. Hence u = v. Neither endpoint can be its record, and A,B have opposite signs.

The bridge on the closure of these strict hits is compact, has equal horizontal coordinates throughout and stays away from the tip where P is positive. The only possible coincident parameters on the two closed semicircles are the two cuts, and the gate excludes both collapsed cuts. Thus its horizontal coordinate is positive, bounded above by t, and F,G ≥ 0 with F+G > 0 throughout. This is ContactArc.obstructions. The lower bound can depend on the chosen records.

**Exchange intervals.** Suppose continuous real functions of the horizontal coordinate alone give both residuals on all sufficiently near strict vertical hits. This is VerticalTrace. For ordinary local graphs −a(x),b(x) take the signed distances at (s,−a(x)) and (s,b(x)) with s = x−a(x)−b(x). The projected connected compact set is an interval. Continuity transports the residual identities to its closure. There are zeros of opposite types and no common zero there. Between two ordered zeros of opposite types take the last zero of the first type and then the first zero of the second type. Both residuals are strictly positive in between. Since t can be arbitrarily small, these exchanges are required arbitrarily near one common end. Blocking exchanges in both orders at both ends forces a square by square_of_no_exchange.

## 8. Exact examples and two further tests

The alternating graph of SplitEnds.md has a known square of side 1/4. It has equal positive interior distances at vertical placements arbitrarily near the ends. It is a useful test of whether those individual placements suffice for the new connected conclusion.

In units of a dyadic cell d, take x in [1/2,1]. Use the piecewise linear heights A,B of Alt.md, extended by the same scaling into the smaller cells. At s = x−A(x)−B(x) the two gains are A(s)−A(x) and B(s)−B(x). Throughout the cell s is strictly positive and less than x. The predictions are strictly inside exactly when both gains are positive. A zero of a gain corresponds to boundary contact because both original heights are positive there. VerticalCheck.py partitions the cell at all original knots, preimages of smaller knots under the affine pieces of s, and zeros of the affine gains. With exact fractions, 35 partition points suffice. The locus of simultaneous nonnegative gains is exactly

    [1/2, 2161/4320]  ∪  [9491/9560, 1].

There the upper gain is strictly positive. Only the lower one vanishes, at the two interior endpoints displayed above. Scaling proves this on every cell. Reorienting the other end merely swaps labels. Thus no exchange is possible near either tip. Independently, Alt.md proves there is no inward placement even allowing unequal horizontal distances with max(u,v) = 5d/8. The latter proof applies to a window of geometric inequalities, beyond exact graphs.

Leak.md gives a separate theorem relaxing the dividing line to quadratic bounds on crossings of a diameter. It includes a Jordan example winding into a narrow spiral. The assumptions and their Lean status are recorded there.

## 9. An explicit limit on the method

Consider the boundary of the thin slit annulus

    0.99 < |z| < 1,       1° < arg z < 359°,

where arg takes values in [0°,360°). The two circular arcs and two radial sides form a Jordan curve. It has the square with angles 45°,135°,225°,315° on the unit circle.

For **every** interior O, the four-ray inequalities of section 1 hold somewhere. Let the inward direction from O toward the origin have angle 0 in a local frame. Try the four directions −67.5°, −22.5°, 22.5°, 67.5° all offset by the same δ, with two choices δ = −5° and δ = 5°. Each outer ray hits the boundary at distance less than 0.05. Indeed after traveling 0.05 its squared distance from the origin is at most

    1 − 2(0.99)(0.05)(1/4) + 0.05² = 0.97775 < 0.99²,

since cos(72.5°) > 1/4. By continuity the ray has already exited. Each middle ray reaches the unit circle at distance greater than 0.8, by projecting the vector to the origin along that ray and using 0.99 cos(27.5°) > 0.8. At most one of these four middle-ray hits lies in the missing two-degree arc. Two hits would be separated by at least 2(0.8) sin(5°) > 0.13, whereas that arc has diameter less than 0.035. Thus one offset has both hits on the retained arc. They satisfy both strict inequalities since (1+√2)0.05 < 0.8.

At every O the radial through-chord has length 0.01 and the hull contains a square of side √2. Thus the chord cap also fails everywhere. This proves that a search for a center where either elementary boundary test works cannot settle the general conjecture. It does not establish the full inward or connected-family conclusions on this example. The distinction matters because a distant boundary hit can lie beyond a large exterior gap. One remaining problem is to use actual interior membership and continuity across the families to rule out all square-free curves. No argument here forces simultaneous zeros in general.
