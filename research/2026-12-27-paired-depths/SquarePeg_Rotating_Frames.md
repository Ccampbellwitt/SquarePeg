# Rotating frames, radial support and returns near a tip

27 December 2026 · Square Peg research · Companion to the Diamond and Cross supplement

**Status.** The unrestricted conjecture and C4 remain open. This note proves two tests for an inscribed square, a quantitative restriction at every interior center, and a local restriction on how a family can approach a support point. Sections 1–4 distinguish the Lean results from their paper consequences. The localization in sections 5–7 is a paper proof with checked scalar and intermediate value lemmas.

## 1. Results in geometric terms

Let Γ be a Jordan curve with bounded domain Ω. Fix any O in Ω and any positive r no larger than its Euclidean distance to Γ. For a unit vector e write

    h(e) = max { (W−O)·e : W ∈ Γ },
    m(e) = min { t > 0 : O+te ∈ Γ },
    D(e) = h(e) − m(e).

The dot denotes Euclidean projection. Every ray meets Γ. The radial support deficit of Z ∈ Γ is

    g(Z) = h(e) − |Z−O|,       e = (Z−O)/|Z−O|.

A support line perpendicular to e is at distance g(Z) beyond Z. The point attaining h(e) can be off the ray. The function g is continuous on Γ, whereas no continuity of m is required.

**Test A, verified implication in Lean.** Choose any angle δ between 0° and 90°, excluding 0°. If Γ has no square, some compact connected part of Γ consists entirely of points satisfying

    g(Z) > r sin δ

and contains two bearings at angular distance at least 90° − δ. Consequently, failure of this condition for just one O, r and δ proves a square exists. A farthest point from O has zero deficit, so any such connected part is a proper subarc or a singleton. The angular distance is the shorter angle between two rays.

In particular a hypothetical counterexample needs a single arc with deficit strictly over r/2 spanning at least 60°. At the same threshold the set of all qualifying directions has total angular length at least 120°. Section 3 gives the latter paper deduction and an integral test.

**Test B, paper theorem.** Suppose a finite set of rays from O has D(e) = 0 on each ray, with successive circular gaps at most 180°. Each selected ray meets Γ at just one point E, and the perpendicular line there supports Γ. If there is no square, at least one selected E must have all three properties below.

1. Except for E, the nearby curve lies strictly in the 90° cone about the direction from E toward O, with one local arm on each side of that axis.
2. Arbitrarily close to E, on **each** arm there are distinct boundary points at the same signed transverse height. There are simultaneous outward returns to Ω from opposite arms, by exactly the same translation, as specified in section 6.
3. On at least one arm there are distinct points on a common ray from O arbitrarily close to E. In fact, an exact radial return into Ω occurs at a distance equal to a positive square side in the construction.

To force a square, it suffices to rule out any one of these properties at each selected E. Different points may fail different properties.

**Diameter corollary.** Suppose a segment joining two points at maximum distance on Γ has its open segment in Ω. At each end suppose that one local arm has injective projection onto the line perpendicular to the segment. Then Γ inscribes a square. Indeed take O at the midpoint. Both perpendicular end lines are supporting, since projecting past either would increase distance from the opposite end. The two antipodal rays qualify. The same proof works for any interior chord with those perpendicular support lines. The rest of the curve may fold. No global graph assumption enters this corollary.

## 2. Two connected families

Parametrize Γ counterclockwise by γ. Let ρ be signed distance, positive inside. For an ordered pair of distinct boundary points U,V put

    Y = U + i(V−U),      Q = V + i(V−U).

Here i is a positive quarter turn. Simultaneous boundary membership of Y,Q gives the cyclic square U,V,Q,Y. Its edges need not stay in Ω. In proving necessary conditions assume this never happens.

We use two external inputs. The [Jordan winding theorem, Theorem 1](https://www.math.ntnu.no/emner/TMA4175/2011v/continuousLogs2.pdf) gives one positive turn about every interior point. [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340) gives odd degree of the normalized residual ρ(Y)+iρ(Q) on a generating loop in the open cylinder of distinct ordered boundary pairs under square exclusion. Reversing both signs leaves the degree unchanged. Only nonexistence of a real argument on the half-gap loop is needed. Lean retains these two facts as explicit hypotheses named Positive and wrap.

For any nonempty compact connected metric parameter space X, prescribe continuously an interior center P and an angle θ in (0,2π). Both may depend on x ∈ X and on the two boundary parameters, including coincident parameters. There is a compact connected set of parameter and pair triples projecting onto X, with the directed angle from U−P to V−P equal to θ, with either prescribed condition below.

* In the first construction Y belongs to Γ and Q lies strictly inside. See `triangle_sweep`.
* In the second both corners are strictly inside and have the same boundary distance. See the repository's [moving_angles](https://github.com/Ccampbellwitt/SquarePeg/blob/737ddbccb62d22e94ab53fa213fbd56cfcb797c0/SquarePeg/ArcReturnMoving.lean) at k = 1.

For the first construction take the residual direction i, and for the second use the direction of 1+i. On a closed band of forward parameter gaps l ≤ gap ≤ 1−l, the [spanning level theorem](https://github.com/Ccampbellwitt/SquarePeg/blob/737ddbccb62d22e94ab53fa213fbd56cfcb797c0/SquarePeg/PhaseLocalization.lean) gives a compact connected set S at that direction meeting both ends. This uses the nonliftable residual on the middle loop. On X times S, subtract θ from the actual change of argument around P along the indicated arc from U to V. Compactness and continuity give strict opposite signs at the two ends for l sufficiently small, uniformly in x. The [continuum projection theorem](https://github.com/Ccampbellwitt/SquarePeg/blob/737ddbccb62d22e94ab53fa213fbd56cfcb797c0/SquarePeg/RootProjection.lean) gives a compact connected zero set projecting onto X. Take its continuous image in X times the pair torus.

These are separate families. Within either one no continuous choice of a pair for each parameter is assumed. In sections 3 and 5–7 the second construction supplies the strict inequalities. Section 4 uses actual three-boundary-point contacts.

## 3. Support deficits and angular length

Take P = O and θ = π+x. Put u = |U−O|, v = |V−O|. In positively oriented axes pointing first at V, write a = u cos x and b = u sin x. The exact coordinates relative to O are

    U = (−a,b),           V = (v,0),
    Y = (b−a,v+a+b),      Q = (v+b,v+a).

The two radial components of the translation i(V−U) are v sin x at U and u sin x at V. An interior point projects strictly below the boundary support in any direction, as one can continue a ray from it until it hits Γ. Thus for the second construction

    g(U) > v sin x,        g(V) > u sin x.

Fix δ ∈ (0,π/2] and sweep x through [δ,π−δ]. The two endpoint projections are compact connected subsets of Γ with g > r sin δ. They may overlap. At the two end placements the relative bearing changes by π−2δ. By the triangle inequality on the circle, at least one endpoint moves by angular distance at least π/2−δ. This proves Test A. See `frame_excess`, `strict_linked_patches`, `bearing_spread_full` and `square_of_no_strict_wide_recess`. The first construction gives the weak inequality and keeps Y on Γ, as recorded in `linked_patches`.

**Angular-length consequence, on paper.** The two compact bearing images I,J are circular arcs, points or the whole circle. Both lie in {D > r sin δ}. If disjoint, their difference set on the circle has length at most the sum of the two lengths, by lifting the arcs to intervals. Their differences cover an arc of length π−2δ. If they intersect, their union is connected and contains two bearings separated by π−δ at x = δ. In either case

    length { e : D(e) > r sin δ } ≥ π−2δ.

There is a positive length of directions with D > r. Indeed choose the second sweep on [π/4,3π/4]. On its compact middle fiber at π/2 both deficits are strictly greater than r. By compactness this persists in a neighborhood within the sweep. Trim to a connected subfamily covering a smaller nontrivial middle interval, using the trimming fact in section 5. At least one bearing varies there. Hence the displayed bound is strict for δ sufficiently close to π/2.

The first-hit function m is lower semicontinuous by compactness of the boundary and the uniform positive clearance, so D is measurable. Integrating superlevel lengths gives

    ∫₀²π min(D(eθ),r) dθ  >  r ∫₀¹ (π−2 arcsin t) dt  =  2r.

Thus an integral at most 2r at one center suffices for a square. It is the geometry of the two connected images that gives the length bound. A collection of unrelated witnesses at individual angles would not justify it.

## 4. Prescribing the entire offset interval

For the first sweep choose the parameter s in [−r,r]. Request the angle π+x with

    x = π/4 + arcsin(s/(√2 u)).

It is continuous even at coincident base parameters because u ≥ r. We have 0 ≤ x ≤ π/2 and b−a = s. Therefore one compact connected family of actual inward triangles meets every prescribed offset s, with the first axis directed from O toward the actual V. In these axes

    U = (−a,b),        V = (v,0),
    Y = (s,v+a+b),     Q = (v+b,v+a).

Here a,b are nonnegative and a+b ≥ u ≥ r. Both coordinates of Q are at least r, with sum at least 3r. The vertical coordinate of Y is at least 2r. Also

    |U−V|² = b²+(v+a)² ≥ 2r²,
    |Y−O|² = 2u²+v²+2v(a+b) ≥ 5r²,
    |Q−O|² = u²+2v²+2v(a+b) ≥ 5r².

The lower bound on the side applies to these forced triangles, whose fourth vertices are interior. It gives no lower bound on a square obtained by contradiction. See `dial_spec`, `frame_coordinates`, `frame_estimates` and `rotating_frames`. The more general `offset_sweep` lets the center and offset depend continuously on the parameter and both vertices. For example, taking the product of a compact connected set of centers of clearance ≥ r with the offset interval yields one joint connected family. Individual fibers need not be connected.

**The earlier fixed-frame alternatives on this same compact set, on paper.** In any fixed axes, take the short and long coordinates to be the smaller and larger absolute coordinate values. Suppose no Y has short coordinate > r and long coordinate ≥ 3r/2. Since |Y−O|² ≥ 5r², every Y has short coordinate ≤ r and long coordinate ≥ 2r. The four possible closed regions are disjoint, so connectedness lets us relabel the fixed axes by quarter turns to put every Y at (X,L) with |X| ≤ r and L ≥ 2r.

Let e denote the unit vector toward V in the fixed frame, and put y = v+a+b. Then Y−O = e(s+iy), so the vertical component of e equals (sL−yX)/|Y−O|². At s = ±r we have L ≥ y by equality of the two squared lengths. The vertical component is nonpositive at −r and nonnegative at r. It vanishes somewhere. At that point e points right, since pointing left would give L = −y. This gives the axial alternative with exactly the simultaneous bounds above. It works separately for every orientation on this same compact set, with Euclidean clearance r. The earlier diamond test also allows some larger frame-dependent clearances.

## 5. How a family can approach a supporting point

This section proves the localization used for Test B. Suppose the stated finite set of support directions exists. Write β = π−x. In the second construction take x from 0 to π−ε, for arbitrarily small positive ε. Thus β covers [ε,π]. Both endpoint deficits are strictly positive even at β = π. The bearing of U is that of V plus β modulo 2π.

Neither endpoint can cross a selected ray because its unique boundary point has zero deficit. Each endpoint stays in one open sector between successive rays. The sectors must differ because the bearings are antipodal at β = π and no open sector exceeds a semicircle. For a sequence ε decreasing to zero, fix the same ordered pair of sectors by passing to a subsequence. Their closures must meet because the separation tends to zero at the small ends. For sufficiently small β the bearings straddle a common selected ray, with U counterclockwise and V clockwise from it. With two antipodal rays the order determines which common ray. This uses just the fixed circular order of a finite partition.

Let E be its unique boundary point. Both endpoints approach E uniformly as β tends to zero along these sets. Otherwise a compactness limit would give another boundary point on the selected ray. The two translated corners approach E as well.

**Trimming fact.** If a continuous real function on a compact connected metric space spans [a,b], a compact connected subset in the inverse image of [a,b] meets both levels. Indeed, if no component of this inverse image meets both ends, equality of components and quasi-components in a compact Hausdorff space and a finite subcover give a clopen partition separating the two compact level sets. Adjoin the closed portions below a and above b respectively. This disconnects the original space. Equivalently this follows by trimming arbitrarily fine finite chains and taking a Hausdorff limit.

Choose a sufficiently small fixed b > 0 and trim each late family to ε ≤ β ≤ b. Take E as zero and O = (−R,0), where R = |E−O|. The domain lies strictly to the left of the supporting line. In a small neighborhood of E the only boundary point on the horizontal axis is E. The two local arms have opposite signs of their heights since U and V approach E from opposite sides. The coordinates are

    U = (−s,u),        V = (−t,−v),       H = u+v,     d = t−s,
    Y = (−s+H,u−d),    Q = (−t+H,−v−d).

Here u,v are now positive transverse heights. We choose the neighborhood with s,t < R/2. Since Y,Q are strictly interior we have s,t > H. At β = b both endpoints stay a uniform positive distance from E. If one tended to E, the depth bound would force H to zero and both bearings to the selected ray, contradicting b > 0.

The projections onto each local arm are connected and extend from arbitrarily near E to that fixed positive distance. The arms are intervals in the Jordan parametrization. Consequently **every fixed point sufficiently near E on either arm, other than E itself, occurs in every sufficiently late trimmed family** for that b. This is the only coverage needed below. In particular the two arms have |height| strictly less than depth, proving the first property. Shrinking b as needed gives this argument arbitrarily close to E, with the same selected ray.

## 6. Opposite tilts and two simultaneous returns

Fix b as above. Work on small compact initial subarcs including E, so every point except E satisfies the cone bound. At height scale a > 0 put

    A₊(a) = least depth on the upper subarc at height ≥ a,
    A₋(a) = least depth on the lower subarc at height ≤ −a,
    A(a)  = min(A₊(a),A₋(a)).

All three approach zero as a decreases to zero. They are at least a. For the upper subarc set k = a/A₊(a) and maximize

    min(height,a) − k · depth.

A point realizing A₊ has score zero, so a non-tip maximizer exists even in a tie with E. It has depth s ≤ A₊(a) and tends to E. For small a take a sufficiently late trim containing this U, with its associated V. The associated point tends uniformly to E as the maximizer tends there, since H < s and any limit of V lies on the selected ray.

Continue horizontally right from Y to the boundary. The hit stays local because the distance to the supporting line tends to zero. If the height is positive, its score is at most the chosen maximum. At nonpositive heights its score is at most zero. Moving right increases the score. Thus

    min(u−d,a) − k(s−H) ≤ min(u,a) − ks.

It follows that d ≥ kH > 0. This is `tip_score_sign`. Reflection in the horizontal axis and interchange of U,V give a lower-arm placement with d ≤ −aH/A₋(a) < 0. Reflection and interchange also swap the two translated corners, so both remain interior.

These two maximizers and the ones in section 7 below can all be required on the same late trim. No selection of a continuous path is used. By connectedness there is a placement with d = 0. Now the two original marks have the same depth and

    Y = U+(H,0) ∈ Ω,        Q = V+(H,0) ∈ Ω,        |U−V| = H > 0.

Continuing right from both interior points gives new boundary points at the respective original heights. Their distances from E tend to zero as the chosen neighborhood shrinks. Thus on each arm the transverse coordinate repeats arbitrarily close to the tip. This proves the second property.

## 7. An exact radial return is also forced

This time maximize min(|height|,a) − k · depth over both local arms with k = a/A(a). As before take a non-tip maximizer. After reflection and interchange if necessary let it be U. Then s ≤ A(a) and d ≥ kH. In addition to the preceding upper estimate, the horizontal ray from Q gives

    min(v+d,a) − k(t−H) ≤ min(u,a) − ks.

If d ≥ H, then H² ≤ A(a)d because H < s ≤ A(a). Otherwise both translated depths are strictly smaller than s, so the score inequalities force u−d < a and v+d < a. Adding gives H < 2a. In both cases

    H² ≤ 2 A(a) d.

Before relabeling the right side uses |d|. This estimate is `tip_score_tilt`. Taking a so small that 2A(a) < R/2 gives a positive-tilt placement with (R−t)d > H² in the chosen labeling. The opposite tilt from section 6 also occurs on the same trim. Use connectedness first to get d = 0, and then apply the intermediate value theorem to

    (R−t)d − vH.

It is negative at zero tilt and positive at the large tilt. At a zero we have

    Q−V = (H,−d) = [H/(R−t)] (V−O).

The multiplier is positive. Thus Q is strictly beyond V on its ray from O and is interior, at distance |U−V| from V. This connected-set argument is `tip_crossing`. In the reflected case the return is at U instead. Extending the ray until it next reaches the boundary gives a second point on that ray. It too approaches E, since the extension lies before the supporting line and has vanishing length in the limit. Passing to a fixed arm along a subsequence proves the third property.

The horizontal and radial returns can occur on different placements. Neither is a boundary equality for the missing square. The true square side in the local construction may shrink to zero.

## 8. Checks against two shortcuts

**Rotation alone.** The earlier fixed-frame disjunction cannot force a switch just by connectedness. Consider T(0) = 0 and T(z) = z exp(i k log|z|) elsewhere, with k = 40π/log 2. This is a plane homeomorphism with inverse obtained by replacing k by −k. Use the inverse image of the open radius-4 sector running counterclockwise from T(U) to T(V), where

    U = 1−2i,    V = 2−2i,    Y = 1−i,    Q = 2−i.

Its opening is arctan(1/3) + π(20 log₂(8/5) − 12), between 3π/2 and 2π. The bounds follow from 2⁸¹ 5¹²⁰ < 8¹²⁰ < 2⁸² 5¹²⁰ and arctan(1/3) < π/4. The relative argument of T(Q) from T(U) is arctan(3/4). Also T(Y) = T(V)/2. Hence U,V,Y are on the boundary and Q is interior.

Multiply the four marks by λ exp(−ik log λ) for 2^(−1/20) ≤ λ ≤ 1. This scales their T-images radially and gives a compact connected family with Y going through every direction. Every interior O has clearance less than 0.2, since radial contraction by a factor at least 2^(−1/20) > 19/20 meets a spiral arm. Any allowed diamond radius R in the previous test is therefore less than 0.2√2. In any fixed axes take Y in the signed diagonal direction opposite O, using the spiral tip as the origin to choose signs. Both absolute coordinates relative to O are at least λ > 3R/2.

Yet this family can miss even offset zero. Choose an interior O of modulus 3.8, diametrically opposite the V-arm point at that radius. For each scaled pair Y′ = V′/2 and |V′| < |O|. Its signed offset along V′−O is positive, since twice its product with |V′−O| is at least (|O|−|V′|)(2|O|−|V′|). The family lacks the stronger sweep. The curve itself has squares on the outer circular arc. This rules out a shortcut using only the weaker disjunction.

**Support inequalities alone.** Even the strict projection estimates allow a switch across a supported direction. At O = 0 use the radial graph with radius

    L(t) = max(1, 10 − 100 dist(t,(2π/3)ℤ)),

with angles in radians. The three peaks give h ≥ 5 everywhere. For 0 ≤ x < π put φ = (π−x)/2 and take U,V at arguments φ,−φ. Their bearings have the requested relative angle π+x. For 0 < φ ≤ 0.09,

    h(±φ)−L(±φ) ≥ 100φ−5φ² > 20φ ≥ L(φ) sin x.

For 0.09 ≤ φ ≤ π/2 the deficit is at least 4 and L = 1. Thus the two projection inequalities hold throughout, although the two arms meet at a support as φ decreases to zero. These marks need not have both translated corners inside. For small φ the two radii are equal, the translation is horizontal, and the local heights on each arm are injective. Actual simultaneous interior returns are excluded there. This is why the tip analysis uses the locations of Y,Q.

## 9. What remains

For every interior O the hypothetical counterexample must pass Test A and the angular-length test. At a center with a finite collection of zero-deficit rays whose gaps are at most a semicircle, one of those rays must end in the specific repeated folds proved above. At other centers the zero-deficit directions are confined to a closed semicircle with no antipodal pair. Indeed if they were in no closed semicircle, the open sets of unit vectors having negative dot product with each respective direction would cover the unit circle. A finite subcover would give a finite collection with all gaps less than π. An antipodal pair alone also suffices.

Two gaps remain in this approach. An arbitrary domain need not furnish the required supporting rays at a chosen center. Even with suitable rays the local folds have not been contradicted. One concrete next target is to use the order of the two horizontal re-entries and the radial re-entry on the same two local arms. Any argument combining them must justify the passage between their different placements and keep a positive side when imposing the missing boundary condition.

**Verification boundary.** The archive includes the Lean sources and a fresh check log. The two winding inputs, the interpretation for Jordan curves, the integral estimate, the fixed-frame corollary, the localization and maximization arguments, and the examples are outside the Lean audit. The implications for the connected sweeps, the support inequalities and Test A, the capped-score estimates and the final connected-set crossing are checked. No claim of priority or independent peer review is made.
