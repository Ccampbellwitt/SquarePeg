# A radial obstruction from a connected family of inward placements

**Scope.** This is a paper argument. It uses the same inputs as sections 2 and 7 of ChordFamilies.md, in particular [Hugelmeyer’s Lemma 1](https://arxiv.org/pdf/2301.01340) and the repository’s [connected level theorem](https://github.com/Ccampbellwitt/SquarePeg/blob/892366500f6756f55698ac64aad3c16e60ddf1f0/SquarePeg/PhaseLocalization.lean). The theorem below does not assume the boundary is a polar graph. It gives necessary conditions for a hypothetical counterexample, and a sufficient condition for square existence. There is no priority claim.

## 1. Statement

Let Γ bound the Jordan domain Ω. Orient Γ counterclockwise. Fix any O in Ω. For distinct boundary points U,V write

    Y = U + i(V−U),      Q = V + i(V−U),      s = |U−V|,
    u = |U−O|,           v = |V−O|,           r = dist(O,Γ) > 0.

Let β be the actual accumulated change of argument about O along the positive boundary arc from V to U, in radians. Do not reduce β modulo 2π. It can be negative. Call a pair inward if Y,Q are strictly in Ω and at equal distances from Γ.

**Theorem.** If Γ inscribes no square, at least one of the following holds at each O.

1. **A tangent chord.** There is an inward pair with 0 < β < π/2 and either v cos β = u or u cos β = v. In the first case the chord is perpendicular to OU and Y lies distance s beyond U on its outward ray from O. In the second case the analogous assertion holds for V and Q.
2. **Local returns at all small scales.** For every 0 < ε < 1, there is δ₀ > 0 such that for every 0 < δ < δ₀ there is an inward pair satisfying

       (1−ε/8)δ ≤ β ≤ δ,       v cos β < u,      u cos β < v.

   At one of its endpoints W, the open domain meets the outward ray again at a point P with

       P = W + t (W−O)/|W−O|,     (1−ε)s < t < (1+ε)s.

   In fact P can be taken to be a translated corner of another inward pair in the same compact connected family with the displayed angular and projection bounds. The two pairs need not coincide.

**The set of interior centers lacking alternative 1 is contained in a single straight line.** Section 8 also gives a connected family of tangent placements at one or more of the vertices of any noncollinear interior triangle.

Both alternatives require interior membership. A distant return of the boundary across an exterior gap does not by itself verify the second assertion. The return distance divided by the side can be required arbitrarily close to one at every sufficiently small angular scale. An exact return at ratio one is not asserted in alternative 2.

## 2. Selecting the angle band

Use a positive parametrization γ of period one. Write U = γ(z), V = γ(z+h) for 0 < h < 1. Here z is a parameter modulo one and h is a forward parameter gap. Then β equals 2π minus the turn from U to V along its indicated arc. This is continuous in the pair. At h approaching 0 it tends uniformly to 2π and at h approaching 1 it tends uniformly to 0, by continuity of a real lift of the polar angle on a full period and its periodic increments.

Assume square exclusion. Let ρ be the signed distance positive inside. On every fixed-gap loop the direction of ρ(Y)+iρ(Q) has nonzero degree by the half-turn result and homotopy away from the diagonal. On every compact band η ≤ h ≤ 1−η with 0 < η < 1/2 the connected level theorem therefore gives a compact connected family of inward pairs spanning the band, by taking the direction of 1+i. It gives no monotone selection in h.

We use the following elementary trimming fact. If a continuous real function on a compact connected metric space takes values at or below a and at or above b, with a < b, some compact connected subset in its inverse image of [a,b] meets both end levels. Otherwise compactness and the equality of components and quasi-components give a clopen partition of that inverse image with the two end levels on opposite sides. Adjoining the closed regions below a and above b to the respective sides disconnects the original space.

Assume alternative 1 is absent. Fix ε and a small δ < π/2, and write k = 1−ε/8. Take η so small that there are witnesses with β > π/2 and β < kδ. Trim at β = kδ and β = π/2. On that connected subset both u−v cos β and v−u cos β are positive at π/2, and neither vanishes anywhere by absence of alternative 1. Thus both are positive throughout. Trim again to obtain a compact connected family C spanning [kδ,δ] with both strict inequalities. This works even if the angle backtracks or takes negative values elsewhere.

## 3. Two estimates on a short chord

Use coordinates centered at O with U = u on the positive real axis and V = v exp(−iβ). Thus

    Y = u + v sin β − i(u−v cos β).

The inequalities imply u cos β < v < u sec β. Consequently

    |Y| > u(1 + sin β cos β),
    0 < arg U − arg Y ≤ (u−v cos β)/u < sin² β ≤ δ²,
    s² = (v−u cos β)² + u² sin² β < u² tan² β.

The argument difference here is the small positive one. Reflection and interchange of the two endpoints give the corresponding bounds for Q relative to V, with the small angular shift in the increasing direction. In particular, if W is either endpoint of any pair in C then its chord length is at most |W−O| tan δ.

Choose one pair at each extreme β of C. The two U angles at these placements, or the two V angles, have circular distance at least (δ−kδ)/2 = εδ/16 by the triangle inequality for differences on the circle. Fix that endpoint label. Use increasing polar angle for U and reversed polar angle for V, so its predicted corner always has slightly smaller angular coordinate. Let K be the projection of C onto this labeled boundary point. K is compact and connected.

## 4. A short subpath even when angles backtrack

We will prove that two placements in C can be chosen so their labeled points X,W satisfy

    the predicted corner at X lies on the ray OW,
    | |X−O| − |W−O| | < h₀,        h₀ = ε r δ/32.

Suppose to the contrary that this fails along a sequence of δ tending to zero. For the proof one can use an auxiliary path near each C. This path need not consist of genuine placements.

Record each placement by the boundary parameter of its designated point X and the positive angular shift d by which the selected angular coordinate decreases from X to the predicted corner. Thus 0 < d < δ² and the predicted ray has angular coordinate x−d, where x denotes the angle of X. These records form a compact connected set in the parameter circle times (0,δ²). Let y = |X−O|, a continuous function of the boundary parameter. There is an open neighborhood of the record set in this product on which **no two** records satisfy

    x₁−d₁ = x₂ modulo 2π,       |y₁−y₂| ≤ h₀/2.                 (1)

Indeed otherwise a sequence of such pairs approaching the compact record set would provide a forbidden match there. Being an open subset of a cylinder, the neighborhood is locally path connected. Its path components are open and so one contains the connected record set. Choose a path in that component joining the two records with angular separation at least l = εδ/16 from section 3.

There is a subpath on which the angular coordinate, lifted to real values, spans an interval of width l/4 and the oscillation of y tends to zero along a subsequence. To prove this, lift the angle on the whole path and reverse the traversal if necessary. Take a first upper hit and the preceding last lower hit to trim to a crossing of an interval of width l confined to that interval. Lift the boundary parameter along the trimmed path as well. Its image is a compact interval of length less than one, since a whole boundary circuit would include every direction from O. Choose the lower parameter endpoint in [0,1] and take a subsequence on which both parameter endpoints converge.

If the limiting parameter interval is a singleton, the oscillation of y already tends to zero. Otherwise its entire boundary arc lies on one ray, of direction θ*, since the angular widths tend to zero. One of the two end quarters of each angular interval avoids θ* modulo 2π. Trim the path to a crossing confined to this closed quarter. Its parameter image is an interval disjoint from the limiting parameter interval since its angles avoid θ*. It lies inside an interval whose two endpoints converge to the endpoints of that limiting interval. Consequently its length tends to zero. Uniform continuity gives the claimed oscillation. In the singleton case one can also restrict to a quarter. No injectivity of the angular function is used.

## 5. A path estimate from overlapping intervals

Here is the elementary comparison used on the auxiliary paths. Let x,d,y be continuous real functions on [0,1] with 0 < d ≤ D. Let H > 0. Suppose there is no pair of parameters s,t such that

    x(s)−d(s) = x(t),       |y(s)−y(t)| ≤ H.

Then, writing B = max y − min y,

    |x(1)−x(0)| ≤ 2D (1 + B/H).                              (2)

Attach to each parameter t the open interval J(t) = (x(t)−d(t), x(t)). On the set of pairs with height difference at most H the condition that J(s) and J(t) overlap is both open and closed relative to this set. In fact its only possible transitions occur at the two forbidden endpoint equalities, in the two orders.

Consider a subpath [a,b] on which both endpoint heights are at most H above the minimum m on that subpath. We claim the endpoint intervals overlap. Replace y on this subpath by max(y,m+H). Equal values of this modified function imply original height difference at most H. If the modified function is constant, compare the two endpoints by the continuous path of pairs (a,t) starting at (a,a). Otherwise split at a maximum and parametrize the two pieces from the two endpoints toward this common maximum. Normalize their modified heights to continuous functions F,G on [0,1] with values in [0,1], both starting at zero and ending at one.

For completeness the equal-height set F(s)=G(t) contains a connected set from (0,0) to (1,1). Restrict F(s)−G(t) to each segment s+t=q in the unit square, for 0 ≤ q ≤ 2. At the end with least s it is nonpositive and at the end with greatest s it is nonnegative. One proof is to approximate F,G uniformly by piecewise linear functions with all interior knot values strictly between 0 and 1, and distinct among both lists of interior knots. On the rectangular grid of their linear pieces the equal-height set consists of segments. No grid vertex is on the set except (0,0) and (1,1). Each internal edge intersection joins two pieces. The only boundary points are the two corners, each with one incident segment. Thus a polygonal arc joins the two corners. A Hausdorff limiting subsequence gives a compact connected set in the original equal-height set containing both corners. On pulling this set back to pairs of points of the two pieces of the subpath, the common maximum gives the same interval twice, so overlap holds throughout by the open and closed property. In particular the endpoint intervals overlap. This argument is the elementary two-function form of the mountain climbers lemma.

Now take a global minimum of y and traverse the path from it toward each of the two original endpoints. Write m for this global minimum. For each of those two traversals, use as marks the initial minimum, the last hits of m+H, m+2H, ... strictly below the final height, and the final point. The intermediate heights need not be bounded above. On each resulting piece the height never drops below the earlier mark because it was the last hit of that level or the global minimum. The endpoint heights are within H of the minimum on the piece. Hence the intervals at successive marks overlap, so their x coordinates differ by at most D. There are at most 1+B/H pieces on each traversal. Summing the bounds proves (2).

## 6. A return at asymptotically the same distance

On the subpaths of section 4 use H = h₀/2 and D = δ². Condition (1) rules out even the equality in real coordinates in section 5. Estimate (2) and B tending to zero give

    εδ/64 ≤ 2δ² (1 + 64 B/(ε r δ)),

or, explicitly, ε/64 ≤ 2δ + 128 B/(ε r). This is impossible along the subsequence. Thus the match claimed in section 4 exists on the original compact family C for all sufficiently small δ.

Take the two placements of that match, and write u₀ = |X−O| and w = |W−O|. Let P be the predicted corner at X on the ray OW. For δ < π/4 section 3 and the triangle inequality give

    u₀ sin(kδ) cos δ − h₀ < |P−O|−w < u₀ tan δ + h₀,
    w sin(kδ) ≤ s_W ≤ w tan δ,

where s_W is the side of the placement at W. The lower side estimate follows from the perpendicular component of the chord relative to the other endpoint’s ray. Since w ≥ r and |u₀−w| < h₀, the ratio (|P−O|−w)/s_W has lower limit at least k−ε/32 and upper limit at most (1+ε/32)/k as δ tends to zero. Both bounds are uniform and lie strictly between 1−ε and 1+ε because k = 1−ε/8. For all sufficiently small δ the point P is therefore beyond W at distance t satisfying the claimed inequalities. It is a strict interior point by the definition of C. This proves the theorem.

## 7. A separate one-sided compactness argument

A useful variant bounds the return using the actual radial reach of the entire open domain. For a unit direction e define M(e) = sup{t ≥ 0 : O+t e belongs to Ω}. Let K_λ be the set of boundary points W with M((W−O)/|W−O|) ≤ |W−O| + λ. These sets are compact for λ ≥ 0, since M is lower semicontinuous by openness of Ω.

As directions approach any fixed direction strictly from the same side and λ tends to zero, the radii of points in K_λ have at most one cluster value. Otherwise two subsequences tend to different radii. Take two directions of the higher subsequence bracketing one from the lower subsequence, all arbitrarily close to the limiting direction. Their high boundary points have nearby interior points still bracketing the low direction. By a local chart of the closed Jordan disk those two interior points can be joined in Ω in an arbitrarily small ball about the limiting high point. Choose that ball away from O and radially well above the lower limiting radius. The path crosses the intermediate ray there, contradicting the small excess λ at its low point.

Consequently for intervals shrinking in angular width and λ tending to zero, some closed quarter of each interval has radial oscillation on K_λ tending to zero. Indeed any subsequence of shrinking intervals admits a further subsequence converging to a direction, and one end quarter can be taken strictly on a single side of that direction. Apply the preceding cluster assertion. This also gives a simpler proof of a weaker assertion about the full radial reach. Fix ε = 1/2 in section 2 and suppose along a sequence of shrinking scales all designated endpoints have M(e)−|W−O| ≤ rδ/8. The compact connected projected set K in section 3 contains a full interval of angles of width δ/32, because it contains an arc between its two selected points. Take a closed quarter on which the radial oscillation of K tends to zero, using the preceding paragraph. Start at its largest angular coordinate. The predicted corner at such a point X has radius at least |X−O| + rδ/2 for small δ and angular coordinate lower by at most δ². Whenever the new angle stays in the quarter, a new point of K at that angle has radius at least the predicted radius minus rδ/8, since the prediction lies inside. Repeat at least floor(1/(128δ)) times. The fixed positive total gain contradicts the vanishing oscillation. This separate argument gives no matching upper bound on the return distance.

## 8. Exact tangencies for all centers off at most one line

Choose three noncollinear interior centers O₁,O₂,O₃. Their minimum width w is positive. Indeed for a unit vector e the range of their scalar projections on e is continuous in e and can vanish only if all three are collinear. Choose a fixed η in (0,1/2) so small that at h = η all three reverse turns β are greater than π/2, and at h = 1−η they are all smaller than π/2 and every chord length is less than w. The inequalities are uniform in the first parameter by continuity.

Let C₀ be any compact connected family of strictly inward placements spanning the two ends of this band, now allowing unequal positive distances at Y and Q. Fix one **common** placement p of C₀ at h = 1−η. Assume C₀ has no tangent placement of the first alternative at any of the three centers, ignoring the equal-distance condition. For each individual center the component of C₀ intersected with {β ≤ π/2} that contains p must meet the level β = π/2. Otherwise compactness and the quasi-component argument give a clopen neighborhood of that component inside the sublevel missing the level. This neighborhood would be closed in C₀ and open there because it lies strictly below the level, contradicting the presence of the other end of the band.

On that component the conditions

    β > 0,    u−v cos β > 0,    v−u cos β > 0

hold at the upper angle level. They define a relatively open set, also relatively closed. Indeed a limit with β = 0 would have u = v by the two weak projection inequalities. The two points would be on the same ray at the same radius, contradicting injectivity on this band. A limit with β positive and a zero projection difference would be a prohibited tangent placement. Thus all three conditions hold at p for each center separately.

Writing D = V−U, the two strict projection inequalities are exactly

    0 < (Oⱼ−U) · D < |D|².

Hence the three centers all project strictly between U and V on the line of the same chord. Their width in that direction is smaller than |D| < w, a contradiction.

Applying this to the equal-distance family shows that three noncollinear centers cannot all lack alternative 1. In particular every interior center outside at most one straight line admits an inward tangent placement. If two distinct centers lack it, their joining line is the only candidate for this exceptional line.

**A compact family of contacts.** Use the same band and multiply the first signed distance F by any exp(ℓ), where ℓ is a continuous real function on pair space. The connected level theorem gives C₀ with exp(ℓ)F = G > 0 as in section 7 of ChordFamilies.md. By the preceding argument some member of this family is tangent at a vertex of the triangle. Let T be the closure on the band of all strict inward placements tangent at one or more vertices, allowing arbitrary positive ratios. It is compact and contains a hit for every such weight. The angle and tangency conditions persist on T. In particular, the equality u = v cos β or its reverse cannot limit to β = 0 or π/2, by distinctness of U,V and positivity of their radii.

Apply the clopen argument in section 6 of ChordFamilies.md to T. There is a compact connected subset on which F,G are nonnegative, meeting both the axis F = 0 and the axis G = 0. All its base lengths are bounded below by a positive constant by compactness and injectivity on the fixed band. The two axis contacts are distinct under square exclusion. If a single center does not serve the entire subset, some placement in it is tangent at two of the chosen centers, because a finite closed cover of a connected set cannot have pairwise disjoint nonempty members unless just one is nonempty. This is a statement about tangency, with no required equality between F and G on the connected subset.

## 9. An interval of projection coefficients

There is also a direct way to locate an exceptional line and force more than a single tangent value. Take a sequence of equal-distance spanning families from section 2 with η tending to zero. In each family choose a pair at gap 1−η. Passing to a subsequence, its first endpoint tends to a fixed X∈Γ and its unit chord direction tends to a fixed unit vector e. The chord lengths tend to zero. These choices are independent of the center.

For every O off the line (O−X)·e=0, the absolute value of the coefficient

    m = (O−U)·(V−U) / |V−U|²

at those selected pairs tends to infinity, by division of a nonvanishing limiting projection by the chord length. Put R=max{|O−Z| : Z∈Γ}, μ=r/(2R) and a=r²/(r²+R²). Choose a sufficiently late family. As in section 8, in the sublevel β≤π/2 the component containing the selected pair meets β=π/2. At that level m=u²/(u²+v²) lies in [a,1−a]. Intersect the component with −μ≤m≤1+μ. The component of this intersection containing the chosen right-angle witness meets at least one of the two m boundaries, by the same clopen argument as in section 8, since the selected pair is outside the strip.

No point of the strip can have β=0. Such endpoints would be on the same ray, so m=u/(u−v), and m is either ≤−r/R or ≥1+r/R. Thus throughout this last compact connected subset we have 0<β≤π/2. The subset realizes every m in [−μ,a] or every m in [1−a,1+μ]. In particular it contains a value m=0 or 1 with 0<β<π/2, the asserted exact tangency. This also shows that one possible exceptional line passes through a boundary point X.

## 10. Consequences and limits

If every boundary point has no strictly interior point farther along its ray from O, neither alternative is possible. This includes Jordan domains star-shaped with respect to O, even with radial boundary segments. In the convention where every point of the open domain sees O by a segment in the domain, the assertion is immediate. For a nondecreasing polar lift along Γ, each boundary ray fiber is a connected radial interval. A ray begins inside, crosses that interval and is outside thereafter. This gives the same conclusion without assuming a continuous single-valued radius function.

More generally, only the tangent configurations of alternative 1 and the short placements of alternative 2 have to be tested. For example, suppose there is no inward tangent chord and that for some η in (0,1) there are arbitrarily small δ such that every specified inward pair in the band [(1−η/8)δ,δ] with both strict projection inequalities has, at both endpoints, no interior re-entry at distance in ((1−η)s,(1+η)s). A square is then forced. No condition on the other endpoints of the curve is required.

This supplies a proof of a geometric implication, without a claim that the radial graph case is new. Related broader criteria for Liouville regular curves are in [Asano and Ike, Theorem 1.6](https://arxiv.org/pdf/2609.11598). A general Jordan domain can have local folds or a genuine tangent configuration. The argument does not rule out both alternatives for all such curves.
