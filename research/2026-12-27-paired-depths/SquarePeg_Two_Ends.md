# Inscribed squares with two controlled ends

27 December 2026 · Square Peg research · C4 and the unrestricted conjecture remain open

## Result

Let a Jordan curve Γ bound the open domain Ω. After a rigid motion suppose that the closed horizontal segment from (a,0) to (b,0) lies in Ω, with a ≤ b. At either endpoint E, write d for outward horizontal distance and y for signed vertical displacement. At the left use d = a − x. At the right use d = x − b. The bounds below apply to the corresponding closed half-plane d ≥ 0.

At each end choose its own positive half-width B and positive clearance R ≤ dist(E,Γ). Assume that boundary points in that half-plane satisfy

1. |y| ≤ B.
2. When 0 ≤ d < 2B, the stronger bound d² + y² < 5R² holds.

**Then Γ has four distinct vertices of a square.** The part in a < x < b may fold, have unbounded variation or approach the axis arbitrarily closely across different examples. There is no prescribed lower clearance along the middle. The whole segment must remain interior. No condition is imposed on where the edges of the resulting square lie.

The Lean theorem is `square_of_boundary_ends`. It is stated in these horizontal coordinates and takes the two standard winding inputs below as hypotheses. The deduction for Jordan curves uses those inputs on paper. No claim of priority is made.

### Two ways to check the ends

* If B = R then condition 2 follows from d < 2B and condition 1. Thus, at each end one may use a disk centered at E whose open interior lies inside Ω, and require the whole outward portion of Γ to fit in the strip between the two horizontal tangents to this disk. The disks can have different radii. See `square_of_end_strips`.
* More generally, it suffices to have condition 1 and, just for d < 2B, the bound |y| ≤ B − md for some 0 ≤ m ≤ 1/2 satisfying B²(5−4m+4m²) ≤ 5R². Indeed d² + (B−md)² is strictly below its value at d = 2B on the half-open interval. See `EndBounds.of_taper`. Outside the first 2B the end may widen again up to the original strip. A straight wedge with R = B/√(1+m²) meets the numerical threshold for all those slopes, provided the rest of the curve respects that clearance. To check this, expand the inequality and use m(2m−1)(2m²−m+4) ≤ 0.

For a concrete nonconvex example, start with two unit disks centered at (−4,0) and (4,0), joined by a narrow open horizontal rectangle running between the centers. Inside |x| < 1 attach a tall vertical lobe to the rectangle. Both ends have B = R = 1. The middle can be made arbitrarily tall, and the connector arbitrarily thin. Many further deformations in the middle are allowed so long as the Jordan property, the segment and both end clearances are preserved.

## Proof

### 1. Convert winding into a contact with a moving center

Let γ parametrize Γ counterclockwise. Use signed distance ρ, positive inside. For distinct ordered boundary points U,V put

    Y = U + i(V−U),     Q = V + i(V−U).
    F = ρ(Y),           G = ρ(Q).

Simultaneous vanishing gives the square U,V,Q,Y. Assume there is no square. The direction H of F+iG is then defined on the open cylinder of distinct ordered parameters.

The two external inputs are the following.

* Positive orientation gives total turn 2π about every interior point. See [Jordan winding theorem, Theorem 1](https://www.math.ntnu.no/emner/TMA4175/2011v/continuousLogs2.pdf).
* [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340) gives odd degree of H on a generator of this cylinder under square exclusion. Reversing both signs has no effect on nonvanishing of the degree. The argument needs only that the half-gap loop has no continuous real lift.

Choose a continuous interior center P(Y), defined on the plane, and a continuous function f of the ordered parameters on the whole torus with values in [0,1]. Some distinct pair has Y on Γ, Q strictly inside, and directed angle from U−P to V−P equal to

    π + (π/4) f.

Indeed subtract this requested angle from the true turn along the marked forward boundary arc about P(Y). On the two ends of the gap cylinder the difference is strictly negative and strictly positive respectively. The repository's [front theorem](https://github.com/Ccampbellwitt/SquarePeg/blob/737ddbccb62d22e94ab53fa213fbd56cfcb797c0/SquarePeg/ArcReturnFront.lean) gives a compact connected subset of the intervening zero set on which H still has no real lift. Hence H takes the positive vertical direction there. This establishes the assertion without choosing a continuous branch of contacts. See `adaptive_contact`.

### 2. Switch the requested angle without losing the contact

Take P to be the nearest point of [a,b] on the real axis, obtained by clamping Re Y to [a,b]. The following two sets of parameter pairs are closed in the compact pair torus.

* E consists of pairs with Re Y ≤ a or Re Y ≥ b.
* M consists of pairs with Y on Γ, a ≤ Re Y ≤ b and |Y−P|² ≥ 5 min(|P−U|,|P−V|)².

The sets are disjoint. At either dividing line d = 0, condition 2 gives the strict opposite of M's distance inequality by the clearance at that endpoint. Urysohn's lemma gives continuous f equal to zero on E and one on M.

Every contact from section 1 belongs to E or M. To see this write the chosen turn as π+x with 0 ≤ x ≤ π/4. If u = |U−P| and v = |V−P|, direct expansion gives

    |Y−P|² = 2u² + v² + 2uv(cos x + sin x) ≥ 5 min(u,v)².

Thus an end contact uses exactly 180°, and a middle contact uses exactly 225°. See `two_views` and `disjoint_regions`.

The same transverse bounds hold for interior points in the ends, with strict strip inequality. From an interior point extend a vertical ray away from the axis until it meets Γ. This preserves d and strictly increases |y|. The formal argument uses positive winding to obtain a boundary point on that ray. See `EndBounds.inside` and `EndBounds.cap`.

### 3. Exclude an end contact

Translate the endpoint P to zero and rotate the right-end picture by 180° if necessary. Then Y = −d + ib with d ≥ 0 and |b| ≤ B. Here b denotes the transverse coordinate only. Since the angle is π, P lies strictly between U and V. Write D = V−U and U = −hD for 0 < h < 1. Pythagoras gives

    |Y|² = |U|² + |V−U|² ≥ R² + (2R)² = 5R².

We show d < 2B, contradicting the near bound. Suppose d ≥ 2B. Write A = 1−h+h² ≥ 3/4. The exact coordinates satisfy

    (1+h²) Re Q = b−Ad,          (1+h²) Im Q = d+Ab,
    (1+h²) Re U = −h(hd+b),     (1+h²) Im U = −hd+h²b.

Thus Q lies in the end and d+Ab < (1+h²)B. For h ≤ 1/2, use b ≥ −B to get d < (2−h+2h²)B ≤ 2B. For h > 1/2, U also lies in the end. Hence hd−h²b ≤ (1+h²)B. Multiply this by A and the strict inequality for Q by h² and add. The b terms cancel, giving d < (1/h−1+2h)B ≤ 2B. Both alternatives contradict d ≥ 2B. See `tip_strip`, `TipCap.close` and `TipCap.exclude`.

### 4. Exclude a middle contact

Write P = x on the axis and Y = x + iy. The 225° equations give, for some 0 < h < 1/2, the following coordinates with t = hy and v = (1−2h)y.

    U = (x−t,t),      V = (x+v,0),      Q = (x+v+t,v+t).

See `marks_from_turn`. The real boundary point V cannot lie on [a,b]. Suppose V is to the right of b. The other case follows by a half-turn. Put s = b−x ≥ 0 and k = x+v−b > 0. Then t > 0. Relative to the right endpoint the points are

    U = (−s−t,t),       V = (k,0),       Q = (k+t,k+s+t).

We have k ≥ R, (s+t)²+t² ≥ R², and s+2t > R. Consequently

    |Q−P_right|² = (s+t)²+t² + 2k² + 2k(s+2t) > 5R².

But Q is inside, in the right end, and its outward distance k+t is at most its transverse height, which is strictly below B. This contradicts condition 2 for the interior. See `middle_escape` and `square_of_two_ends`. Both possible views have been excluded, so the assumption of no square was false.

## Limits and the next target

The simpler rule |Y−P(Y)| < (1+√2) dist(P(Y),Γ) can fail even at one point. At the apex of a triangle of opening 30°, every interior center has clearance at most sin(15°) times its distance to the apex. The new proof allows narrow tips by using the other two marks as well.

The two-end theorem also has a genuine limitation. Take the annular sector 0.99 < |z| < 1 with angles between 1° and 359°, as in the repository's [slit example](https://github.com/Ccampbellwitt/SquarePeg/blob/737ddbccb62d22e94ab53fa213fbd56cfcb797c0/research/2026-12-27-arc-return/Slit.md). Its outer arc contains the square at 45°, 135°, 225° and 315°. **No orientation admits our end conditions.** Here is a check.

Any straight interior segment has length at most 2√(1−0.99²) < 0.29 by applying the parallelogram identity to its endpoints and midpoint. At one endpoint the projection of its position vector on the outward unit axis is at most 0.145, since the two outward projections sum to the length. Choose two outer-arc points making angles between 60° and 67.5° on opposite sides of that axis. Each interval is longer than the omitted 2° arc. Their transverse separation is at least √3, so B ≥ √3/2. Both have d > 0.23 and d ≤ 1.5 < 2B. Yet R ≤ 0.005 everywhere, since a centered interior disk has to fit between the two circles. Condition 2 is impossible. This obstruction is to the proposed proof strategy. It is not a counterexample to Toeplitz.

The next unresolved task is to handle a chain of interior segments whose direction changes, or a different global argument that avoids their junctions. In the straight middle the coordinate calculation places V on the supporting line and pushes Q beyond an endpoint. At a bend an escaping Q may enter the next region, and projection onto a broken line can be multivalued. No argument yet provides the required continuous choice or rules out that return.

The main geometric theorem and the two end specializations were checked locally with Lean 4.20.0. The Jordan winding inputs, the geometric interpretation, the examples, and the supplementary discussion of missed corners are outside the formalization. The companion archive contains the exact sources and verification log.
