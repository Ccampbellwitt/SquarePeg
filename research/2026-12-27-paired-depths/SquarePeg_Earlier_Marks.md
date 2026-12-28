# Earlier visits to the same depth on a folded Jordan curve

27 December 2026 · Square Peg research · Follow-up to Rotating Frames

**Status.** This gives a further sufficient condition for an inscribed square. The full conjecture and the repository's C4 objective remain open. The proofs below include a geometric reduction on paper and formal Lean lemmas. The verification boundary is in section 9.

## 1. What can now be excluded

Let Γ be a Jordan curve with bounded complementary domain Ω. Choose O in Ω. A ray from O qualifies if it meets Γ at a unique point E and the perpendicular line at E supports Γ. Equivalently, the first-hit radius equals the maximum projection onto the ray's direction, measured from O.

Suppose finitely many qualifying rays have successive angular gaps at most 180°. This includes the case of a boundary-to-boundary segment whose open part is interior and whose two perpendicular end lines support the curve. In particular it applies to a diameter with interior open segment.

At a selected E, take the inward axis from E toward O. For each local arm of Γ starting at E, let s(P) be the inward depth and u(P) the absolute transverse height. Put

    M(P) = greatest depth on the initial subarc from E to P,
    a = limsup u(P)/s(P),      K = limsup M(P)/s(P),

where P approaches E on the union of the two arms. Under square exclusion at least one selected E has positive depths and heights on both sufficiently short punctured arms and satisfies all of the following.

* The arms are on opposite sides of the axis and u(P) < s(P) locally.
* Both arms repeat transverse heights arbitrarily close to E.
* The amount of depth backtracking satisfies

      (1+a)(K−1) ≥ a(2a³−a²+3a−2).                    (1)

  The inequality is automatic when K is infinite.
* If a is attained as a limiting ratio on one arm, the opposite arm has

      liminf u(P)/s(P) ≤ a(1−a)²/(1+a)².              (2)

Consequently, **if each selected point fails at least one of these requirements, Γ inscribes a square**. One may use different failures at different points. The statements apply to arbitrary continuous Jordan parametrizations, including arms whose depths go backwards.

### Two useful consequences

1. When K = 1, the bound is 2a³−a²+3a−2 ≤ 0. Its unique positive root is approximately 0.63164954. In particular **a < 0.63165**. K = 1 holds when both arms at that end are graphs over depth. It also allows folds whose relative depth excursion tends to zero. This is a bound on the ratio measured from the tip, not a Lipschitz bound between arbitrary points of an arm.
2. If a ≥ 3/4, then K ≥ 275/224. Thus, along some sequence, the earlier portion must reach at least 275/224 times the returning depth in the limit. For a = 1 the required factor rises to 2. These are lower bounds on the limsup. They need not be attained at any individual point.

For example, if at each end of an interior diameter both arms are graphs over depth and at least one arm takes heights ≥ 0.64 times its depth arbitrarily close to that end, then a square exists. No condition on the middle of either arc is needed beyond the Jordan and diameter hypotheses. Section 8 checks an example with infinitely many oscillations at both ends.

## 2. The local path supplied by square exclusion

We give the reduction because the proof needs the order of the visits, not just individual nearby points. Take the positive parametrization and let ρ be signed distance, positive inside. For a base U,V on Γ set

    Y = U+i(V−U),         Q = V+i(V−U).

If both corners are on Γ with U ≠ V, we have the square U,V,Q,Y. Assume no square. The [Jordan winding theorem, Theorem 1](https://www.math.ntnu.no/emner/TMA4175/2011v/continuousLogs2.pdf) supplies interior winding one. [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340) supplies odd winding of the direction of ρ(Y)+iρ(Q) around the cylinder of distinct ordered pairs. Negating both signs does not change degree. These are external mathematical inputs.

Use [moving_angles](https://github.com/Ccampbellwitt/SquarePeg/blob/737ddbccb62d22e94ab53fa213fbd56cfcb797c0/SquarePeg/ArcReturnMoving.lean) at k = 1 with center O and requested angle 2π−β for ε ≤ β ≤ π. Its consequence is a compact connected family covering this interval with ρ(Y) = ρ(Q) > 0. The direction from O to U is that toward V plus β modulo 2π. Briefly, on a closed parameter-gap band the residual direction 1+i gives a connected crossing. The true turn about O minus the requested turn has opposite signs at the two gap ends on a wide enough band. The repository's [continuum projection theorem](https://github.com/Ccampbellwitt/SquarePeg/blob/737ddbccb62d22e94ab53fa213fbd56cfcb797c0/SquarePeg/RootProjection.lean) gives a connected set of zeros over all β.

The outward radial components of Y−U and Q−V are |V−O| sin β and |U−O| sin β. They are nonnegative. An interior point projects strictly below a support line, so neither U nor V can lie on a qualifying ray. At β = π they lie in different open sectors between the chosen rays. Connectedness fixes the sectors. Let ε decrease to zero along a subsequence fixing the ordered sectors. The sectors must be adjacent, and at small β the ordered bearings straddle a single selected ray. Even for two antipodal rays the order determines the end. Since the ray's boundary point E is unique, U,V tend uniformly to E at small β in these sectors.

### Obtaining an actual path

No path selection on a fixed residual level is assumed. Choose positive bⱼ decreasing to zero, all small. In the nth connected family with εₙ < bₙ, first trim to [εₙ,b₁], then inside that trim to [εₙ,b₂], and so on through bₙ, keeping compact connected sets meeting both end levels. This trimming fact follows since components of a compact metric space equal quasi-components. If no component of an interval preimage met both end levels, a clopen separation of the two compact end sets there, extended by the lower and upper tails, would disconnect the original continuum.

Choose one pair at bⱼ in the jth trim for each n ≥ j. By diagonal compactness take limits Pⱼ for all fixed j. Their vertices remain distinct since bⱼ > 0. The equal residuals stay positive, since equality at zero would give a square. The limiting pairs are still in the open chosen sectors by the same strict support calculation.

For fixed j the approximating pairs for Pⱼ and Pⱼ₊₁ lie in the same connected trim inside the **open** region of the pair torus where Y and Q are interior, the two sectors are as chosen and 0 < β < 2bⱼ. Its components are open and path connected. Once the endpoints approximate the two limits sufficiently closely, both limits must therefore lie in the same path component. Join them there and concatenate, placing Pⱼ at times tending to zero. The pieces shrink to the tip by uniform localization. This gives a continuous path of base pairs from (E,E) at time zero to a noncollapsed pair, with both translated corners strictly interior at every positive time. Equality of the two distances is no longer needed on the joining paths.

In ordinary positively oriented coordinates put E = (0,0) and O = (−R,0). For small positive time write

    U = (−s,u),         V = (−t,−v),       H = u+v,       d = t−s,
    Y = (−s+H,u−d),     Q = (−t+H,−v−d).

Here s,t,u,v are positive. The only local axis contact is E. Thus the two arms have opposite signs of height. The two interiors force s,t > H. Each arm projection of the path covers a whole initial subarc by continuity of the inverse Jordan parametrization. In particular height is strictly smaller than depth on that punctured subarc.

## 3. A point at the right depth must occur earlier

In this section use complex coordinates (inward depth, outward height) separately on each arm. Thus the lower arm is reflected. Let A(p), p ≥ 0, denote one arm from A(0) = 0, with nonnegative height. Let A(p(x)) be its mark along the path, and B(x) the translated corner on that side in the same coordinates. Then B is interior, tends to 0, and

    0 < Re B(x) < Re A(p(x)).

**Earlier-point lemma.** For every positive time x in the local path there is a parameter q strictly between 0 and p(x) with

    Re A(q) = Re B(x),         Im A(q) > Im B(x).

The order is along the original arm from E. This excludes the possibility that the only useful point at the predicted depth is hidden on a later fold. In particular for a single placement there are earlier points on its two arms of respective depths and absolute heights

    s−H,  height > u−d,            t−H,  height > v+d.             (3)

**Proof.** Choose a continuous real argument L(p,B) for A(p)−B, normalized so that L(0,B) is in (π/2,3π/2). For example, add the change along A from 0 to p to π+arg B using the right half-plane branch for B. The argument is well defined and continuous because B is interior and the arm is on the boundary.

Fix a time interval from zero to a positive cutoff. Choose m where the marked depth is largest, and write D* for that depth. All positive-time predictions B have depth strictly less than D*. A sufficiently early B can be joined to a point on the interior axis by a path inside the domain at depths below D*. This follows from the [Jordan–Schoenflies theorem](https://www.math.stonybrook.edu/~mlyubich/Archive/Topology/Jordan.pdf). In disk coordinates take a small ball at the preimage of E. Its intersection with the open disk is connected, and the image lies in the depth cut. Both points can be chosen in that image.

With the reference point on the axis, the initial arm stays in the closed upper half-plane relative to it. Thus the lift at p(m) is in [0,π], and positive real part puts it in (−π/2,π/2). Keeping p(m) fixed, move the reference point first to the early B, then along the B path. It stays to the left of A(p(m)), so the same real argument window persists. Finally along the paired path x ↦ (p(x),B(x)) the real part is again positive. The window holds everywhere by connectedness, since it holds at m. At any x, moving along the arm from 0 to p(x) at fixed B(x) therefore crosses the lifted angle π/2. This proves the claim.

The proof also works if A is the time trace of the marked endpoint, including its backtracking, instead of the original parametrized arm. In Lean, extend a finite trace constantly outside its interval. See `arm_lift`, `arm_window` and `prior_slice`. The access condition in Lean is explicit.

## 4. Matching both depths in one earlier placement

Both signs of d occur arbitrarily near time zero. For example, on a short initial path take a time when u attains its maximum. The earlier upper point in the time-trace version of (3) has height > u−d but ≤ u, so d > 0. The lower maximum gives d < 0. At an intervening positive time of d = 0, the translations are horizontal. Extending from Y and Q toward the supporting line meets both arms at the original heights. This proves the repeated-height assertion of section 1.

On any sufficiently short initial path choose positive times l,r of minimum and maximum d, permitting either order. Take a compact time interval I away from zero containing both. The following assertion holds with either arm designated in advance.

**Synchronized depths.** There are times x ∈ I and 0 < y < x with

    s(y) = s(x) − H(x),         t(y) = t(x) − H(x).                (4)

For the upper choice one also has u(y) > u(x)−d(x). For the lower choice one also has v(y) > v(x)+d(x). These conclusions may use different pairs of times. Both have d(y) = d(x). Both placements have a positive lower bound on their side lengths once the interval and the path are fixed.

To prove it, use the upper time trace A(y) and its lift from section 3. On I times [0,1] consider

    π/2 − L(λx,B(x)).

This is strictly negative at λ = 0 and strictly positive at λ = 1. By continuum projection its zero set contains a compact connected subset projecting onto I. The image (x,y) = (x,λx) is connected and gives exactly the first equality of (4) and the desired strict upper inequality everywhere on that set. Now d(y)−d(x) is nonnegative above l and nonpositive above r. A zero gives the second equality. Reflect for the lower choice. The two lower bounds on size follow from compactness of the zero set used for (4), since 0 < y < x and H is positive away from zero. There is no uniform lower bound as the entire interval shrinks.

This proof is `prior_track`, `track_record` and `outer_recurrence` after the paper construction of the local path and axial access. To use the exact signature of `outer_recurrence`, take I from a sufficiently early start through the cutoff, so it includes the access point and the depth maximum. One can then restrict the lifted argument to any smaller I containing the two records. The independent `projected_recurrence` obtains both depth equalities without height information by matching the sum of the two depths first.

**If either arm is a graph over depth**, choose the other arm for the lift. The graph arm has a unique local point at the depth in (4). Hence the two height inequalities hold for this same earlier pair by (3), and

    H(y) > H(x),        |U(y)−V(y)| > |U(x)−V(x)|.

The second inequality follows from the unchanged d and the squared side H²+d². For two folded arms, if a simultaneous match of this kind is absent, each arm must have points both above and below a corresponding predicted height at exactly its depth, in the respective outward coordinates. Indeed take the match for the other arm. Equality at the chosen depth would put the interior prediction on the boundary, and (3) gives the strictly higher point. All these visits occur before the later time x if the time traces are used.

## 5. A quantitative obstruction to folding

We now use the stronger **boundary parameter** order in (3). This part does not require the two earlier points to be paired with one another. Suppose K is finite and put z = K−1. Along a sequence of points realizing the height limsup, use the upper arm, interchanging and reflecting if necessary. Stop the path the first time its upper projection reaches the specified point. These stopping times tend to zero since the path begins at E and passes over an entire initial arm on every initial time interval.

Scale all distances at each stop by the depth of its upper mark. The upper depth is then 1 and the height tends to a. At every stage work with cone bounds height ≤ c · depth and earlier maximum depth ≤ k · current depth for the relevant small subarcs, with c → a, c ≤ 1, k → K. Such bounds follow from the definitions and the strict 45° cone. They apply as well to the earlier points supplied by (3).

In the following equations we write the **limits** of the normalized variables along a common subsequence. All are bounded. In fact H < 1 at the stop and on the preceding path the upper depths have bound k. The maximum lower height on the path up to that time occurs at a mark with d < 0 by (3), so its depth is at most k and its height is at most k. Applying (3) to the lower time trace at the stop gives v+d ≤ k. Thus t is bounded. The same estimates apply to earlier times. Bounds on all other variables follow directly.

At the first stop the lower depth is 1+d, its height is v, and the upper predicted height is a−d. Write r and x for the predicted depths on the upper and lower sides, respectively. From (3),

    r = 1−a−v,       x = r+d,       a−d ≤ a r,
    w ≥ v+d,

where w is the height of an earlier lower mark at depth x. In particular d ≥ a²+a v. Since that lower mark precedes the current one in boundary order, it was reached before the stop. At its first visit write S,j for the opposite upper depth and height. The upper parameter has not passed the original mark, so

    S ≤ 1+z,         y = x−w−j,        w+x−S ≤ a y.

Here y is the depth of the next lower witness from (3), with height at least w+x−S. These statements use actual marks at each finite stage. Limits allow zero depths and weak inequalities.

**The first of two visits.** Compare the earlier upper mark at depth r from the first stop with the lower mark at depth y from the second application of (3). Both are reached by the original path before the stop. In the unscaled notation a mark at depth h and height b demands that its opposite partner have depth greater than

    (1−c)h + (1+c)b.

Indeed b minus the opposite depth plus h is strictly below some earlier height bounded by c times the translated depth, which is at most c(h−b). If the r mark is reached first, the lower arm has not passed the y mark, so its depth is at most k y. If the y mark is reached first, the upper depth is at most k r. Ties cause no problem. Pass to a subsequence fixing the order. This yields

    (1−a)r + (1+a)(a−d) ≤ (1+z)y
       or
    (1−a)y + (1+a)(w+x−S) ≤ (1+z)r.                            (5)

This comparison uses earlier **labels** of the curve. Assuming that the first arm to reach a depth is necessarily the first to reach a particular point at that depth would lose the factor K. See `prefix_race` and `cone_demand`.

### Eliminating the auxiliary variables

Put D = w+j−d, so D ≥ 0, y = r−D, and w+x−S ≥ 2d−a−z. The lower cone and S ≤ 1+z imply

    aD ≤ 2a−a²−2d+z,       d ≥ a².

Since r,y ≤ 1−a, (5) implies at least one of

    (1+a)(a−d) ≤ a(1−a)−D+z(1−a),
    (1+a)(2d−a−z) ≤ a(1−a)+(1−a)D+z(1−a).

In the first case use 2d ≤ 2a−a²+z and D ≥ 0. This gives a(a²+3a−2) ≤ (3−a)z, which implies (1) because

    (a²+3a−2)(1+a) − (3−a)(2a³−a²+3a−2) = 2(a−1)²(a²−a+2) ≥ 0.

In the second case multiply by a and use aD ≤ 2a−3a²+z and d ≥ a² to obtain (1) directly. The Lean algebra is `folded_limit` and `fold_bound`. For K = 1 the cubic is strictly increasing and positive at 0.63165. See `cubic_decimal` and `bound_at_three_quarters` for rational checks.

## 6. How much the opposite arm must oscillate

For a matched pair use the ratios p = u/s, q = v/t and L = t/s. The common upper slope bound c at the two earlier witnesses gives

    1−c+(1+c)p < L(1−cq),
    L(1−c+(1+c)q) < 1−cp.

Multiply the first inequality by the positive factor 1−c+(1+c)q and use the second. This gives

    (p+q)(1+c−c²) + (1+2c)pq < 2c−c².

Along the upper extremizing sequence p → a, c → a, take a subsequence on which q converges. The resulting upper bound on this limit is exactly (2). This applies in both directions if both arms attain the same limsup. The underlying algebra is in `slope_product`, `slope_floor` and `opposite_oscillation`.

## 7. A related obstruction that applies without the two-visit comparison

There is a shorter check on how much a single upper arm must turn back in depth. At an upper point (s,u) choose the first time its label is reached. Let M be its earlier maximum depth. The lower point of height w > v+d at depth x = t−u−v supplied by (3) is reached on that same initial path. At its visit the opposite upper depth S is at most M. With the unit cone bound we have

    d > 2u+v−s,        M ≥ S > 2w,        M > 4u−2s.

Thus u/s > 3/4 already forces a depth reversal on that same arm, even if the other arm is arbitrary. With the common bound c, the analogous calculation gives M > (1−3c)s+(1+3c)u+4cv. See `earlier_depth_bound` and `depth_overshoot`. The two-visit proof in section 5 gives the stronger bound on K.

## 8. An oscillating example

This example checks that the mere occurrence of the old horizontal and radial returns at both ends does not settle the new depth test.

Take endpoints (−1,0) and (1,0) and center (0,0). In the inward-depth coordinate at each end take a strip between two positive-height graphs, one above and one below the axis. Work up to depth 1/2 and rotate the left construction by 180° relative to the right. On a cell [λ/2,λ], with λ = 2⁻ⁿ for n ≥ 1, linearly interpolate height divided by λ against depth divided by λ using the table.

| Relative depth | Upper | Lower |
|---|---:|---:|
| 0.50 | 0.05 | 0.05 |
| 0.52 | 0.05 | 0.05 |
| 0.60 | 0.003 | 0.003 |
| 0.80 | 0.60 | 0.57 |
| 1.00 | 0.10 | 0.10 |

Join the two upper endpoints of the constructed portions by a horizontal segment and do the same below. The cell boundary heights agree under scaling. The heights tend to zero at each tip and are positive elsewhere, so this is a Jordan curve. The two end rays qualify. Both arms repeat heights and are inside the strict 45° cone. The limiting maximum ratio is 3/4, since on a positive-depth affine segment the height-to-depth ratio is monotone or constant. The lower limiting ratios are at most 0.005, so the opposite-arm estimate by itself does not exclude these tips. But K = 1 at both ends, contrary to (1). The square therefore follows from the new test.

For a horizontal return, take s=t=λ, u=v=0.1λ. Both translated points have depth 0.8λ and lie well inside the strip. For an exact radial return let s=λ, t=λ(1+e) with e from 0 to 0.01, and n ≥ 2. The next cell's flat portion keeps both heights at 0.1λ. The translated points have depths 0.8λ and (0.8+e)λ and absolute heights (0.1−e)λ and (0.1+e)λ. They stay strictly inside. The equation for Q−V to be a positive multiple of V−O is

    e(1−λ(1+e)) = 0.02λ.

The left side minus the right side changes sign between the two endpoints for every λ ≤ 1/4. Thus both old return types occur on one short continuous family for arbitrarily small λ. This verifies only the individual local phenomena. These families have no asserted continuation through the scales. The accompanying exact-rational script checks the arithmetic.

## 9. What is checked and what remains

Lean 4.20.0 checks the argument lift, the earlier point and connected earlier-point set, the matching of both depths with one specified outer height, the comparison of earlier labels, and the algebraic inequalities from their stated hypotheses. The audit covers 27 public theorems. The Jordan interpretation, winding inputs, passage from compact trims to a path, access at the tip, scaling limits, application to whole curves and example are mathematical arguments outside that audit. No claim of priority or independent peer review is made.

The remaining problem within this branch is precise. With both arms folded, (4) can be obtained with either designated height inequality. There is no proof here that the same two times always work for both. When both do hold, a single earlier placement has a longer side. Iteration would require the new placement to be a valid starting point for another such comparison. The proof finds some pair of times in each small region, so that iteration is unjustified. A separate global difficulty is that a chosen interior center need not have the required qualifying rays. No result here gives the missing fourth boundary equality for an unrestricted Jordan curve.
