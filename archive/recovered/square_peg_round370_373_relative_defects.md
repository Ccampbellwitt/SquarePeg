# Square Peg Conjecture — Rounds 370–373

## Scope and status

This note develops a **conditional localization theorem for the two-point winding map** and an independent **two-arm secant-cone square exclusion**. It also verifies a degree change between two chord scales by exact rational computation on an extremely thin triangle. The procedure never locates or enumerates inscribed squares. The unconditional unrestricted Square Peg Conjecture is not proved. Claims relying on the odd wrapping theorem use Cole Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths*, arXiv:2301.01340 (2023).

## 1. Two-point map and regular-arc trapping

Let `gamma:R/Z -> R^2` be a positively oriented Jordan embedding, and let `f` be any continuous defining function, negative in the bounded component, zero on the curve, positive outside. Write `J(x,y)=(-y,x)` and

    a(t,d) = gamma(t), b(t,d) = gamma(t+d),
    c(t,d) = a + J(b-a), dcorner(t,d) = b + J(b-a),
    G(t,d) = (f(c(t,d)), f(dcorner(t,d))).

For each `d` in `(0,1)`, `a != b`. Thus `G=0` is equivalent to an inscribed nondegenerate square, with possibly non-cyclic boundary vertex order. If the curve is square-free, `G` is zero-free on the entire pair cylinder `S1 x (0,1)`. Hugelmeyer's Lemma 1 then forces the winding of `t |-> G(t,d)` to be odd, for every d.

**Regular-arc trapping lemma.** If gamma is a regular `C^1` embedding on a compact parameter set `K` with a slightly larger `C^1` neighborhood, then there exists `d0>0` such that for each `t in K` and `0<d<d0` the two completed corners lie strictly inside the Jordan domain.

*Proof.* In local oriented tangent-normal coordinates at `a=gamma(t)`, the nearby oriented curve is `y=phi(x)` with `phi(0)=phi'(0)=0`. The next parameter point is `b-a=(h,phi(h))`, `h>0`, with `phi(h)=o(h)`, uniformly on K. The first completed corner has coordinates `(-phi(h),h)`, and the second `(h-phi(h),h+phi(h))`. Both have vertical coordinates `h+o(h)`, while the graph heights at their respective horizontal coordinates are `o(h)`, so they lie on the positive normal (interior) side for small h. Local embedding and compactness make this uniform on K. QED.

This result uses `C^1` regularity *only away from the named singularities*. There is no assertion of trapping near an arbitrary singularity.

## 2. Persistent local defect indices (conditional square-free statement)

Assume gamma is regular `C^1` except at finitely many parameter locations `s1,...,sm`. Choose disjoint closed parameter collars `I1,...,Im`, each containing exactly one singular parameter in its interior, with endpoints at regular locations.

The complement `K=S1 \ (union interior(Ij))` is compact and regular. By the regular-arc lemma, for some common `d0>0`,

    G(t,d) lies in Q_{--} = (-infinity,0)^2 for t in K and 0<d<d0.

For fixed `d` and for each collar, trace `G(t,d)` from the beginning to the end of `Ij` and then close it by the straight segment between the two endpoint images. This segment lies in the convex quadrant `Q_{--}`. If the curve is square-free, the resulting loop is zero-free. Define `wj(d)` as its integer winding about `(0,0)`.

**Localized defect theorem.** Under the square-free hypothesis, each `wj(d)` is independent of `d` on `(0,d0)`; denote it by `wj`. Moreover,

    sum_j wj = wind( G(.,d), 0 ) = an odd integer.

*Proof.* `G(t,d)` is continuous in both variables, never zero for a square-free curve, and the closing segments vary continuously while staying in `Q_{--}`. Homotopy invariance proves `wj(d)` is constant. Inserting the closing segments and contractible portions of the full `G` loop lying in `Q_{--}` does not change the total winding. The oddness is Hugelmeyer's bad-wrapping theorem. QED.

**Stronger local polarity consequence.** At least one `wj` is odd, hence nonzero. For each `0<d<d0`, the corresponding local *closed* target loop must meet both the positive and negative vertical rays. Its closing path in `Q_{--}` meets neither ray. Consequently, inside the **same singular collar** `Ij` there are parameters `t_+(d),t_-(d)` satisfying

    c(t_+,d) on C, dcorner(t_+,d) outside C,
    c(t_-,d) on C, dcorner(t_-,d) inside C.

For `d -> 0`, these parameters converge to the singular parameter `sj`: away from `sj` regular-arc trapping excludes any first-corner boundary contact. Both triangle configurations shrink to the **same** spatial singularity, and their right-isosceles triangles certify

    beta_C(a(t_±,d), |b-a|) >= 1/(2 sqrt(2)).

This improves a mere global 'two polarities somewhere' condition to **two opposite polarities at one persistent singularity**. It remains a conditional necessary property of a hypothetical counterexample, not a contradiction.

## 3. Relative winding / boundary flux formula

Let `I` be any parameter interval with the two vertical boundary paths `G(t_left,d)` and `G(t_right,d)` in `Q_{--}` for `d0<=d<=d1`, with `0<d0<d1<1`. Assume `G(.,d0)` and `G(.,d1)` are zero-free on I. Define `w_I(d0)` and `w_I(d1)` by closing the two target paths through the negative quadrant.

In the coordinate orientation `dt ^ dd` on `I x [d0,d1]`, the boundary degree formula is exactly

    deg(G, I x (d0,d1), 0) = w_I(d0) - w_I(d1).

For a complete `S1` parameter circle, take `I=S1` and no closing paths are needed. Degree is defined when the boundary has no zeros, even if there are infinitely many interior zeros. Under generic regularity it is also an oriented zero count, but **we do not perform such a count**.

If gamma is square-free, the degree on every such parameter-separation annulus is zero and the local indices remain unchanged. If windings differ, the degree is nonzero and there must be a zero of G in the strip, proving a nondegenerate inscribed square.

## 4. Secant-cone exclusion for two local arms

Let `A1,A2` be two plane arcs, each a graph over a ray of respective supporting line directions `u1,u2`, with global Lipschitz slope <=L on the respective graphs. Let theta in `(0,pi/2)` be the acute angle between the two supporting lines, and write alpha=arctan(L). If

    2 alpha < min(theta, pi/2-theta),

then their union cannot contain all four vertices of any nondegenerate square.

*Proof.* Every chord of a single graph has an **unoriented** direction within alpha of its ray's line. If three corners of a square are on one graph, two adjacent sides between those corners are perpendicular, contrary to a graph's secant-direction band of total angular width `2 alpha<pi/2`. Thus any hypothetical square would have exactly two corners on each graph. The two same-graph chords would then be either opposite sides of the square (parallel) or the two diagonals (perpendicular). But their unoriented directions differ by an angle strictly between zero and pi/2: their separation is within `2 alpha` of theta, and `2 alpha < min(theta,pi/2-theta)`. Both possibilities contradict the square geometry. QED.

For theta=45 degrees the criterion becomes the exact threshold

    L < tan(pi/8) = sqrt(2)-1 ~= 0.41421356237.

For other angles, the threshold is `L < tan(min(theta,pi/2-theta)/2)`. This is sufficient, not claimed sharp for all graphs. The criterion is for **secant directions at every scale**, not merely tangent rays or Hausdorff closeness to those rays. Tiny square teeth can violate it even when they converge to the corner faster than any power of distance.

This theorem eliminates tiny squares whose vertices remain inside those two arms. It does NOT by itself prove all singularity defect indices vanish, as a winding index involves globally varying chord pairs and the behavior of the unmodified curve. A compatibility or surgery argument is still needed for that step.

## 5. Exact test of degree transport without square counting

Consider two positively oriented convex polygons, both parametrized linearly on each of three edges with time period `3`:

    moderate: (0,0), (2,0), (7/4,1)
    thin:     (0,0), (2,0), (1999/1000,1/1000).

Use the exactly rational affine support-function defining field

    f(z) = max_{edges e_j=(p_j,v_j)} [-det(v_j,z-p_j)],

which is negative in the triangle interior. For any rational shift `d` in `(0,1)` the completed vertices are piecewise-affine in t, so `f(c),f(dcorner)` are exactly piecewise-affine. Our standalone Python program generates **every** breakpoint where an affine constraint switches and then computes target winding by rational ray crossings. It verifies that no target segment contains the origin.

Verified results for the thin triangle:

    shift 1/1000  => winding +2
    shift 1/2000  => winding +1
    shift 1/3000  => winding  0
    shift 1/10000 => winding  0.

Thus by the preceding exact degree formula (with standard `dt^dd` orientation):

    degree on 1/3000 < d < 1/2000 = 0-1 = -1
    degree on 1/2000 < d < 1/1000 = 1-2 = -1.

Each degree is nonzero, forcing a square at an *intermediate separation*, without locating any square. For the moderately sharp triangle the tested windings are all zero. This shows that finite-scale odd winding is possible even for an ordinary polygon, and need not persist as chord scale decreases.

**Files:** `square_peg_round370_373_relative_winding.py` (standalone exact-rational verifier), `square_peg_round370_373_exact_winding.csv` (results).

## 6. Genuine remaining gap

The hardest missing assertion remains: for a hypothetical square-free Jordan curve with singularities of arbitrary geometric complexity, prove that at least one of the odd local defect indices `wj` cannot persist, or handle a possibly infinite/uncountable singular set where the finite-collar localization argument itself fails.

The secant-cone criterion is a clean exclusion mechanism for two controlled arms, but arbitrary Jordan curves can have tiny hairpins or infinitely close distinct strands whose **secant directions** have no bounded cone. Our slow double spiral is an example where the strand-spacing scale tends to zero, preventing a uniform two-arm model.

There is no claimed solution of the Square Peg Conjecture here. No root-counting or square enumeration was used in the exact degree experiment.