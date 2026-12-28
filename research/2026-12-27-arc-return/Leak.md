# A diameter that need not divide the curve

**Result.** Let Γ be a Jordan curve with a diameter normalized by a direct similarity to X = (0,0), Z = (1,0). Traverse the curve counterclockwise. Call the open arc from X to Z the first arc and the other one the second arc. Write m(x) = min(x,1−x). Suppose

* on the first arc, 16y ≤ m(x)²,
* on the second arc, −16y ≤ m(x)²,
* arbitrarily near each endpoint there are points distinct from the endpoint with |y| ≥ u + u², where u = x at X and u = 1−x at Z.

Then Γ inscribes a square of positive side. Both arcs may cross the horizontal axis. For instance, the last test holds if the upper limit of |y|/u exceeds 1 at each end.

The theorem remains true if the diameter condition is replaced by y² ≤ 2x and y² ≤ 2(1−x) on Γ. A normalized diameter implies these bounds since Γ is contained in both unit disks centered at X and Z.

## Proof

Every interior point satisfies the two parabolic inequalities strictly. Indeed the vertical ray away from the axis meets the boundary at a point of strictly larger absolute height.

Let γ parametrize Γ on the unit circle with γ(1) = X and γ(−1) = Z. Let ρ be the signed distance positive inside. Assume no square. For two boundary points U,V at a forward parameter gap h in turns, form

    Y = U + i(V−U),      Q = V + i(V−U).

By [Hugelmeyer’s Lemma 1](https://arxiv.org/pdf/2301.01340) the direction of ρ(Y) + iρ(Q) has odd degree on the half-turn loop. Negating both signed distances preserves this degree. The repository's connected level theorem applied at angle π/4 provides a connected family spanning each [1/2,r], 1/2 < r < 1, on which ρ(Y) = ρ(Q) > 0. These are the same winding and connectedness steps as in the split-chord proof.

**Excluding a marked endpoint.** If U = X, the gap puts V = (v,b) on the second closed arc. Then Y = (−b,v). The strict interior bound gives v² < −2b, while the arc bound gives −2b ≤ v²/8. This is impossible. If V = X, the point U = (v,−b) lies on the first closed arc and Q = (−b,−v), giving the same contradiction. Rotating by 180° about the midpoint exchanges X and Z and the two arcs, so the two exclusions at Z follow too.

At the half-turn the parameters are opposite. By the exclusions and connectedness they remain on different open semicircles with a fixed assignment. Let r tend to 1. Take a subsequence with fixed assignment and convergent witnesses at the two gap extremes. The half-turn limit still satisfies the strict interior test because a common zero would give a square. The large-gap parameters coalesce at a marked endpoint. If U is on the first arc then the common limit is X. Indeed for parameters z,w in that order, det(z,w) = sin(2πh) ≤ 0 prevents both real parts being negative when Im z > 0 > Im w. The reverse assignment gives Z.

Rotate by 180° if necessary so the selected end is on the left. In this orientation U is on the first arc and V on the second. The parameter coordinate Re z, negated for selection of Z, tends to 1 at that end, is injective on each open semicircle, and has both limiting half-turn values strictly below 1. On sufficiently late connected families each endpoint coordinate attains any prescribed value between the larger limiting half-turn coordinate and 1. Thus every open-arc point sufficiently close to the selected end occurs in a matched pair. Each prescribed point may use a different family.

**The quantitative bound.** Write U = (u,−a), V = (v,b). The signs of a,b are unrestricted. We have 0 ≤ u,v ≤ 1 and −16a ≤ u², −16b ≤ v². Since Y is inside,

    (v−u−a)² < 2(u−a−b).

In particular a < u−b. If a ≥ u, then (v−u−a)² < v²/8, so v−u−a < 3v/8. Also a < u + v²/16 ≤ u + v/16. Combining gives 9v/16 < 2u and v < 4u. Consequently a < u + v²/16 < u + u². The same final bound holds immediately if a < u. Together with the lower bound on a this forces u > 0 and |a| < u + u². Using Q instead gives |b| < v + v² by exchanging the variables. This contradicts the stipulated points near the selected end.

## An example with no dividing chord perpendicular to parallel supports

Center a radius-1/2 circle at O = (1/2,0). In polar coordinates about O let α = 1/20 radians, θ₋ = −π/2−α, θ₊ = −π/2+α and r = 1/1000. Remove the open minor bottom arc between angles θ₋ and θ₊. From its first endpoint to its second use the following insertion.

1. At angle θ₋ go radially inward to radius r.
2. Trace radius r(1−s/2) and angle θ₋+6πs for 0 ≤ s ≤ 1.
3. At radius r/2 follow the short circular arc to angle θ₊+6π.
4. Trace radius r(1−s/2) and angle θ₊+6πs backwards from s = 1 to s = 0.
5. At angle θ₊ go radially outward to radius 1/2.

The two spiral legs differ by 2α at equal radius. Each leg is injective by strictly varying radius. The joins and the radial leads meet the legs only at their intended endpoints. The resulting curve is Jordan. The retained upper arc has the usual positive orientation from Z to X, as seen at its topmost point. All positive heights on the first arc occur in the tiny central disk, where 16y ≤ 16r < (1/2−r)². The second arc lies above the axis. Near X and Z the circle gives |y| = √(u−u²), which passes the last test. XZ remains a diameter.

The convex hull is the closed disk truncated by the straight chord of the removed bottom arc. The insertion except for its two attachment points lies strictly inside this hull. Those two attachment points cannot alone provide opposite parallel supports, since both outward normal cones point strictly downward. Thus any chord perpendicular to two parallel supports has a contact on a smooth circular part. Its line passes through O. The entire inward spiral belongs to one of the open arcs cut out by the two contacts, yet it meets both open half-planes of every line through O. No such chord can divide this curve into opposite closed half-planes. This example illustrates the geometric scope, without making a priority claim. A square on the retained circle is also evident directly.

## Verification scope

The formal results are `SquarePeg.ArcReturn.square_of_leak_lens` and `SquarePeg.ArcReturn.square_of_diameter_leak` in `SquarePeg/ArcReturnLeak.lean`, importing `Width`. As in the preceding development, positive interior winding for the chosen orientation and the essential half-turn test under square exclusion are explicit inputs. The [Jordan winding theorem](https://www.math.ntnu.no/emner/TMA4175/2011v/continuousLogs2.pdf) and Hugelmeyer's lemma supply the two facts in the paper proof. Lean checks the implications, including the new geometry and choice of limiting end. The explicit spiral example is a paper illustration.
