# When all four predictions miss the boundary

Paper argument for the earlier alternative. This appendix is independent of the two-end proof and is outside the Lean audit.

## Claim and scope

Use the notation of SquarePeg_Two_Ends.md. Assume for this argument that Γ is square-free. For an ordered pair of distinct boundary points U,V let D = V−U and write

    L = |D|,     H = (ρ(U+iD) + iρ(V+iD)) / |ρ(U+iD) + iρ(V+iD)|.

Let K be a compact connected set of such pairs on which H has no continuous real argument. Let d be the minimum of L on K, which is positive by compactness. Fix 0 < t < d and let O be the component of {L > t} containing K.

**For every nonempty open arc J on the unit circle, O contains a pair with H in J for which all four points U+iD, V+iD, U−iD, V−iD miss Γ.**

One can consequently enlarge K by finitely many paths in O to a compact connected family, still with no real argument for H, having such a pair in each strict quadrant. The paths exist because components of open subsets of a surface are path connected. This gives no assurance about a particular smaller family, an exact angle constraint, or a common center. In particular it gives no fourth boundary contact. An attempt to exclude all such missed predictions must use more than the phase and a positive lower bound on length.

## 1. A local consequence of persistent reverse contact

Choose an open subarc J′ of J in a strict quadrant. Suppose the conclusion fails. In the open set O ∩ H⁻¹(J′) the two forward predictions are off Γ. At least one reverse prediction is on Γ. Both cannot be on Γ because they would complete a square on the opposite side of the base.

In each connected open product rectangle contained in this set, the choice of the reverse contact is constant. Indeed the two alternatives are disjoint, relatively closed and cover the rectangle. Thus on the rectangle in parameter coordinates u,v one has

    c γ(u) + e γ(v) ∈ Γ,

where (c,e) is (1+i,−i) or (i,1−i). In either case c/e is nonreal.

We verify why both original arcs are locally straight, with different directions. At any interior parameter pair (u₀,v₀) write z = cγ(u₀)+eγ(v₀). The arc obtained by fixing u₀ and varying v in its open coordinate interval is relatively open in Γ. This follows by composing with the inverse Jordan parametrization and using the openness of an injective continuous interval map into a circle. Choose δ > 0 so that Γ inside the ball of radius δ at z lies on that arc.

For each allowed u set h = c(γ(u)−γ(u₀)). Adding h to any point of Γ inside this ball keeps the result on Γ by the product identity. Take nonzero hₙ tending to zero with directions tending to a unit vector w. For any 0 ≤ s ≤ δ/2, start at z and add hₙ exactly floor(s/|hₙ|) times. All intermediate points stay in the ball. Closedness of Γ gives z+sw ∈ Γ. The relative interior of the resulting segment is open in Γ by the same interval argument. At its midpoint, all sufficiently small allowed translations h must therefore be parallel to w.

The first transformed parameter arc is now locally a straight interval through z, with z interior by injectivity. This interval is also relatively open in Γ, so the second transformed arc is locally parallel to w. Undoing the two complex scalings gives the asserted different directions.

## 2. Move a winding loop away from the chosen phase

The maximal relatively open straight arcs of a Jordan curve are pairwise disjoint and countable, since the parameter circle is second countable. Their closures are line segments, each with its own affine coordinate. Take the products of the closures of ordered pairs of these arcs with different directions. They form countably many closed rectangles in the parameter torus. The interior of any one is disjoint from the perimeter and interior of every other. Each rectangle can be treated in affine coordinates, and there L is the norm of an affine function. Hence its sublevel sets are convex.

Choose s with t < s < d different from the minima of L on all these countably many rectangles. Fix λ ∈ J′. The set

    {p ∈ O : L(p) ≥ s and H(p) = λ}

is compact. Indeed O is closed relative to {L > t}, and the closed band L ≥ s stays away from the diagonal in the compact torus. Section 1 puts every point of this set in the interior of one of the rectangles. Choose a finite subcover of these interiors.

On the component of {L > s} containing K, H still has no continuous real argument. This open connected surface therefore contains a loop on which H has nonzero winding, by the lifting criterion for the real covering of the circle. Choose the loop piecewise linear in parameter charts by subdivision and local homotopy within the open set. Its image has empty interior.

For each selected rectangle with minimum less than s choose an interior center where L < s, by continuity. For each remaining rectangle the entire rectangle has L > s, so choose an interior center off the loop. Project the portion of the loop in each rectangle radially to the perimeter from its center, fixing the exterior. The straight radial homotopy is continuous along the loop and keeps L > s. In the first case a ray from the center cannot reenter the convex sublevel set after leaving it. In the second case there is no sublevel set to avoid. Earlier projections cannot enter another selected interior.

The deformed loop remains in O and retains its winding. It misses the interiors of the finite cover and therefore misses λ. A circle map omitting one point has a continuous real argument, which contradicts this winding. This proves the claim.

## What this leaves unresolved

The argument can use pairs outside K. Extending the same reasoning inside a prescribed angle level set would require a new step. Such a set can have empty interior, so the product rectangles used in section 1 need not be available there. This is a specific reason the conclusion does not settle the conjecture.
