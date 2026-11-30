# Uniform noncollapse under relative chord flatness and bounded turning

## Theorem (paper proof; no novelty claim)

Let gamma:R/Z -> R² be continuous and injective. Assume there are K>=1, eta>=0 and delta in (0,1/2) such that for every positively oriented parameter arc I=[a,b] of length <=delta, with a!=b,
  diam gamma(I) <= K |gamma(b)-gamma(a)|,
  dist(gamma(t), line(gamma(a),gamma(b))) <= eta |gamma(b)-gamma(a)| for all t in I.
Suppose eta <= 1/[100 K(1+4K)]. Then there exist simple polygonal interpolants gamma_n converging uniformly to gamma, and a number rho>0 independent of n, such that for all sufficiently large n, no square on gamma_n has diameter <rho. Classical square existence for simple polygons and compactness then imply a nondegenerate square on gamma. The claim is a sufficient criterion, not a proof for arbitrary Jordan curves or a claim of a new literature class.

## 1. Quasiuniform spatial mesh

For mesh target m>0, start at parameter 0 and repeatedly choose the first later parameter at chord distance m from the previous sample, until the end of the parameter interval [0,1] is reached or no such point remains. Each full step has parameter length bounded below by a positive number depending on m (uniform continuity), so the process is finite. Each full arc is contained in the closed ball of radius m about its first sample. The leftover arc is contained in the ball of radius m about the last sample. If the last full step ends at 1 there is no leftover; otherwise merge the last full step with the leftover. The merged arc has diameter <=3m (triangle inequality) and chord <=2m. For m small the mesh has at least three full steps. By uniform continuity of the inverse parametrization, any connected arc of diameter <=3m has parameter length tending uniformly to zero: all parameters lie in a circular ball of radius tending to zero, and the connected arc cannot wind through its complement. Thus the merged arc is short enough for bounded turning, and its chord is >=m/K because it contains the last full chord of length m.

Put h=m/K and C=2K. Every polygon edge has length in [h,Ch]. Each parameter mesh interval tends uniformly to zero. Linear interpolation in parameter converges uniformly since each corresponding curve arc has diameter <=3m, and a convex combination of its endpoints stays within 3m of any point of that arc.

## 2. Common short containing arc

Choose rho>0 small enough that any finite collection of original curve points of diameter <2rho has its parameters in a circular arc of length <delta/3, using the inverse modulus of gamma (for instance insist that all are within circular distance delta/8 of the first parameter). For sufficiently small m, uniform polygon error is <rho/2 and mesh intervals are <delta/3 (choose smaller if necessary). For a collection of polygon points of diameter d<rho (including coincident points), their parameters lie in a short arc; extend this arc from the first to the last of the containing mesh edges. Choose its endpoints at mesh vertices, using the shorter parameter arc selected by the inverse modulus. Its parameter length is <=delta for sufficiently small mesh; it has distinct sample endpoints, and contains the full intervening edges. Endpoint distances from the first and last selected polygon points are <=Ch, so its chord length L satisfies L<=d+2Ch=d+4Kh. If the selected points are all on a single edge this construction just uses that edge. When a selected point is itself a vertex choose the incident edge within the selected arc or include one adjoining edge, with the same bounds.

Relative flatness confines the entire original arc to a strip of halfwidth eta L about its chord line. All corresponding polygon edges lie in the strip by convexity.

## 3. Below-mesh monotonicity

If d<h/2 (in particular d=0), L<=(1+4K)h. The strip halfwidth is <=h/(100K). Each full polygon edge in the containing arc has length >=h and transverse displacement <=2eta L<=h/(50K), so its absolute projection onto the chord direction is >=h/2 by Pythagoras. Adjacent projected edge directions cannot have opposite signs. Otherwise let the common vertex have projected coordinate x0. Choose the coordinate x0 plus or minus h/4 on the overlapping projection intervals. By continuity of the original curve's scalar projection on each of the two corresponding original arcs, there are parameters u,v on opposite sides of the common vertex with exactly this coordinate. Their spatial separation is <=2eta L (same horizontal coordinate, both in strip). The subarc from u to v contains the common vertex, so its diameter is >=h/4. Bounded turning gives h/4 <= K*2eta L <=h/50, contradiction.

All projected edge directions therefore agree, and the polygon interpolation is strictly monotone in that projection across the containing arc. This proves simplicity: if two distinct parameters of the polygon have the same image, apply the preceding argument with d=0 to their short containing arc; strict monotonicity contradicts equality. This includes adjacent-edge overlaps and nonadjacent crossings. The construction is a simple closed polygon for sufficiently small m.

Now suppose a square of diameter d<h/2 exists. If its first and last vertices in parameter order enclose a whole mesh edge, their absolute projection difference is >=h/2 by monotonicity, contradiction. Otherwise the four vertices lie on at most two consecutive edges. These lie in a union of two rays with a common apex, which cannot contain a nondegenerate square (three points on one ray are collinear; the two adjacent-pair partitions use parallel distinct lines; the opposite-pair partition places the apex at the diagonal intersection but opposite square vertices lie on opposite rays). Thus no such square exists.

## 4. Above-mesh, small spatial scales

If h/2<=d<rho, then L<=d+4Kh<=(1+8K)d. The containing strip has full width <=2eta(1+8K)d<= (1/25)d, since K>=1 and (1+8K)<=2(1+4K). But the minimal strip width of a square of diameter d is its side length d/sqrt(2): its projection width on any unit normal is s(|cos theta|+|sin theta|)>=s. Contradiction.

Together steps 3–4 exclude every square of diameter <rho on every sufficiently fine interpolant, not only those above the mesh. This is the substantive uniformity requirement absent from an estimate at one fixed scale.

## 5. Limit and scope

Use the classical polygon square theorem to choose a square on each sufficiently fine simple polygon. Its diameter is >=rho. Extract a convergent subsequence of the four vertex parameters in the compact parameter torus. Uniform convergence of the interpolants passes the polynomial square conditions to gamma, and the diameter lower bound prevents total collapse. A zero of the square detector with positive diameter has four distinct vertices (midpoints coincide, nonzero perpendicular equal diagonals). This proves the conditional theorem.

The assumption of uniform relative chord flatness on all sufficiently short arcs, together with local bounded turning, has not been derived for arbitrary Jordan curves. We do not assert that this criterion lies beyond recent finite-variation or Liouville-regular existence results; a literature comparison would be needed. It is an independent elementary route to a uniform noncollapse bound for the specified class.

Supporting Lean additions certify numerical bounds only. The mesh construction, topological simplicity, strip estimate in Euclidean geometry, and polygon existence/limit integration are presented here as a paper proof requiring review, not a Lean-certified theorem.
