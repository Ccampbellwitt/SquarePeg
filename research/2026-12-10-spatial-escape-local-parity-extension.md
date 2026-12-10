# Spatial escape, localized parity, and straight-tail exclusion

2026-12-10. This note records the current proof targets and a new geometric local cancellation mechanism. The general Square Peg Conjecture is not proved. Lean formalizes only the elementary inequalities and integer parity statements in the accompanying module; compactness, genericity and bordism arguments below are paper-level.

## Spatial barrier and its limitation

For p at distance d>0 from the boundary, an inscribed square containing p has side s>=sqrt(2)d (the nearest vertex of a square is at distance at most its circumradius). If a side passes through p, its distances a,b to its two endpoints are >=d. Then s=a+b>=2d; the other two vertices have squared distances a^2+s^2 and b^2+s^2, each >=5d^2. The angle between the latter rays has tangent 1/(1-ab/(a+b)^2), hence belongs to (45 degrees, arctan(4/3)].

Fixed interior disk protection alone does not preserve coverage parity. Ellipses x^2/9+y^2/b^2=1, 1<=b<=2, have unique square of half-side c=3b/sqrt(9+b^2). At p=(1.5,0), that square crosses p when b=sqrt(3); the disk of radius 0.5 around p stays inside all ellipses. Global odd parity persists but spatial parity changes. Thus do not assume spatial escape is forbidden universally.

For finite generic cyclic square counts, mod-2 coverage changes across an uncancelled edge away from other edges. If an edge penetrates the original interior by distance d, odd coverage reaches arbitrarily close to that depth, assuming no overlapping edge cancellations. The universal interior odd-coverage lower bound is still open.

## Localization of odd parity

Assume a square-free limiting Jordan curve and uniform parametrized smooth approximations. Compactness and injectivity force the diameters and circular parameter spans of all exact squares to tend uniformly to zero. The standard generic smooth cyclic square count is odd (see Matschke, On the Square Peg Problem and Its Relatives, arXiv:1001.0186). Represent each sufficiently small configuration by a circular parameter mean. Use half-open dyadic intervals to assign every representative once. An odd parent count has an odd child; successive infinite subsequences give nested closed interval closures converging to a point. This is an odd count of representatives, not yet a count of squares fully contained in the extracted arc. Control of squares straddling the cut is required for the latter assertion; an odd cluster cannot simply be assumed isolated.

## Proper line parity (paper-level)

For a smooth proper embedded line agreeing with a straight line outside a compact set and straightenable by a jointly smooth compactly supported isotopy through embeddings, generic nondegenerate cyclic square configurations have even parity. Each such square has at least two vertices off the fixed line (three square vertices cannot be collinear). These two are in a bounded disk, bounding the side length and hence all vertices. Uniform regularity of the isotopy prevents collisions: shrinking square edges would be perpendicular secants converging to one tangent line. The standard equivariant mod-2 zero-set bordism, applied to cyclic configurations of four distinct line parameters (cyclic order induced by the line), preserves parity along a generic perturbation of the isotopy. At the straight line endpoint the count is zero. This argument assumes transverse endpoints and the usual protected transversality; it is not formalized here.

## NEW: exact geometric exclusion of mixed squares

Let an embedded compact arc A have endpoints (l,0),(r,0), l<r, and lie in the closed region l<=x<=r, y>=0. Append the two open horizontal tails x<l and x>r, y=0. Then every nondegenerate square in the union lies wholly in A.

Proof: If there is a left tail vertex, take a leftmost square vertex (X,0), X<l. Label its adjacent edge vectors (x,y),(-y,x) in positive orientation. Leftmost and bottommost imply x>=0, y>=0, -y>=0. Thus y=0 and x>0. The quarter-turned neighbor (X,x) lies outside the cap and off the tails, contradiction. If a right tail occurs take the rightmost one. Then x<=0, y>=0, x>=0, so x=0 and y>0; the neighbor (X,y) is impossible. This proves exclusion for all squares, regardless of cyclic order.

A near-cap with y>=-eps and the same slab admits only leftmost tail contacts with l-X<=eps (and the symmetric rightmost statement). At a leftmost tail vertex the neighbor (X-y,x) has abscissa X-y<=X+eps. If it lies in the cap, l<=X-y gives the bound. Otherwise x=0; the other neighbor (X,y) then must be in the tails and y=0, contradicting nondegeneration. Choosing the extreme tail bounds all left tail vertices. This estimate is independent of length or curvature.

Corollary: for a smooth cap with smooth proper straight-tail extension and the above isotopy and genericity hypotheses, internal cyclic square parity is even. No mixed square can compensate an odd internal parity. This is a tool for attacking the localized odd cluster, not a universal cap-decomposition theorem.

## NEW: limit of mixed configurations

Suppose a sequence of near-caps with fixed endpoints and eps->0 converges uniformly to a cap, and every extension is generic and straightenable as above. If the internal cyclic square counts are odd, the mixed counts must be odd and nonzero. All mixed square vertices are bounded; the tail contacts are confined to shrinking neighborhoods of the endpoints by the preceding inequality. Take a convergent subsequence of mixed squares. If the limiting arc has no square, every such sequence collapses at an endpoint, since all limiting vertices lie in the cap. Thus any uniformly regular endpoint collars would rule out mixed squares, and force even internal parity. Here uniform regularity can be replaced by a uniform opposite-cone secant condition with half-angle strictly less than 45 degrees for all sufficiently short parameter differences in the collar. If there were collapsing squares there, two perpendicular edges would both lie in the same double cone, impossible.

More generally, for an arbitrary cut arc extended by fixed smooth exterior tails, odd internal counts force a mixed square in the limiting extension if endpoints and all exterior portions have protected regular collars, and all mixed configurations are bounded. This follows by compactness; mixed configurations cannot collapse in the interior of the retained arc because they have an exterior contact. The limiting mixed square can touch an added tail, so it is NOT necessarily an inscribed square on the original Jordan curve.

## Remaining objective

We need a construction of a parity-neutral extension around the odd localized cluster, including protection of the cuts. The cap condition is sufficient and geometrically exact but is not automatic for arbitrary Jordan arcs. A dyadic parity point may be a highly oscillatory point with no such cap neighborhood. Nor does measure zero, positive enclosed area, or a fixed interior disk establish that such a neighborhood exists. The target is to show the odd parity cannot be absorbed by mixed or cut configurations, or to turn those configurations into exact squares on the original curve.

Scope: no claim that the unrestricted conjecture, universal odd-coverage bound, or parity-neutral extension lemma has been proved. No novelty claim. Lean covers spatialEscape_side_bound, spatialEscape_far_vertices, localExtension_left_corner, localExtension_right_corner, localExtension_near_left, localExtension_odd_child, localExtension_mixed_odd, localExtension_no_left_tail, localExtension_no_right_tail, localExtension_near_tail_gap.
