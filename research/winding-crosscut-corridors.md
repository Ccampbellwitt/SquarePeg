# Ordered full-turn crosscuts and thin four-strand corridors

## 1. Complete angular traversals without monotonicity

Let gamma:[a,b] -> R² be an embedded continuous arc of diameter d>0, and C its closure by the straight chord from gamma(b) to gamma(a). Let z be outside C with positive integer winding n. Reverse orientation for negative winding. Assume n>=2. The angular lift theta of gamma about z, normalized to theta(a)=0 by choosing the initial ray, satisfies theta(b)=2pi*n minus the angular increment of the chord. The latter has absolute value <pi (a segment avoiding z). Thus theta(b)>2pi(n-1).

For each k=0,...,n-2 let t_(k+1) be the first time theta reaches 2pi(k+1), and let s_k be the last time it equals 2pi*k before that first hit. Existence follows by continuity. The open interval (s_k,t_(k+1)) has 2pi*k < theta < 2pi(k+1); otherwise continuity contradicts the first/last hit definitions. These time intervals have disjoint interiors, and at most a shared endpoint between consecutive intervals. Each extracted arc therefore crosses the entire slit domain from one bank to the other without meeting the cut in its interior.

Use polar coordinates (phi,r) in [0,2pi] x [r_min,R], where r_min>0 is smaller than the minimum distance of the compact arc from z and R strictly exceeds its maximum distance. The two ray banks phi=0,2pi are distinct boundary segments. Each extracted traversal lifts to an embedded crosscut joining the left and right sides of this rectangle and otherwise lying in its interior. Their interiors are disjoint by injectivity of gamma. Even if consecutive arcs share an endpoint in the plane, these endpoints are on opposite banks of the rectangle; endpoints on the same bank are distinct. Hence the lifted closed crosscuts are pairwise disjoint.

By the Jordan crosscut separation theorem in a rectangle, they have a consistent total bottom-to-top ordering, the same order at both banks. More explicitly, any one crosscut separates the bottom side from the top side; a disjoint crosscut is entirely in one of those two components apart from its bank endpoints, which are on corresponding intervals on both sides. This proves the order by sorting the endpoints on one bank. Each individual extracted turn can also be closed by a radial segment to make a simple Jordan curve of winding one about z. Its closing segment need not belong to the original arc.

This construction requires neither monotone radius nor monotone angle. It does not claim that the crosscuts are radial graphs: each can intersect a ray more than once.

## 2. A common thin corridor for four complete traversals

Suppose there are m=n-1 extracted crosscuts, m>=4. Sort them by the order above, and partition the first 4q into successive groups of four, q=floor(m/4). For each group take the open corridor between its innermost and outermost crosscuts, bounded at the two banks by the joining radial intervals. Crosscut separation shows that these corridors have disjoint interiors. Their images under the polar-coordinate homeomorphism of the open slit domain are disjoint measurable sets inside the disk of radius R, with total planar area at most pi R². Thus some one corridor U, containing the same four ordered crosscuts, has area A<=pi R²/q. Its area is positive because it is nonempty and open. This is a finite pigeonhole argument; no estimate on arc length or number of oscillations is needed.

For phi in (0,2pi), define W(phi)=integral_{r:(phi,r) in U} r dr. Polar Fubini gives integral_0^{2pi} W(phi) dphi=A. Fix a ray in the slit interior. Along its radial segment from bottom to top, take the first hit of the outermost crosscut, and the last hit of the innermost crosscut before it. These hits exist: to reach the outer crosscut from the bottom one must cross the inner, by separation. Denote their radii u<v. The intervening open radial segment lies inside U, since it meets neither bounding crosscut, and must cross each of the two intermediate crosscuts by their separation property. Thus there are four points, one on each of the fixed four traversals, on this radial interval. The interval contributes (v²-u²)/2 to W(phi), so
  (v-u)² <= v²-u² <= 2W(phi).
If u>=rho>0 one also has v-u<=W(phi)/rho. No continuous selection of the four hits is asserted.

Let B={phi: W(phi)>4A/pi}. Markov's inequality gives |B|<=pi/4. Outside B the four points can be selected within one radial interval of width at most sqrt(8A/pi). Moreover, treating angles modulo 2pi and ignoring the finitely many cut angles, the union of the four translates B-j*pi/2, j=0,1,2,3, has measure at most pi. Hence there exists an angle phi such that all four perpendicular/opposite rays phi+j*pi/2 are good. The same four complete traversals supply four nearby points on each of these rays. This is a sixteen-point geometric arrangement, not an inscribed square: radii on different rays need not be close to one another, and their centers need not be the center of any inscribed square.

## 3. Apply the winding concentration hypothesis

For each smooth subarc in the preceding concentration theorem, assume |integral w|>=c>0 and diameter d tends to zero. The winding function is supported inside the convex hull, hence inside a disk of area pi*d². There exists a point off the closed path with |w(z)|>c/(2pi*d²); otherwise the absolute winding integral would be <=c/2. Such a point is in the convex hull, and all arc points are at distance <=d from it (by convexity and the definition of diameter). Take R=2d. For sufficiently small d the absolute winding n>=8, and q=floor((n-1)/4)>=n/8. Using the weaker inequality n>c/(2pi R²), the selected corridor satisfies
  A <= pi R²/q <= 8pi R²/n < 16pi² R⁴/c.
Consequently, on a set of angles of measure at least 7pi/4, including a simultaneous choice of four rays at right angles, there are four points on the same four complete traversals within radial width
  sqrt(8A/pi) < sqrt(128pi/c) R².
This strengthens the isolated return estimate: a common set of four disjoint angular traversals has small radial spread on most rays. It holds for each sufficiently small concentration arc, not only for monotone spirals.

## 4. What is still missing

Thin area is weaker than uniform Hausdorff closeness or a common graph representation; a corridor can concentrate its width on a small set of angles. Even exact agreement of the four radii at each of four good rays does not ensure agreement between different rays. The argument therefore does not prove a square on these strands, much less a square on the original limiting Jordan curve with diameter bounded away from zero. All the concentration scales may shrink. Closing an individual extracted traversal by a radial segment gives a Jordan loop, but a square theorem for that loop could use points on its artificial closing segment.

The next square-specific task is to obtain a nonzero degree for a four-arc configuration box from this ordered-corridor geometry, or identify additional conditions under which an inscribed square of a closed traversal can be transferred to the original arc. To pass to a general limiting Jordan curve still requires either an argument directly on its arcs or uniform noncollapse. No such claim follows from the present result.

The Lean additions in QuantitativeStability.lean formalize conservative finite area pigeonholing and the radial-width inequalities. Crosscut separation, polar Fubini, and the application to signed winding concentration are paper-level arguments using standard topology and measure theory, not Lean-certified results.
