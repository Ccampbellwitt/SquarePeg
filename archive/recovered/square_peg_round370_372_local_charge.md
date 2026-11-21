# Square Peg Conjecture — Rounds 370–372
## Local winding, corner cancellation, and a single-singularity polarity obstruction

**Status:** Topological deductions from the odd bad-wrapping theorem of Cole Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths* (2023), arXiv:2301.01340, Section 2/Lemma 1. The unrestricted Square Peg Conjecture remains open. Exact polygon computations use only `fractions.Fraction` and **do not** enumerate squares. The finite-corner existence theorem below is a proof of a previously known special case, not a novel resolution of the conjecture.

### 1. Conventions and the square-completion map

Let `gamma:R/Z -> C` traverse a Jordan curve counterclockwise and let `rho_C` be the continuous signed distance, negative on the bounded Jordan domain, zero on C, positive outside. For an ordered boundary-point pair:

\[
 a=\gamma(t),\quad b=\gamma(t+\delta),\quad
 c=a+J(b-a),\quad d=b+J(b-a),\quad
 G_\delta(t)=(\rho_C(c),\rho_C(d)),
\]
with `J(x,y)=(-y,x)` and `0<delta<1`.

If C is square-free, `G_delta(t) != (0,0)` for every t and delta and Hugelmeyer's Lemma 1 says its winding is an **odd integer** for every delta. By continuity of the zero-free map on the ordered-pair cylinder, the winding is independent of delta in that situation.

### 2. Local winding decomposition (exact)

Fix delta. Assume `G_delta` is zero-free and there are disjoint closed parameter intervals `I_1,...,I_m` such that `G_delta(t)` is in the open third quadrant `Q_{--}={x<0,y<0}` outside their interiors, and that each interval has both endpoints in `Q_{--}`.

For each j, close the path `G_delta|_{I_j}` by the straight segment from its terminal point back to its initial point. This closing segment lies inside `Q_{--}`, so misses zero. Define `nu_j(delta)` to be the integer winding of that closed path.

Then

\[
 \boxed{\operatorname{wind}(G_\delta,0)=\sum_{j=1}^m \nu_j(\delta).}
\]

Proof: subdivide the original parameter loop into the exceptional arcs and complementary arcs. Replace every complementary arc by a connector inside the convex quadrant Q--. Since both actual arcs and the replacement connectors lie in Q--, they are homotopic relative to their endpoints in R²\{0}. The resulting path decomposes into the closed local loops. This is winding additivity, not a square count.

If C is square-free and fixed interval endpoints remain in Q-- for all `0<delta<delta0`, the indices `nu_j(delta)` are **constant integers** as delta varies: the local closed loops form a zero-free homotopy.

### 3. Exact rational corner test

For a rational convex polygon, use the signed defining function

\[f(z)=\max_{\text{directed edges }(p,v)}[-\det(v,z-p)].\]

It has the same inside/on/outside signs as signed Euclidean distance. The target `G_delta` is piecewise affine in parameter t. Breakpoints occur at polygon vertices, shifts of those vertices by delta, and intersections of affine constraint pairs. Rational arithmetic allows complete exact winding via ray crossings, exact nonzero verification and exact negative-quadrant checks.

Reference polygon A: `(0,0),(2,0),(7/4,1)`; polygon B, extremely thin: `(0,0),(2,0),(1999/1000,1/1000)`.

For each vertex parameter `j`, take collar `I_j=[j-M delta,j+M delta]` mod perimeter, with M=4 for A and M=4000 for B. Every target-map coordinate is strictly negative outside these collars at all tested separations. Closing each collar inside Q-- yields exact local winding:

| Polygon | delta | M | local indices at 3 vertices | total |
|---|---|---:|---|---:|
| A | 1/20 | 4 | 0,0,0 | 0 |
| A | 1/1000 | 4 | 0,0,0 | 0 |
| B | 1/100000 | 4000 | 0,0,0 | 0 |
| B | 1/1000000 | 4000 | 0,0,0 | 0 |

Checks are provided by `square_peg_round370_selfcontained_verifier.py`. Its reported knots suffice because every coordinate of the map is exactly affine between consecutive knots; there is no missed zero or missed ray crossing between knots.

On B, at **larger** separations, exact full-loop windings are

\[ W(1/1000)=2,\quad W(1/2000)=1,\quad W(1/3000)=0. \]

These winding differences imply completed-square zeros in the intervening separation bands, without locating or enumerating squares. It is **not** legitimate to regard the winding +1 at delta=1/2000 as an intrinsic corner charge: it disappears as the corners become geometrically resolved.

### 4. Why small angles require very small scales

Take a wedge with rays at angles `0` and `theta in (0,pi/2)` and domain the sector between them. A chord on the outgoing horizontal ray with starting point `a=(r,0)` and endpoint `b=(r+s,0)` has completed corners `c=(r,s)`, `d=(r+s,s)`.

Both are inside that wedge **only if**

\[s<r\tan\theta,\quad\text{i.e.}\quad r>s\cot\theta.\]

Thus even this elementary inside-corner guarantee may require collar distances of order `s cot(theta)` from an acute vertex. For the needle polygon, `cot(theta)` at its sharpest corner is of order 2000, so its large exact collar multiplier M=4000 is geometrically unsurprising. No corner-independent collar bound should be assumed.

### 5. Wedge cancellation and piecewise C1 curves (classical special case)

Assume C is a Jordan curve which is a regular C1 embedding on each of finitely many closed arcs, with nonzero one-sided derivatives at their endpoints, and with the two distinct incident geometric rays at every corner (nonzero opening angle). Use a small fixed window around each corner.

Away from these windows, uniform C1 regularity and orientation guarantee that for sufficiently small delta both completion corners c,d lie strictly inside C: the local tangent geometry is a left-facing half-plane. In a corner window, rescale space and parameter by delta. The rescaled boundary converges locally to a two-ray wedge (with speeds determined by the nonzero one-sided derivatives); the rescaled signed-distance map converges uniformly on bounded parameter windows to the wedge completion map.

The wedge map has no simultaneous zero for distinct a,b: no nondegenerate square has all four vertices on a union of two rays. This holds for every opening angle from 0 to 2pi, excluding the degenerate endpoints. The local winding is zero because one may continuously vary the wedge opening toward pi (straight line) while preserving nonvanishing, and choose the collar endpoints far enough from the vertex to remain strictly in Q-- during the deformation. On the straight line, both completed corners are inside, so the index is visibly zero. Uniform convergence transfers this local conclusion to the original curve, for sufficiently small delta.

Therefore `wind(G_delta,0)=0` for sufficiently small delta, and Hugelmeyer's odd-wrapping theorem rules out a square-free C. This re-proves a **known** piecewise-regular finite-corner special case without searching for squares.

**Crucial assumption:** The regular C1 behavior extends to both sides of each corner, with nonzero limiting velocity. Pointwise convergence of the boundary to two rays does NOT suffice: our earlier square-tooth construction, which is superpolynomially close to ideal rays in positional scale, can still have arbitrarily small exact squares. The scale-synchronous error can be comparable to the squares' own sides.

### 6. New conditional single-singularity localization statement

Suppose, hypothetically, C has no square and is regular C1 except at finitely many singular parameters `p_1,...,p_m`. Select mutually disjoint fixed neighborhoods `I_j` of the singular parameters whose endpoints lie on regular arcs. By compactness of the complement of their interiors, for sufficiently small delta the completion corners are both inside on that complement (and near every chosen endpoint), so the decomposition above applies.

For each j, `nu_j(delta)` is constant as delta decreases, since the curve is assumed square-free and the endpoints remain in Q--. Let the constants be `nu_j`.

Hugelmeyer's odd theorem implies

\[\boxed{\sum_j \nu_j \equiv 1 \pmod 2.}\]

In particular **at least one fixed singularity has odd index**. This is stronger than simply saying that the total microscopic flux is odd: the index is assigned to an individual singular window and is independent of delta sufficiently small.

At that particular singularity, because an odd winding is nonzero, the local target path (closed inside Q--) must intersect both vertical rays, positive and negative. Thus for **every sufficiently small delta** there are two starting parameters in that same singular window with:

- `c_delta(t_plus) on C` and `d_delta(t_plus) strictly outside C`;
- `c_delta(t_minus) on C` and `d_delta(t_minus) strictly inside C`.

These are *opposite-polarity inscribed right-isosceles triangles*, not squares. Because the smooth portions cannot support these contacts at arbitrarily small delta, the two families of contacts necessarily accumulate at the **same singular point** as delta tends to zero. Their chord lengths tend to zero by uniform continuity.

The beta-flatness bound of Round 363 also applies to each triangle:

\[\beta_C(a,|b-a|)\ge 1/(2\sqrt 2).\]

**Conditional obstruction:** A square-free Jordan curve with finitely many singular points must have at least one singularity supporting *both* three-point-contact polarities at all sufficiently small chord separations, with uniformly nonflat boundary geometry at the chord scale.

This is compatible with our knowledge that the unrestricted conjecture is open. We have not shown that such a singularity is impossible.

### 7. Next proof target

Investigate a **one-sided sign obstruction** on the two opposed triangle-contact paths concentrating at the same singularity. For the slow double spiral, the interturn pitch is much smaller than its radius; a single tangent-ray model does not control these contacts. A candidate additional geometric hypothesis is a scale-dependent *uniform width separation* for distinct strands, or a controlled distortion of the cyclic order of points in disks at the chord scale. The important missing theorem would force one of the two local contact polarities to disappear, contradicting an odd local index. That remains unproved for arbitrary Jordan curves.