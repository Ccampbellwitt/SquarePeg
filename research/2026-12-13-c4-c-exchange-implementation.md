# C4-C: Exact finite exchange certificates, implementation, and refinement theorem
2026-12-13. Continues the unified feasibility space without altering C4-A or C4-B. C4 and ROOT OPEN. This is an implemented certificate for K22–K23, not a solver for all profiles or a Lean proof.

## 1. Exact arithmetic checker
See c4c/exchange_certificate.py and c4c/test_exchange_certificate.py. For N uniformly spaced circular parameters (not necessarily dyadic in the checker), suppose a hypothetical Jordan extension has upper modulus a on parameter intervals of length 1/N. Its PL interpolation P is uniformly within a, by convexity on each mesh interval. The signed distance to P, with winding index equal to the assumed orientation (+1 or -1) as the interior label, is within a of the Jordan signed distance. This follows as in the unified feasibility-space note, even if P self-intersects. Orientation must be supplied; for unknown orientation both cases must be considered.

For every unordered distinct sample pair compute the two perpendicular completions C,D. Certify the sign of a completion if its distance to P strictly exceeds 7a/4; calculate its winding by integer ray-crossing tests. All inputs are converted to rationals and multiplied by twice their common denominator, so midpoint and perpendicular completions are integer coordinates. Distance to a segment is tested by integer squared comparisons, including the projection-interior case via cross²/length². No floating point is used for certificate decisions. On a one-index grid edge the true completion moves at most a/sqrt(2) from either endpoint, and 7/4 > 1+1/sqrt(2), so a sign certified at EITHER edge endpoint is preserved along the entire true configuration edge. This makes the search graph undirected. Edges incident to the deleted diagonal are forbidden; all remaining one-step grid edges avoid the diagonal. Two sign flags are stored symmetrically under endpoint swap.

Each sign graph is searched for a connected component containing a pair and its swap. A breadth-first spanning tree yields an actual finite path, independently checkable by verify_path. Each path forces its indicated selected sign under square-freeness (K22–K23), so both signs reject the array for the stated modulus and orientation. Only one sign restricts the selected sign; neither sign says nothing about square-freeness. The certificate search uses O(N³) integer segment comparisons and O(N²) graph storage. This is an individual-array rejection test; no assertion that an entire semialgebraic F_n is empty follows from one rejected array.

## 2. Reproducible experiments
For n=32,64,128 use t=2πi/n and rounded integer coordinates 100000 times the following radial samples:
circle: (cos t,sin t);
ellipse: (2 cos t,sin t);
star: (1+0.3 cos 3t)(cos t,sin t);
lobes: (1+0.45 cos 5t)(cos t,sin t).
These samples are not required to be diameter-normalized because the test is invariant under similarities. For each rounded polygon choose a as the maximum over its edges of floor(integer square root of squared length)+1; this is an exact upper bound for the mesh modulus of the polygon itself, since its equal-time edge parametrization has speed ≤Na. It is not claimed as an upper modulus of an unsampled smooth curve. Floating-point trig is used ONLY to generate the rounded integer examples, not in verification.

Actual local execution results, paths lengths are numbers of vertices:
N | shape | a | ext path | int path | reject
32 | circle | 19604 | 0 | 0 | no
32 | ellipse | 39066 | 0 | 45 | no
32 | star | 27001 | 0 | 0 | no
32 | lobes | 46694 | 0 | 0 | no
64 | circle | 9815 | 0 | 0 | no
64 | ellipse | 19609 | 0 | 85 | no
64 | star | 13620 | 95 | 71 | yes
64 | lobes | 24008 | 0 | 0 | no
128 | circle | 4909 | 0 | 0 | no
128 | ellipse | 9815 | 129 | 173 | yes
128 | star | 6825 | 129 | 145 | yes
128 | lobes | 12097 | 0 | 169 | no
Every returned path was independently checked. Four unittest regression tests passed locally, including reversed orientation and rejection of a truncated witness. Run from research/c4c: python -m unittest -v test_exchange_certificate. No CI/Lean run asserted. These familiar curves/polygons contain squares; experiments validate the method, not new cases of the conjecture.

## 3. Completeness for strictly protected continuous exchange paths
Fix ONE continuous Jordan curve with a valid upper profile a_n→0. Let e:[0,1]→(S¹×S¹) minus diagonal be a continuous endpoint-exchange path, and suppose at every configuration at least one of the two perpendicular completions lies strictly on a specified complementary side. If σ denotes that side's sign, the function max(σ f(C),σ f(D)) is continuous positive on the compact path, so its minimum m is positive. The path also has positive parameter distance from the diagonal.

For every sufficiently fine dyadic grid, a grid exchange path can be chosen in an arbitrarily small neighborhood of e, with start a nearest grid pair to e(0) and end its swap. To see this, lift the two parameter coordinates of e separately to R on the interval, partition time finely so both coordinates vary by less than one mesh width on each subinterval, round the sampled lifted coordinates to grid multiples (at the final time choose the swapped start rounding, with appropriate integer shifts), and connect consecutive rounded pairs by one-coordinate grid steps. Each step lies within O(mesh width) in parameter distance of the corresponding original subpath point; modulo reduction preserves the endpoints. For small mesh the whole grid path avoids the diagonal. Uniform continuity of the completion signs then gives a protected margin at least m/2 on its vertices. The interpolation signed-distance error is ≤a_n, so for all sufficiently large n the indicated completion at every vertex has polygon signed margin >7a_n/4 (take e.g. a_n<m/8). Thus the implemented search finds an exchange path of that sign. The proof is unchanged for irrational true grid coordinates as a mathematical statement; an exact rational implementation can also use suitably close rational coordinate approximations with a conservative total error bound covering both sample perturbation and modulus.

Conversely each actual certificate on exact samples lifts to a continuous protected exchange along the true parameter grid edges, by the margin proof in §1. Consequently along the actual dyadic samples of a fixed curve, the existence of a protected exchange of either sign is equivalent to eventual detection at all sufficiently fine grids (indeed detection at any valid resolution implies the continuous property). This removes discretization as an obstruction for fixed strictly protected paths. It does not supply the paths.

## 4. Exact obstruction to universal exchange-only completeness
For a round circle, any continuous exchange path must pass through a diameter chord: in cylinder coordinates t=(s_B−s_A) mod 1 in (0,1), the endpoint difference changes from t_0 to 1−t_0, so it takes value 1/2 for the standard uniform parametrization (or use circular angular separation for any parametrization). The perpendicular completions of that chord both lie on the circle. Thus NO strictly protected exchange path of either sign exists. This explains the inconclusive circle results and proves that the exchange test alone cannot be a complete square-existence test, even over smooth curves. The core metric clearance constraints nevertheless reject the circle at sufficient resolution for any fixed positive clearance profile: sample an actual square's vertices increasingly closely; for the fixed dyadic separation cutoff of its opposite vertices, both completion distances to samples tend to zero. More generally this argument applies to any fixed nondegenerate exact square. The combination of geometric clearance and phase certificates is therefore important; neither a failed search nor a phase barrier by itself settles the conjecture.

## 5. Next proof priority
Use actual same-curve paired winding to show either protected opposite sign exchanges exist OR a phase barrier contains a nondegenerate four-contact geometry (or violates an established winding restriction). The circle shows why the barrier alternative is indispensable. The genuine analytical gap is now the construction or exclusion of these barriers, not the finite graph search. The previously accumulated conditional branches must remain guarded. C4-A and C4-B retained. C4 and ROOT OPEN; no general feasibility exhaustion, no Lean verification of new results.
