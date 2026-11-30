# Synchronized two-sided signed action obstruction

## 1. Statement and scope

Let gamma:S¹->R² be an oriented Jordan parametrization, and let H(t,s) be the common physical collar homeomorphism of PR107, with H(t,0)=gamma(t), negative s on the interior side, positive s on the exterior side. Let lambda=y dx. For arbitrary prescribed positive sequences h_n^-,h_n^+ tending to zero, denote the corresponding two level curves by L_n^-(t)=H(t,-h_n^-) and L_n^+(t)=H(t,h_n^+).

**Paper theorem.** If gamma has no nondegenerate inscribed square, then for every such pair of depth sequences there exist a subsequence n_k, one parameter t*, two positive constants c_-,c_+, and oriented subarcs on the respective level curves with endpoint parameters tending to t* and absolute lambda integrals at least c_- and c_+, respectively, along the SAME indices n_k. The arcs have diameters tending to zero. The constants and point may depend on the prescribed sequences.

More precisely there is a dichotomy in any admissible common crosscut sampling grid (defined below): either large signed increments occur between matched bridge endpoints on both sides, with the same sign and discrepancy tending to zero; or a single shrinking grid piece has large oscillation of the primitive on BOTH of its horizontal arcs. The second alternative need not give the same signs on the two sides. This strengthens the unsynchronized necessary condition of PR110 without assuming synchronized conformal angles or radial rectifiability.

The theorem uses the implication from Liouville regularity to square existence and the rectifiable approximation formulation in Asano–Ike, Liouville regular Jordan curves (arXiv:2609.11598), and The Rectifiable Rectangular Peg Problem (arXiv:2412.21057). These are external results; no priority claim or complete conjecture proof is made.

## 2. Zero-area reduction and arbitrary paired levels

A square-free compact planar set has zero Lebesgue area: if its area is positive, continuity of translations in L¹ ensures that the intersection of the set and its three translates by the negatives of the other vertex offsets of a sufficiently small positive axis-aligned square has positive area. Thus under the no-square hypothesis Area(gamma)=0.

Let A_n denote the closed annulus between the two level curves. For the prescribed depths it is H(S¹ times [-h_n^-,h_n^+]); all of it lies in a bounded neighborhood whose maximum distance from gamma tends to zero by uniform continuity. Hence Area(A_n)->0 by continuity from above for shrinking closed Euclidean neighborhoods of a compact zero-area set. No estimate on the relative rates of the two depths is necessary.

Choose a cyclic parameter grid t_{n,0}=0<t_{n,1}<...<t_{n,m_n}=1 with mesh tending to zero. At each distinct grid point choose a simple rectifiable crosscut B_{n,i} between the two level curves with interior in the open annulus, oriented from inner to outer. Require pairwise disjoint bridges, endpoint parameters t_{n,i}^-,t_{n,i}^+ in the cyclic grid order on each level, max_i |t_{n,i}^sigma-t_{n,i}|->0 on consistently chosen lifts, max_i length(B_{n,i})->0, and the bridges in shrinking parameter neighborhoods of their corresponding grid points. The last bridge at t=1 is a period repeat of the first. Such a sequence is an admissible grid.

Admissible grids exist for every prescribed pair of depths. For a fixed finite cyclic partition choose pairwise disjoint open parameter neighborhoods of its grid points with closures disjoint. The straight segment joining H(t_i,-h_n^-) to H(t_i,h_n^+) has length tending to zero and lies in a physical neighborhood of gamma(t_i). Take its first hit of the exterior level and last hit of the interior level preceding that hit. The resulting straight subsegment is a crosscut in the open annulus except for endpoints. Continuity of H inverse forces its parameter projection into the selected neighborhood for sufficiently large n. The segments for different grid points are disjoint and in cyclic order. For a sequence of finite partitions of mesh tending to zero choose increasing thresholds so that the k-th partition has such bridges, with maximum length and parameter errors <1/k, for every n beyond its threshold. Use partitions tending to finer ones sufficiently slowly along the already prescribed depth sequences. There is no need to pass to a depth sequence selected after the partition.

The disjoint crosscuts partition the annulus into Jordan sectors bounded by consecutive bridges and the intervening two level arcs, as in PR110. Their interiors are disjoint. The topology follows from the collar homeomorphism and the order of disjoint proper crosscuts of an annulus. Their boundaries are rectifiable, so Green's theorem applies.

## 3. Uniform matching of sampled signed increments

Fix n and omit its index temporarily. Let J_i be the lambda integral along B_i from inner to outer, so |J_i|<=M ell_n, where M bounds |y| on a fixed physical neighborhood and ell_n=max_i length(B_i). Denote by U_i^- and U_i^+ the signed lambda integrals of the oriented horizontal arcs between consecutive bridge endpoints i,i+1, each in the common positive boundary orientation.

Green's theorem gives, with a consistent sign for all sectors (the particular sign will not matter),
 U_i^- - U_i^+ + J_(i+1) - J_i = e_i,
where |e_i| is the area of sector i. Thus sum_i |e_i|<=Area(A_n).

Normalize the two sample arrays separately at their first bridge endpoints:
 S_0^sigma=0, S_j^sigma=sum_(i<j) U_i^sigma.
For any 0<=a<b<=m_n, telescoping yields
 |(S_b^- - S_a^-)-(S_b^+ - S_a^+)| <= Area(A_n)+2*M*ell_n =: eta_n.
In particular max_j |S_j^- - S_j^+|<=eta_n, where eta_n->0. This is a whole-grid uniform matching of signed increments, not just of unsigned oscillations. The number of bridges does not appear.

If the arrays are not discretely equicontinuous along shrinking nominal parameter spans, then there exist n_k->infinity and a_k<b_k with t_{n_k,b_k}-t_{n_k,a_k}->0 and |S_b^- - S_a^-|>=c>0. By passing to a subsequence the two endpoint parameters converge to one t*. The matched increment on the outer side differs by at most eta_n, so for large k it has the SAME sign and absolute value >=c/2. This is the first alternative of the theorem. Failure for the outer array gives the same result because the discrepancy estimate is symmetric. Cyclic intervals can be treated on a real lift; the full-period increments are uniformly bounded by Green's theorem for the two bounded level interiors.

## 4. The residual obstruction inside one grid piece

For each horizontal arc define
 O_{n,i}^sigma=sup |integral lambda along a positively oriented subarc of that horizontal piece|.
It is finite and attained by compactness and continuity of the smooth level primitive. Put
 w_n=max_i min(O_{n,i}^-,O_{n,i}^+).
If w_n does not tend to zero, pass to a subsequence with w_n>=c>0 and choose a maximizing grid piece at each such n. Then BOTH of its horizontal arcs have subarcs with absolute integral >=c. By the vanishing grid mesh and endpoint errors, after extracting a subsequence all four subarc endpoints converge in the common parameter to a single t*. Uniform collar continuity shows their physical diameters tend to zero. This is the second alternative, regardless of the signs of the large subarc integrals.

## 5. If neither alternative occurs, construct a Liouville regular approximation

Suppose the sample arrays are discretely equicontinuous, in the precise sense that for every epsilon>0 there are delta>0 and n0 such that |S_b^- - S_a^-|<epsilon whenever n>=n0 and t_b-t_a<delta. Also suppose w_n->0. For each grid piece choose the side sigma_i with the smaller oscillation. Form a mixed Jordan curve P_n by following the chosen horizontal arcs in order, using the bridge at an endpoint exactly when the side changes. The disjoint level circles and crosscuts give a rectifiable Jordan curve; the bridge at the period seam is used if necessary. Parametrize by the nominal grid intervals, interpolating monotonically between actual horizontal endpoint parameters and allocating total parameter length tending to zero to used bridges, as in PR110. This gives uniform convergence to gamma, with a monotone nominal parameter projection differing uniformly from the identity by o(1).

For any consecutive block of full horizontal pieces, include all actual bridges at interior switches, but not any endpoint bridges. Its integral differs from the corresponding reference inner-level sample increment by at most eta_n. Indeed for each outer-selected piece use the sector identity to replace its horizontal integral by the inner integral plus the two oriented bridge terms and a signed area error; the bridge terms cancel on consecutive outer pieces, and the remaining internal terms cancel the actual switch-bridge integrals. Only the two endpoint terms, of magnitude <=2*M*ell_n in total, remain in addition to the disjoint sector area budget. This is true for any side pattern and block length.

For an arbitrary subarc of the mixed curve whose nominal projected parameter span is small, discard its at most two partially traversed horizontal pieces and at most four partial or full endpoint bridges. Their total absolute integral is <=2*w_n+4*M*ell_n. The remaining consecutive block of full pieces has integral at most the absolute inner sample increment plus eta_n. If no full piece remains, the discarded-pieces bound suffices. Since the projected span is small and the sample arrays are equicontinuous, the normalized primitives of P_n are uniformly equicontinuous for large n; finitely many early curves are handled by continuity of their individual primitives. The primitives are uniformly bounded on one period by a fixed finite subdivision. Arzela–Ascoli supplies a subsequence converging uniformly to a continuous primitive. The period increments converge as well, so this convergence extends locally uniformly on the real lift. The curves themselves converge uniformly to gamma as noted above.

This is Liouville regularity by the rectifiable approximation formulation (or smooth each individual rectifiable curve with simultaneous primitive and position accuracy and diagonalize). The external Asano–Ike theorem gives an inscribed square, contradicting the assumed square-freeness. Hence at least one of the two alternatives in Sections 3–4 occurs for every admissible grid and every prescribed pair of depth sequences.

## 6. What this does and does not establish

The obstruction now concerns any joint sequence of interior and exterior conformal levels, not two potentially unrelated sequences. The sample alternative additionally forces agreement of the signs and near equality of the increments on matched arcs. The within-piece alternative captures the action that can escape discrete sampling, so one cannot assert sign synchronization in that alternative. The grid may be chosen to suit the prescribed depths but not to force small oscillations without proof. In particular the theorem does not say that either alternative is impossible for Jordan curves, or that it implies any particular spiral model. The next target is to control or exploit the two types of concentration, perhaps by repeated crosscut refinements and the signed area constraint.

Lean additions in SecantNoncollapse.lean verify elementary matching error, sign-transfer and minimum-choice inequalities only. The area-zero reduction, annular topology, Green comparison, mixed approximation and application of external results are paper-level and require independent review. The general Square Peg Conjecture remains unresolved.

## 7. Finite-grid Lean strengthening

The declarations `synchronized_collar_block_budget` and `synchronized_collar_block_matching` formalize the entire finite-block estimate by induction on the number of sectors, using cumulative sample arrays S,T, bridge values J, and a cumulative area budget B. The only geometric input is a per-sector error bounded by the corresponding increment of B. The conclusion involves only the total budget difference and the two endpoint bridge integrals, with no dependence on the number of sectors. `synchronized_collar_block_absolute_transfer` formalizes the resulting same-sign concentration transfer. This is stronger than isolated two-sector algebra; the construction of sectors and derivation of the per-sector geometric hypotheses, the limit argument, and the square-existence theorem remain paper-level. Fresh CI is required for these additional declarations.
