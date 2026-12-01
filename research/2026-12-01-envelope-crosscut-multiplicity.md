# Separating crosscuts, winding multiplicity and intrinsic distance

Status: conditional paper-level deductions and scalar Lean lemmas. This is not a proof of the general square peg conjecture. Novelty has not been established.

## 1. Setup and published input

Use the boundary-anchored path from the proof of Theorem 1 of Cole Hugelmeyer, *Inscribed squares and relation avoiding paths*, arXiv:2301.01340v1, https://arxiv.org/html/2301.01340v1 (Section 2, particularly the paragraph after Lemma 1). The actual square-envelope definition has exterior first vertices; we use the intermediate anchored construction in the proof. See PR 139 and research/2026-12-01-envelope-local-winding-detours.md for hypotheses and conserved complementary arc indices.

At one admissible configuration normalize a=(0,0), b=(L,0), c=(0,L), d=(L,L), L>0. The first two points are on the Jordan boundary, the other two strictly interior. Let k_c,k_d be the winding integers of the forward boundary arc closed by the reverse base chord, and m=|k_d-k_c|. The results below apply at any such configuration; for an essential anchored path the indices are constant.

## 2. Separating crosscut multiplicity

Each component of the intersection of the open Jordan domain with the horizontal line y=0 is an open bounded interval whose endpoints belong to the boundary. Its closure is a crosscut. By the Jordan crosscut theorem it separates the domain into two components bounded by the crosscut and the complementary boundary arcs. Since a and b are boundary points, every interval lies entirely in the base or in an exterior ray.

Choose a polygonal path inside the domain from c to d, transverse to the line with no vertex on it. Such a path exists by open connectedness and small perturbations of a finite polygonal path. It crosses finitely many intervals. For an individual crosscut the signed crossing sum is 0 if the endpoints of the path are in the same component, and +/-1 otherwise: at each transverse crossing the path switches sides, with opposite signs on successive crossings of that crosscut. The local upper/lower sides correspond consistently to the two components along the open crosscut. The signed sum over the base intervals equals k_d-k_c up to a common orientation sign by the winding jump across the closing chord, because the path avoids the boundary arc. Even if the chord meets the arc elsewhere, every crossing is interior and locally intersects only the chord. Therefore at least m distinct separating crosscuts occur within the base. The sum across the entire line is zero since c,d are both above it. The exterior intervals likewise contain at least m separating crosscuts. This argument does not require a finite number of all line intersections.

The disjoint base intervals have total length at most L. Choosing m of them gives at least one length ell<=L/m when m>0. For any fixed L>0 the number of separating base intervals is finite by the compactness bound below, even if other intervals are infinite in number. We do not assume continuous selection of individual crosscuts along an envelope.

## 3. Crosscut shadow

Let the endpoints of a separating base crosscut be (x0,0),(x1,0), ell=x1-x0>0, 0<=x0<x1<=L. Each complementary boundary arc together with the crosscut bounds one component, containing exactly one of c,d. Choose the shorter parameter arc I. Its closed hull contains that completed vertex strictly in its interior because the component is open and contained in the hull of its boundary. The chord is already in the arc hull. The distance of the vertex from the farther crosscut endpoint is at least sqrt(L²+ell²). The diameter of the convex hull equals the diameter of the arc; strict interior containment increases the distance in that direction. Thus diam(I)>sqrt(L²+ell²). The triangle with base ell and height L is strictly contained in the hull (there is positive extra area at the interior vertex), so area(conv I)>ell*L/2.

Consequently T(I)>sqrt(1+(L/ell)²) and area(conv I)/ell²>L/(2ell). For a local turning bound T(I)<=K, this implies K²>1+(L/ell)². With a short member ell<=L/m we get m²<K²-1. If K<=sqrt(2), m>0 is impossible. For arbitrary finite K>1 a separating crosscut must have ell/L>1/sqrt(K²-1). Along a collapsing tail, the shorter parameter arcs indeed shrink uniformly by continuity of the inverse boundary parametrization. For a single large configuration the local bound is only applicable if the arc is within its stated scale range.

If a parametrization satisfies c0*gap^beta<=chord and diam(I)<=C*gap^alpha at short gaps (e.g. a two-sided Holder estimate in circular parameter distance), then ell>c0*(L/C)^(beta/alpha).

Define mu_Gamma(L) as the minimum endpoint chord length among shorter parameter arcs of diameter >= L. Whenever the collection is nonempty it is compact: represent arcs by starting parameter and oriented length in [0,pi], allowing either direction by reversal. Diameter is continuous by uniform continuity. Chord zero would imply gap zero by injectivity and diameter zero. Hence mu_Gamma(L)>0 for L>0. Every separating base crosscut has ell>=mu_Gamma(L); the disjoint-length budget therefore yields m*mu_Gamma(L)<=L. This is curve-dependent and does not bound the limiting ratio mu_Gamma(L)/L away from zero.

## 4. Integer-weighted quasihyperbolic bound

Let k_Omega be the infimum over rectifiable interior paths of integral ds/dist(z,Gamma). For m>0 consider the transverse polygonal path used above. Label its line crossings B (base) or E (exterior). Signs alternate since both endpoints are above the line. Each maximal consecutive run of a single label carries at most one unit of signed sum in absolute value. Thus at least m B-runs and m E-runs are necessary, giving at least 2m-1 switches.

A switch between B and a left exterior crossing costs at least pi in quasihyperbolic length: relative to boundary vertex a its endpoints lie on opposite real rays, and ds/dist(z,Gamma)>=ds/|z-a|>=|d arg(z-a)|. For a right exterior crossing use b. This also works when the exterior crossing comes first. The intervals between consecutive crossings are disjoint in path time, so there is no double counting. The initial leg from c costs at least pi/2 using a, and the final leg to d costs at least pi/2 using b, regardless of the first/last label. Therefore k_Omega(c,d)>=2*pi*m. For m=0 the bound is automatic.

For a general rectifiable interior path, its compact image has positive boundary clearance. Inscribed polygonal approximations can be taken uniformly close, with weighted lengths at most the original weighted length plus a vanishing error: the weight 1/dist is uniformly continuous on a fixed compact neighborhood of the image, and polygonal chord lengths are bounded by corresponding arc lengths. Perturb polygon vertices slightly to achieve transversality while preserving the limit upper bound. This extends the lower bound to the infimum. The winding-crossing identification and this approximation argument are paper-level, not Lean-verified.

For curvature -1 hyperbolic distance in a simply connected proper planar domain, Koebe's quarter theorem gives density >=1/(2 dist(z,Gamma)). Thus d_hyp(c,d)>=pi*m and pseudohyperbolic separation of Riemann-map preimages is >=tanh(pi*m/2). For m=1 the exact threshold is tanh(pi/2), approximately 0.91715. Finding even one configuration on an essential anchored path below this threshold would force equal indices throughout; existence of such a configuration is open.

Every path must also cross an exterior ray. For x<0, the distances from c,d to (x,0) are at least L and sqrt(2)L respectively, reversed for x>L. Hence intrinsic Euclidean length >=(1+sqrt(2))*L and path diameter >=sqrt(2)*L. These bounds do not require the crosscut to be broad.

## 5. Corrected narrow-crosscut bound

An earlier conversational derivation added pi/2 angular costs about the *offset* crosscut endpoints (x0,0),(x1,0). Those angles are not necessarily pi/2, so the proposed combined square-root expression with pi² is not established by that proof. Retain the following rigorous radial estimate instead. Any interior path crosses the separating interval at some x in (x0,x1). The first leg has quasihyperbolic length at least log(L/(x-x0)), by radial logarithmic change about (x0,0), since the initial distance is at least L. The last leg similarly costs at least log(L/(x1-x)). The product (x-x0)(x1-x)<=ell²/4 gives k_Omega>=2*log(2L/ell). These costs can be combined by taking the maximum with 2*pi*m, not by adding them or taking their Euclidean norm without further proof. Thus narrow relative crosscuts still force diverging normalized distance. In particular ell<=L/m gives the valid bound 2*log(2m) as well. Use exact thresholds, not rounded figures, in mathematical statements.

## 6. Remaining obligations

These results yield a dichotomy between persistent interior detours for broad crosscuts and unbounded short-arc distortion for narrow crosscuts in the unequal-index case. Finite conformal energy alone does not exclude either. No global continuous selection or elimination of crosscuts is established; the number can vary while signed separation remains constant. The local spiral example discussed previously has not been independently audited and is not used. Common winding also remains an independent obstruction. The general square peg conjecture remains open.

Lean covers finite signed-count, length-packing, shadow, turning, crossing-run, angular, logarithmic and metric-comparison inequalities only. The crosscut theorem, winding interpretation, geometric shadow, weighted path integrals, Koebe comparison and general Jordan topology remain paper-level. Compilation and axiom audit must pass CI before merge.
