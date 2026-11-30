# Packing, p-variation, and the genuine frontier beyond bounded turning

## 1. Uniform bounded turning is already within the finite-p-variation class

Assume a Jordan parametrization has a uniform diameter-to-chord bound K on all parameter arcs of length <=delta, delta>0. For a pair of endpoints with shorter circular parameter distance <=delta, the smaller-diameter arc has diameter at most K times the chord. For the remaining pairs, compactness and injectivity bound their chord length away from zero, whereas the total curve diameter is finite. Hence the image satisfies the global Ahlfors bounded-turning condition with some finite constant, and is a planar quasicircle.

Ahlfors' characterization and the fact that planar quasicircles have Assouad dimension strictly below 2 are classical; see Herron and Meyer, Quasicircles and Bounded Turning Circles Modulo Bi-Lipschitz Maps, Rev. Mat. Iberoam. 28 (2012), 603–630, https://arxiv.org/abs/1006.2929 (introduction). Thus their upper box dimension is also strictly below 2.

The elementary packing-to-variation lemma below shows finite p-variation for some 1<=p<2, with no special scale windows needed. Li and Pan's September 2026 preprint, Rectangular Pegs on Jordan Curves of Finite p-Variation, https://arxiv.org/abs/2609.04918, establishes ordinary rectangle/square existence for that class. This is an application of an external preprint result, not a new proof of its theorem or an assertion about cyclic vertex order. The previous PRs 73–74 remain independent elementary noncollapse arguments, but no novelty claim for ordinary square existence in their class is warranted.

## 2. Packing-to-variation lemma with scale-dependent turning

Rescale the image to diameter at most 1. Suppose its packing number P(u), the maximal number of pairwise u-separated image points, satisfies P(u)<=A*u^(-s) for sufficiently small u>0. Suppose for every parameter arc I of length <=delta,
  |gamma(b)-gamma(a)| >= c*(diam gamma(I))^beta,
where c>0, beta>=1. Then for every p>=1 with p>beta*s, gamma has finite p-variation. In particular if beta*s<2 it falls under the Li–Pan theorem. beta=1 is the bounded-turning case; beta>1 allows a scale-dependent loss of the linear turning inequality.

Proof: choose a fixed finite subdivision of [0,1] into pieces of parameter length <=delta. For any finite ordered partition, at most the number of internal subdivision cuts of its increments cross one of those cuts strictly; their total p-energy is bounded by that number, since the image diameter is <=1. Assign every remaining increment to a subdivision piece containing it. For increments within one piece with chord >=r, take their starting points. For any two such increments in increasing order, the arc between their starts contains the entire first increment and has length <=delta. Its diameter is therefore >=r. Their starts are separated by >=c*r^beta. Consequently there are at most P(c*r^beta) such increments in each piece. Summing over the fixed pieces gives a bound N(r)<=C*r^(-beta*s), with C independent of the partition (enlarge C for finitely many large scales and the crossing increments).

Group positive increments into dyadic chord bands (2^(-k-1),2^(-k)] for k>=0. Their p-energy is bounded by
  N(2^(-k-1))*2^(-kp) <= C*2^(beta*s)*2^(-k(p-beta*s)).
Summation gives a uniform bound C*2^(beta*s)/(1-2^(-(p-beta*s))). Taking the supremum over all partitions proves finite p-variation.

More generally one can replace c*r^beta by any positive lower separation profile omega(r) for endpoints of short arcs of diameter >=r. Then the sufficient condition is convergence of sum_k 2^(-kp) P(omega(2^(-k-1))). This version allows irregular scale dependence without a power law. The estimates are upper bounds, not a converse based on failure of the estimates.

## 3. Exact partition count frontier

Let N(r) be the supremum over finite ordered partitions of the number of increments of chord length >=r. Uniform continuity implies N(r)<infinity at each fixed r>0 (each such increment requires a positive minimum parameter length). If V_p is the p-variation supremum, then N(r)*r^p<=V_p. Conversely the dyadic band estimate proves V_p<infinity whenever N(r)=O(r^(-q)) for some q<p. Thus the critical p-variation exponent equals limsup_(r->0) log N(r)/log(1/r), with the usual infimum over positive exponents; the endpoint may or may not be finite. For a nonconstant continuous path the exponent is >=1 (choose successive crossings of equally spaced levels of a nonconstant coordinate). The ordinary finite-p-variation existence route therefore cannot settle a curve with critical exponent >=2. This is a rigorous reformulation of the remaining geometric regime, not a proof that such a curve is square-free.

## 4. Persistent nonflatness alone cannot force a local square

Take the graph y=k|x| on a neighborhood of zero, 0<k<1. For any endpoints on different branches, the outward unit ray vectors have nonpositive dot product, so the distance between points on the two branches is monotonically increasing in each outward radius. The subarc diameter equals the endpoint chord. For same-branch endpoints it is a straight segment. Thus this local arc has turning constant 1.

Yet on every symmetric interval [-a,a] the relative strip halfwidth is k/2, since the chord is horizontal at height ka and the apex is at zero. This violates any smaller uniform flatness threshold at arbitrarily small scales. No square lies in the graph: any three of its vertices would include two perpendicular chords, whereas the graph's Lipschitz bound k<1 puts all chords in a horizontal double cone of half-angle arctan(k)<pi/4. The local example can be included in a simple polygon. It is not a counterexample to global square existence, but disproves a proposed implication from persistent local nonflatness alone to a local square.

## 5. Research decisions

Do not treat uniform bounded turning, sparse flatness windows under uniform bounded turning, or finite total curvature as a novel ordinary existence target. A more general argument must address curves not covered by the recent finite-p-variation results (and also compare the Liouville-regular criteria in Asano–Ike's subsequent work). A critical exponent >=2 can arise through packing growth, extreme repeated visits, or both; these estimates do not classify all such curves. The next independent direction is to use scale-dependent separation/visit counts to localize the failure of compactness, then connect that failure to the square-specific normalized detector and mod-2 tail index, without assuming a summable variation budget.

The supporting Lean lemmas formalize finite band energy, geometric summability and monotonicity of distances in an obtuse corner. The quasicircle results, packing estimates on curves, and application of the external rectangular-peg theorem are paper-level only. No claim of a general Square Peg proof.
