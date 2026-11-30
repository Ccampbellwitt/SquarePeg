# Uniform noncollapse from good-scale windows

## Conditional theorem (paper proof)

Let gamma:R/Z -> R² be a Jordan parametrization. Suppose every positively oriented parameter arc of length at most delta (0<delta<1/2) has diameter at most K times its endpoint chord, where 1<=K<sqrt(2). Put
  C = 6(K+1)/(1-K/sqrt(2)),
  eta = 1/[100K(1+4K)].
Suppose there is a sequence m_n>0 tending to zero such that for every such short arc I with
  m_n/K <= diam gamma(I) <= K(C+4)m_n,
the distance of every point of gamma(I) to its endpoint chord line is at most eta times the endpoint chord length. No flatness is required outside these windows.

Then there is a sequence of simple polygonal interpolants converging uniformly to gamma for which no square has diameter below a fixed rho>0, for all sufficiently large n. In particular gamma inscribes a square by the polygon square theorem and compactness. This is a sufficient criterion, not a claim of novelty or of applicability to all Jordan curves.

## Proof

### 1. Mesh and short-arc selection
Use the quasiuniform spatial mesh construction in flat-bounded-turning-noncollapse.md, at m=m_n. Its construction uses bounded turning and uniform continuity of gamma and its inverse, not flatness. Write h=m/K. Every polygon edge length lies in [h,2m], the uniform interpolation error is at most 3m, and the parameter mesh tends to zero. Select a fixed rho>0 sufficiently small that all polygon configurations of diameter d<rho, for sufficiently small m, lie in a short parameter arc which extends to a short mesh-endpoint arc J of length <=delta. The endpoint chord of J has length L<=d+4m; J contains at least one full edge, so diam gamma(J)>=h. These statements are exactly the short-arc selection from the preceding proof.

### 2. Bounded turning excludes above-window squares
Suppose a polygon square of diameter d<rho has four parameters on the short arc. Label them in increasing parameter order, independent of their geometric order. There is a contiguous block of these four vertices whose endpoints are geometrically adjacent and which contains a diagonally opposite pair: if the first and last vertices are adjacent, take all four; otherwise they are opposite, and the first three have adjacent endpoints and contain an opposite pair. (The second and third are then opposite.) Let I be the original curve arc between those two endpoint parameters. The four original images differ from the polygon vertices by at most r=3m. Consequently
  d-2r <= diam gamma(I) <= K |gamma(b)-gamma(a)| <= K(d/sqrt(2)+2r).
Rearranging yields d<=C m. The argument does not require cyclic square order. In particular for exact squares on the original short arc (r=0) it excludes all positive d.

### 3. Window flatness covers all remaining configurations
Any candidate small square now has d<=C m. Any candidate polygon self-intersection has d=0, also within this bound. The mesh-endpoint containing arc J from step 1 satisfies
  h <= diam gamma(J) <= K L <= K(C+4)m.
Thus precisely the postulated window flatness applies to J, and the polygon segment chain is confined to a strip of halfwidth eta L.

For d<h/2, L<=(1+4K)h, so eta L<=h/(100K). The projection reversal argument of the earlier note applies verbatim: each full edge projects with absolute length at least h/2, and a reversal would produce two original points on consecutive arcs with equal projected coordinate, distance <=2eta L, and an intervening subarc of diameter >=h/4, violating bounded turning. Therefore all projected edges have consistent direction. At d=0 this proves simplicity. At 0<d<h/2 a square cannot span a full intervening edge; it would have to lie on two consecutive edges, excluded by the two-ray lemma.

For h/2<=d<=C m, the full strip width is <=2eta(d+4m)<=2eta(1+8K)d<=d/25, less than the minimum width d/sqrt(2) of a square. Contradiction.

### 4. Limit
For sufficiently large n the interpolants are simple, and no square has diameter <rho. Choose polygon squares by the classical polygon theorem and pass to a convergent subsequence of their parameter tuples; uniform convergence and the fixed lower diameter bound give a nondegenerate square on gamma.

## Significance and limits
This refines the previous all-scale flatness criterion in the regime K<sqrt(2): large relative-to-mesh configurations are excluded by bounded turning alone, and only a selected multiplicative window of original curve diameters needs flatness. The windows may become arbitrarily sparse. We have not proved that any new Jordan curve class outside existing results satisfies these assumptions, nor that such windows exist for every Jordan curve. The tighter bounded-turning restriction is a tradeoff: this is not a strict generalization of the previous criterion for arbitrary K.

The new Lean statements prove the algebraic scale bound from its geometric inequality. The mesh, arc selection, topology, and limiting theorem remain paper-level arguments using previous results; they require independent review and are not a Lean theorem of square existence.
