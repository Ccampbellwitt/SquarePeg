# Normalized square detector coercivity

## Quantitative near-square theorem (paper proof)

For four planar points P,Q,R,S of diameter d>0, let A=R-P, B=S-Q, M=P+R-Q-S, E=|A|²-|B|² and O=A dot B. Suppose |M|<=eps*d, |E|<=eps*d², |O|<=eps*d² with 0<=eps<=1/8. Then there is an exact square P,Q',R,S' with the given opposite vertices P,R, and with |Q'-Q|, |S'-S|<=3 eps*d. The cyclic ordering here refers to the listed vertices in the plane, not an assertion that Q',S' lie on the Jordan curve.

Proof: rescale d=1. Opposite-pair centers differ by M/2; all six pair distances are <=max(|A|,|B|)+|M|/2, by the triangle inequality for cross pairs. Thus max(|A|,|B|)>=1-eps/2. Since ||A|²-|B|²|<=eps, both lengths are >=1/2 (indeed larger). Write J for the counterclockwise quarter turn. The exact algebraic factorization is
 |B-JA|² |B+JA|² = E²+4O² <=5eps².
The two squared factors sum to 2(|A|²+|B|²), so the larger is >=1/4. The smaller is <=20eps². Choose sigma=+1 or -1 for the smaller factor, and set C=(P+R)/2, Q'=C-sigma*JA/2, S'=C+sigma*JA/2. This is a nondegenerate square with given diagonal A. Since Q=(Q+S)/2-B/2 and S=(Q+S)/2+B/2, each displacement is <=(|M|+sqrt(20)eps)/2<=3eps. Restore d.

## Uniform partial-collision exclusion

If eps<=1/32, then each pair of distinct labels of the original configuration is separated by more than d/8. Indeed each pair of exact square vertices is at least |A|/sqrt(2)>=d/(2sqrt(2)) apart, and the change in any pair distance is at most 6eps*d. Since 1/(2sqrt(2))-6/32>1/8, the conclusion follows.

This excludes near-zeros close to partial collision in the *normalized spatial shape*, uniformly over every scale. It does not exclude a partial parameter collision at a vanishing span unless the normalized curve parametrizations have suitable uniform modulus of continuity. In particular injectivity of a fixed Jordan curve only supplies an absolute inverse modulus, not a relative one.

## Implications and limitation

The normalized detector of a square-free curve may still approach zero at arbitrarily small spans. The estimate implies that such sequences have spatial normalized configurations approaching genuine squares. Passing to a subsequence of the four normalized points proves this without regularity, but it does not give a limit curve or an actual nondegenerate square on the original curve.

A sufficient noncollapse condition is that all spatial blow-up limits of the relevant approximating curves at the relevant scales exclude unit-diameter square configurations. To apply it one must justify the convergence of the normalized vertex sets and square exclusion of every limiting model; no such universal classification is established. Alternatively, to control the small-scale index one must exploit the topology of the approximate-square locus rather than rule out every small square, which is impossible for some families.

The Lean additions in QuantitativeStability.lean formalize the diagonal product identity, relative length lower bound, and squared rotation error bound. The Euclidean diameter argument, square reconstruction, and uniform partial-collision corollary are paper-level only. No tail index theorem or general square-peg proof is claimed.
