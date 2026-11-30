# Accumulation index obstruction and a finite-scale criterion

## Status

Paper-level arguments using the ordinary local mod-2 degree axioms (excision, finite additivity, homotopy invariance and zero-free normalization). These are not a proof of the arbitrary Jordan curve conjecture.

## 1. Finite localization

Let a continuous rank-n real vector bundle section over an n-dimensional manifold have compact zero set K. Suppose K is covered by pairwise disjoint open sets U_i, each with a defined zero local mod-2 index. Compactness gives a finite subcover. Since the regions are disjoint, every other U_i misses K. Excision and finite additivity imply total index zero. No countable additivity of degree is required.

If the cover misses the accumulation set, the conclusion fails even in one dimension. On (-1,1), put F(x)=x for x<=0 and F(x)=x sin^2(pi/x) for x>0. Continuity at zero follows from |F(x)|<=|x|. Each positive zero 1/n for n>=2 is isolated, with positive signs on both sides, hence local degree zero. Nevertheless, for any r in (0,1) not equal to 1/n, F(-r)<0<F(r), so the degree on (-r,r) is one. The accumulation tail carries an odd index. Individual zero indices do not determine the index of their accumulation set.

There is a second obstruction when the accumulation set is removed entirely: on (0,1), F_n(x)=x-1/n (n>=2) has degree one, but F_n converges uniformly to F(x)=x with no zeros in (0,1). Compactness in the ambient closure is insufficient. These are abstract counterexamples, not counterexamples to the square peg conjecture.

## 2. Scale cutoff decomposition

Let gamma be a continuous Jordan curve parameterized on the circle. Let X be the quotient of cyclically ordered distinct quadruples by cyclic relabeling. Let F_gamma denote the rank-four square-defect section with midpoint, diagonal-length difference and diagonal dot product components. Define scale d to be the minimum circular distance of any pair of parameter values. This function is continuous and invariant under cyclic relabeling. For delta>0, K_delta={d>=delta} is compact in X. Its boundary is contained in d=delta. For any sufficiently small delta with no square zeros on d=delta, define the outer mod-2 index I_gamma(delta) on {d>delta}.

For delta'<delta with no zeros on either cutoff, excision gives
 I_gamma(delta') = I_gamma(delta) + I_gamma(delta'<d<delta) (mod 2).
For simple polygon approximants gamma_n converging uniformly to gamma, suppose their total index is one (polygon parity). At every fixed cutoff delta with F_gamma nonzero on d=delta, the outer indices for all sufficiently large n agree with I_gamma(delta): the cutoff level is compact and the sections converge uniformly there, so straight-line interpolation is boundary-zero-free. The same argument applies on a fixed annulus.

Thus a single fixed cutoff delta with odd outer index suffices for a nondegenerate square on gamma. If gamma has no squares, every fixed outer index is zero; each sufficiently fine approximant then carries the entire odd index in d<delta. Even cancellation of each fixed annulus cannot rule out this escape.

## 3. A sufficient criterion and its exact gap

Suppose there exist a fixed positive delta and an infinite subsequence of simple polygon approximants gamma_n, with zero-free cutoff d=delta, such that the small-scale zero region d<delta has total local index zero for those approximants. Then the outer region has index one by additivity. Each approximant has a square with pairwise parameter separations >=delta. Compactness of the parameter tuples and uniform convergence imply a limiting square on gamma. Injectivity makes its vertices distinct. No uniform side-size bound across all Jordan curves is needed; the parameter cutoff is family-dependent.

To extend finite-cusp cancellation, a concrete sufficient condition is a finite disjoint cover of the small-scale zero set of each approximant by zero-index regions, including a region containing any accumulation tail. The number of regions may grow with n; the crucial requirement is that delta be independent of n along the subsequence. Merely proving cancellation for each named cusp and each fixed annulus is insufficient.

## 4. Next genuinely open target

Find geometric hypotheses, weaker than existing rectifiability/variation criteria, ensuring that the aggregate tail index vanishes uniformly at one positive cutoff for a suitable approximating sequence. A boundary homotopy to a zero-free section on the tail, or a certified cancellation of all tail zeros including the accumulation configurations, would suffice.

The finite-scale transport identity above also provides a falsification test: any proposed infinite-cusp proof that only cancels each annulus individually leaves an unspecified integration constant, the tail index. The examples in section 1 show this constant can be odd in abstract degree theory. No assertion is made that such an odd tail is realizable by the defect map of a square-free Jordan curve.

## 5. Lean scope

The supporting Lean declarations are elementary finite localization and mod-2 recurrence statements. They are not a formalization of degree, the square configuration quotient, polygon parity, or the tail vanishing criterion.
