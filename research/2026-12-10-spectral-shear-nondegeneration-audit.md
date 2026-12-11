# Spectral shear identities and nondegeneration audit

## Exact algebra

For two opposite diagonal vectors u=(x,y), v=(a,b), define H1(X,Y)=(X²-Y²)/2 and H2(X,Y)=XY. Their diagonal-pair differences are independent of the common center and equal to P=(x²-y²)-(a²-b²), Q=2xy-2ab. The exact identity is

P²+Q²=(|u|²-|v|²)²+4 det(u,v)².

For equal diagonal lengths r and angle θ, the response norm is 2r²|sin θ|. For a square of side s, it is s². These algebraic identities are Lean targets; they are not a theorem about differentiability of a Floer spectral invariant.

If a smooth spectral branch has action derivatives equal to the two diagonal-pair differences (with a consistent normalization/sign), this gives the corresponding response norm. If the angle derivative on that same branch is r², the conditional relation is |grad_shear ℓ|=2 sin θ ∂θℓ. The shear directions are instantaneous generators, not necessarily commuting global coordinates. In a flat local model z=log tan(θ/2), the cubic L+k(z+2a)^3 satisfies the corresponding squared PDE but has zero gradient at the origin. This is only a countermodel to a local differential inference, not an actual spectral invariant or an obstruction to every global geometric argument.

## Nondegeneration audit

A square-free Jordan limit forces all approximating squares to shrink by compactness. An upper bound on variation cannot by itself establish nonzero variation at the limiting curve. A nonzero Floer class need not have a representative supported away from the diagonal merely because it is nonzero.

For unordered distinct pairs on a parameter circle, the near-diagonal collar admits a continuous ordering: take the first point of the unique positively oriented shorter arc (length < half the circle). Hence a loop exhibiting endpoint exchange must reach a pair of antipodal parameters. For a fixed embedded Jordan parametrization the distance between such a pair has a positive minimum; on uniformly close approximations it stays positive. This is a topological constraint on a path, not on an inscribed-square generator. It complements, rather than replaces, the existing QuotientMonodromy and HoferFloerLocalization work.

An unqualified small-energy argument cannot exclude a boundary excursion. For 0<r<1, the holomorphic disk functions f_r(z)=log(1/(1-rz))/log(1/(1-r)) satisfy f_r(1)=1 and converge to zero on compact subsets of the disk. By the power series and orthogonality, their Dirichlet integral ∫|f'_r|² dA = π log(1/(1-r²))/log(1/(1-r))² tends to zero. Thus small Dirichlet energy alone does not bound the boundary maximum. This is not a Floer counterexample: the special Lagrangian boundary conditions may supply additional control. A uniform boundary or strip estimate exploiting those conditions, and a justified link from the essential Floer class to endpoint exchange, remain necessary.

## References and status

- Greene–Lobb, Floer homology and square pegs, https://arxiv.org/abs/2404.05179
- Greene–Lobb, Square pegs between two graphs, https://arxiv.org/abs/2407.07798
- Greene–Lobb, Jordan curves inscribe a positive measure of rectangles, https://arxiv.org/abs/2604.17116

No universal nondegeneration, uniform spectral response, or square peg proof is asserted. The Lean module formalizes polynomial identities and scalar implications only. The topology and analytic countermodel above are paper-level arguments.
