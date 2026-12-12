# C4c — exact squares from corrugated radial returns

The sinusoidal example at the end of [adaptive grid §5](2026-12-12-adaptive-grid.md) defeats a counting argument. Here we show that the example itself contains exact squares for all sufficiently many turns. We address a wider class of high-return passages through a local second-order test. The method is related to the [opposite-pair harmonic argument](quarter-symmetric-offcenter-degree.md). It does not assume a limiting rate, angular monotonicity or differentiability of the genuine passages. The geometric results below are paper-level. Extraction of such a limiting family from arbitrary high returns remains open.

## 1. The local test

Work in normalized complex coordinates, permitting a common similarity for all passages at each stage n. Let g be a real C² function on a polar sector. Suppose there is a chart

    z = z(s,t) = r(s,t) exp(i t),     g(z(s,t)) = s,

for s in an open interval I and t in [α,β] of length strictly between 0 and 2π. Assume the chart is C², has positive radius and nonzero radial derivative of g, and (g,arg) distinguishes points in the chart. Use the continuous argument in [α,β]. Suppose for each fixed s in I one has genuine continuous passages in this chart for all sufficiently large n, from angle α to β, with sup |g−s| tending to zero. For a finite collection of levels the passages must be available simultaneously on the same curve at each such n. The assumption only needs to hold on a dense subset of I, as shown below.

Write g_z = (g_x − i g_y)/2 using Cartesian coordinates, and

    Q(s,t) = g_zz(z(s,t)) / g_z(z(s,t))².

If Q(s₀,t) takes different values at two interior angles t₀ < t₁ for some s₀ in I, then for every sufficiently large n there is an exact nondegenerate square on the genuine passages. Its normalized side has a positive lower bound independent of n.

### Proof by eight simultaneous face signs

For labels j = 0,1,2,3 take the square vertices Z_j = z + i^j v. On real four-vectors y use the invertible linear change

    M = (y₀+y₁+y₂+y₃)/4,    A = (y₀−y₂)/2,
    B = (y₁−y₃)/2,          H = (y₀−y₁+y₂−y₃)/4.

For y_j = g(Z_j), Taylor expansion at z gives

    M = s + O(|v|²),
    A − i B = 2 g_z v + o(|v|²),
    H = Re(g_zz v²) + o(|v|²).

Indeed the linear term for displacement u is 2 Re(g_z u), and the quadratic terms are Re(g_zz u²) + g_{z bar z}|u|². The isotropic term cancels in H. The expansions are uniform on compact interior subcharts.

Choose a unit complex number w₀ so that Re(Q(s₀,t) w₀²)/4 takes distinct values at the two angles. Let h be strictly between these real numbers. Take a small closed interval about s₀ and a small closed rectangle of complex w about w₀, avoiding 0. By continuity, on the two t faces the quantities Re(Q(s,t) w²)/4 − h have strict opposite signs uniformly throughout this product. Set

    v = d w / (2 g_z(z(s,t)))

for a small fixed d > 0. All four vertices stay in the chart interior for t between t₀ and t₁, by compactness and the local coordinate property. The target four-vector of levels ℓ has coordinates

    (M*,A*,B*,H*) = (s₀, d Re(w₀), −d Im(w₀), d² h).

Its four entries lie inside I for sufficiently small d. Subtract the targets from the coordinates of y. The M residual has strict opposite signs at the s faces. The A and B residuals have strict opposite signs at the real and imaginary w faces respectively, since the leading complex coordinate is d w. Finally H − H* is d² times the signed quantity on the t faces plus o(d²). Fix d small enough to preserve all these strict signs. The normalized side √2 |v| is bounded below by compactness.

All margins are now fixed. Perturb the four entries of ℓ independently to available nearby levels if needed. Use four independent parameters on their genuine passages P_j. Replacing the fixed targets by the coordinates of (g(P_j)) preserves the four signs for large n by uniform approximation. Add four equations arg(P_j) − arg(Z_j) = 0. They have strict opposite signs on their respective passage endpoint faces. Poincaré–Miranda on this eight-dimensional box gives a common zero. Invertibility of the linear change gives equality of all four g values with their corresponding targets on the passages. Together with the argument equations and injectivity of chart coordinates, this gives Z_j = P_j. This proves the claim on genuine points. The proof only uses one passage per chosen level, and a passage can be reused with independent parameters.

## 2. Every nonconstant additive angular profile

Let g(r exp(i t)) = r² − f(t) for a real C² function f nonconstant on (α,β), with s + f(t) positive on the chart. Direct polar differentiation gives

    g_z = exp(−i t) (2r² + i f′)/(2r),
    g_zz = exp(−2i t) (f″ − 2i f′)/(4r²),
    Q(s,t) = (f″(t) − 2i f′(t)) / (2s + 2f(t) + i f′(t))².

Choose two interior angles where f′ is nonzero and f takes different values, possible on a small interval about a point with nonzero derivative. The two displayed rational functions of s cannot agree throughout I. Their numerators are nonzero and the double poles have different real parts. Equivalently cross-multiplication would give a polynomial identity contradicted at either pole. Thus some s₀ satisfies §1. This excludes every such limiting family of returns on a hypothetical square-free curve, even in a sector far shorter than one turn.

For the explicit adaptive example divide physical coordinates by √b, take α and β strictly between 0 and 2π with sin nonconstant there, f(t) = sin(t)/8 and I = (5/4,5/4 + 1/16). At angles θ = 2πk + t the normalized squared radius is

    5/4 + f(t) + k/(16m) + t/(32πm).

For each fixed s in I choose k nearest to 16m(s−5/4). Eventually 0 ≤ k ≤ m−1, and the corresponding genuine sector passage has sup |g−s| tending to zero. It stays in the chart for all sufficiently large m. The theorem gives an exact square of side at least a fixed positive multiple of √b. The model is therefore an obstruction only to a purely topological counting inference.

## 3. Independent centered Jacobian check

For g = r² − a sin(t), sample g on a square of center (x,y), circumradius R and orientation t. At (x,y,R) = (0,0,1), put c = cos(t), d = sin(t). In variable order (x,y,R,t) the four rows are

    [2u + a u v, 2v − a u², 2, −a u],
    (u,v) = (c,d), (−d,c), (−c,−d), (d,−c).

The determinant is −32 a² c d (c²+d²), nonzero for a ≠ 0 and t = π/4. This checks the local rank phenomenon independently. A centered square need not have all four sampled levels inside a prescribed interval, which is why §§1–2 use small off-center squares in a chart.

## 4. Remaining issue

The adaptive estimate can force many radial crossings without any control on the limiting transverse shapes or on gaps between turns. A single densely visited arc is insufficient for the open interval of levels in §1. Even a smooth field with Q constant along its levels evades this second-order test. C4 still requires genuine extraction or a contradiction for these remaining regimes.

## 5. Closed regular levels at C² regularity

Suppose the level chart instead runs around a full annulus of closed polar graphs, C² across the seam, and the genuine approximation hypothesis holds on every compact interior angular subchart. On a square-free curve, §1 forces Q to be constant around each level by applying it to subcharts and using continuity. Write p = g_z ≠ 0, let F(s) denote this common value and put

    L = g_{z bar z} / |p|².

Here L is real and F continuous. A nonvanishing tangent field on each level is dz/dτ = i/p, since dg/dτ = 2 Re(p i/p) = 0. The field traverses the closed regular level in finite positive time by compactness and nonvanishing speed. Along it,

    d log|p|/dτ = Re((g_zz i/p − g_{z bar z} i/conj(p))/p)
                = Re(i(F−L)) = −Im F.

This is constant on that level and its integral around the level vanishes. Thus F is real everywhere. Choose a real increasing function h with h′ = exp(−∫ F) and put u = h(g). Then u_zz = (h″ + F h′) p² = 0. In real coordinates u_xy = 0 and u_xx = u_yy. On a small rectangle, u is therefore a sum of one-variable functions whose second derivatives agree identically and hence are constant. It follows that

    u = a |z|² + b x + c y + d

with real constants, the same throughout the connected annulus by agreement on open overlaps. A regular closed level excludes a linear function. Completing the square shows that **all levels must be concentric circles**, possibly about a center different from the original polar center. Conversely, a monotone regular reparametrization of squared radius about a fixed center has Q constant along each level. This classifies failure of the second-order test for these closed levels, without asserting square-freeness in this exceptional case.

## 6. Local failure on an open C⁴ chart

There is also a classification when the chart need not close, at higher regularity. Assume g and the chart are C⁴ and Q = F(g) everywhere there. The chart has connected levels and F is C². If F is real, the preceding reparametrization gives either parallel lines or concentric circles restricted to the chart.

For the complex case retain p,L from §5. Differentiate p_z = F p² in the conjugate variable and p_{bar z} = L p conj(p) in z. Equality of mixed derivatives, after division by p² conj(p), gives

    L_z / p = F′ + F L − L² =: P.

Taking a conjugate derivative of L_z = p P and using the reality of L yields

    L_{z bar z}/|p|² = L P + F″ + F′ L + (F−2L) conj(P).

The left side is real. Equating imaginary parts gives, with b = Im F,

    0 = Im(F″ + F conj(F′)) + 4 b′ L + 2 b L².

At each level where b ≠ 0 there are at most two possible real values of L. By continuity on the connected level, L is constant there. On any interval of such levels write L = l(g), with l C² by restriction to a chart transversal. Thus P = l′ is real and b′ + l b = 0. In fact if b is nonzero anywhere, it is nonzero on the whole open level interval. At an interior endpoint of a nonzero component, l remains bounded by continuity of L on a fixed local transversal. Integration of the scalar equation then gives a nonzero limiting value of b, excluding that endpoint.

Now choose h′ = exp(−∫ l) and u = h(g). Then u_{z bar z} = 0, and

    u_zz / u_z² = (F−l)/h′ =: C

is a complex constant, since l′ = F′ + F l − l². Its imaginary part is nonzero. Consequently u_z is holomorphic and nowhere zero, and (1/u_z)_z = −C. On the connected chart this gives u_z = −1/(C(z−z₀)) for a fixed point z₀ outside the chart. Locally,

    u = 2 Re(−log(z−z₀)/C) + constant.

Thus the exceptional levels in this case are pieces of a logarithmic spiral family or radial rays about one point, by separating log modulus and argument. The logarithm is used only on local branches. The classification restricts possible smooth limits of genuine returns. It does not prove that the crossing counts yield any smooth family of levels.
