# Square Peg Conjecture — Rounds 376–378
## The laminar blow-up of the double spiral and its first polarity defect

**Date:** 2026-10-20. **Status:** A rigorous local blow-up calculation and an exact degeneracy calculation for the ideal limit. The three-point-contact asymptotics are supported by high-precision numerical evaluation and a Taylor-expansion heuristic; the asymptotic formula should be checked independently before citing it as a fully proved theorem. This work does **not** solve the square peg conjecture and does not enumerate four-corner squares.

### 1. Explicit Jordan model

Set

- `r(t)=1/log(e+t)`;
- `q(t)=(r(t)+r(t+2π))/2`;
- `A(t)=r(t) exp(it)` and `B(t)=q(t) exp(it)` for `t≥0`;
- `d(t)=(r(t)-r(t+2π))/2>0`.

At each fixed angle, the radii are ordered `r(t)>q(t)>r(t+2π)` and the adjacent gaps both equal `d(t)`. Consequently, successive radial layers are exactly equally spaced **within one full turn**. The local interior/exterior sectors alternate between these strands. With `g(t)=-r'(t)=1/((e+t)log(e+t)^2)`, mean-value expansion yields

`d(t)=π g(t)[1+O(1/t)] ~ π/[t(log t)^2]`, `d(t)/r(t)~π/[t log t]`, and `d'(t)<0`.

### 2. Rigorous pitch-scale blow-up

Fix an A point `A(t)`. Let `R=r(t)` and `d=d(t)`; use tangent unit vector `i exp(it)` and inward-radial unit vector `-exp(it)`. Normalize both coordinates by `d`. For finite `j` and bounded `u`, set `φ=u d/R`; the corresponding points on the strands are

`z_A(j,u)=r(t+2πj+φ) exp(i(t+φ))`,
`z_B(j,u)=q(t+2πj+φ) exp(i(t+φ))`.

Their normalized coordinates are

`X=radius*sin(φ)/d`, `Y=(R-radius*cos(φ))/d`.

Taylor expansion using regular variation of `r` and its derivatives shows, locally uniformly for `u` in any fixed compact interval and `j` in any fixed finite set,

`(X_A(j,u),Y_A(j,u))→(u,2j)`, and
`(X_B(j,u),Y_B(j,u))→(u,2j+1)`.

This gives local Hausdorff (and parameterized C^1 on a fixed finite collection of strands) convergence to the stack of evenly spaced lines `y∈Z`. At these scales the normalized domain alternates between successive horizontal strips. The `O(1/t)` numerical convergence reported is for the specified bounded windows; it is **not uniform over all j**.

The executable script `square_peg_round376_laminar_blowup.py` produces a table and figure with maximal normalized-coordinate deviations over `|u|≤2` and `-4≤n≤4`.

### 3. Exact degeneration of the ideal completion map

In the ideal line stack, select any two boundary points `a=(x0,m), b=(x1,n)` with integers `m,n`, and let `u=x1-x0`. In tangent/inward coordinates, counterclockwise rotation of `(u,n-m)` is `(-(n-m),u)`. The two completion points have y-coordinates `m+u` and `n+u`, respectively. Using a signed defining function `f(x,y)=sin(πy)` (or its negative, according to which strips are designated interior),

`G(u)=[(-1)^m sin(πu), (-1)^n sin(πu)]`.

Every integer value of u yields an inscribed completion. The image of G is a line in the target plane; at zeros, its differential has rank at most one. Thus no zero-free local degree or parity can be carried directly through the singular limiting model. The higher-order terms of the *actual* spiral matter.

### 4. Radially aligned chords and the curvature–pitch balance

For one adjacent inward-directed chord choose `a=A(t)=R exp(it)` and `b=B(t)=(R-d) exp(it)`. The completed corners are `c=a-id exp(it)`, `v=b-id exp(it)`. Relative to the same-angle polar charts, their radial excesses over their respective boundary strands are

`E_A(t)=sqrt(R²+d²)-r(t-atan(d/R))`,
`E_B(t)=sqrt((R-d)²+d²)-q(t-atan(d/(R-d)))`.

With `g=-r'`, `d~πg`, Taylor expansion gives

`E_A/(d²/R)→1/2-1/π`, `E_B/(d²/R)→1/2-1/π`,

where `1/2-1/π≈0.18169011381620934>0`.

Thus at sufficiently large t both completion points lie slightly **radially outward** from their corresponding sheets. Because the region between `A(t)` and `B(t)` is the *interior* ribbon, their signed interior/exterior statuses differ: `c` is exterior and `v` interior. The adjacent gap from `B(t)` to `A(t+2π)` is exterior, reversing the classifications of its analogous two completion points. Such an alternating status is a local geometric fact, not an automatically paired winding contribution.

The mpmath script `square_peg_round377_radial_chords.py` validates the excess with 72-digit arithmetic and records normalized ratios. The numerical sign checks **are not certified interval bounds**; the asserted eventual sign also follows from the positive asymptotic limit above when its Taylor estimates are supplied.

### 5. A *three-point* contact and the surviving fourth-corner polarity

Vary `b=B(t+epsilon)` while holding `a=A(t)`. The square completion has corners `c=a+J(b-a)` and `v=b+J(b-a)`. Define

`F_c(t,epsilon)=|c|-r(t+arg(c)-t)`,
`F_v(t,epsilon)=|v|-q(t+arg(v)-t)`.

Numerically solving **only** `F_c=0` produces a three-point boundary contact, not a four-vertex square search. We observed a locally unique positive solution epsilon at each tested t, approximately

`epsilon ≈ (1/2-1/π)(d/r)^2`.

The fourth completed corner consistently has `F_v>0`, meaning it lies outward of the B sheet, hence inside the ribbon between A and B. The data show striking agreement with the first-order prediction

`F_v ≈ -d'(t)*d(t)/r(t)>0`.

In fact, the ratio `F_v / [-d'(t)d(t)/r(t)]` approaches 1 numerically. The geometric interpretation is straightforward: the chord is completed at a slightly earlier angle, where the adjacent radial gap is larger because d'(t)<0. The difference in local widths leaves the uncontacted corner on the ribbon's interior side. A proof **uniform over an entire scale window**, including all triangle contact branches, is not yet in hand. No claim is made that every contact has this polarity.

` square_peg_round378_triangle_contact.py` generates the high-precision three-point-contact CSV.

### 6. Research consequence and open proof obligation

The three regimes of the double spiral are:
- Below pitch: single locally smooth strand, β-flatness→0.
- At pitch: infinite periodic line stack, with a degenerate square-completion map.
- Well above pitch but well below radius: nearly disk-filling stack, β-flatness→1.

The pitch-scale limit has **too many exact square completions**, not too few. Therefore tangent-cone/line-stack topology cannot alone force even winding or parity cancellation. The relevant next task is a quantitative transverse unfolding of the degenerate line-stack map, using the variation of the interstrand gap, and a boundary accounting that covers more than one adjacent pair at a time. To address arbitrary Jordan curves one would additionally need a principle that does not assume slow pitch variation or equispaced strands.

### References

- Cole Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths* (2023), https://arxiv.org/abs/2301.01340. Odd bad-wrapping number applies under the **square-free assumption**.
- Xiangfei Li and Yichen Pan, *Rectangular Pegs on Jordan Curves of Finite p-Variation* (September 2026), https://arxiv.org/abs/2609.04918. Finite p-variation p<2, not unrestricted Jordan curves.