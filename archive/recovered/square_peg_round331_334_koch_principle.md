# Square Peg Research — Rounds 331–334: A fixed-scale geometric certificate for the infinite Koch snowflake

Date: 2026-10-19. The general square-peg conjecture remains open. This file gives a computer-assisted special-case deduction from Cole Hugelmeyer's 2023 odd-wrapping lemma, rather than a new proof of the full conjecture. **No squares are located or counted.**

## 1. Construction and statement

Begin with the positively oriented triangle with corners
\((0,0),(1,0),(1/2,\sqrt 3/2)\). Replace every positively oriented edge by four thirds-scale edges with a 60-degree outward bump, respecting the same normalized boundary parameter. Denote the resulting polygon after \(n\) rounds by \(P_n(t)\), \(t\in \mathbb R/\mathbb Z\), and the uniform limit by \(K(t)\), the classical Koch snowflake Jordan boundary. The regions enclosed by \(P_n\) are nested and contained in the region enclosed by \(K\).

For any oriented boundary \(\gamma\), separation \(\delta\), and quarter-turn \(J(x,y)=(-y,x)\), write

\[
 a_\gamma(t)=\gamma(t),\quad b_\gamma(t)=\gamma(t+\delta),\quad
 c_\gamma(t)=a_\gamma(t)+J(b_\gamma(t)-a_\gamma(t)),\quad
 d_\gamma(t)=b_\gamma(t)+J(b_\gamma(t)-a_\gamma(t)).
\]

**Certified result, for \(\delta=1/8\):** For every \(t\), **both** \(c_K(t)\) and \(d_K(t)\) lie in the interior of the infinite Koch snowflake. Accordingly the signed-distance two-point loop stays in the negative-negative quadrant and has winding zero. Hugelmeyer's *bad wrapping number* Lemma 1 states that, if a Jordan curve has no inscribed square, the square-completion loop must have odd winding for every separation. Therefore \(K\) has an inscribed square. More strongly, **every positively oriented Jordan parametrization uniformly within 0.004 of \(K(t)\)** contains a square. The latter curves need not possess any smoothness or finite-variation bound.

## 2. Exact polygon and parametrization bounds

A self-contained verification uses a rational surrogate \(Q_3\) of the 192-edge polygon \(P_3\), replacing \(\sqrt 3\) in the coordinates with \(s=17320508/10000000\). Its vertices use the integer triangular lattice \((i,j)\), with Cartesian coordinates

\[
 (x,y)=\left(\frac{2i+j}{54},\frac{s j}{54}\right).
\]

Since \(s^2<3<(s+10^{-7})^2\) and the vertex coefficients obey \(|j|\le27\), the two parametrized polygonal boundaries differ by less than \(10^{-7}\) in sup norm. The rational polygon has uniform parameter speed strictly below \(36/5\), checked using exact integer squared-length inequalities on all 192 edges.

At each refinement, the corresponding points of an edge of length \(L\) move by at most \(\sqrt3\,L/6\); subsequent edge lengths decrease by thirds. Therefore

\[
 \|K-P_3\|_\infty\le \sum_{j=0}^\infty\frac{\sqrt3}{6}\,3^{-(3+j)}=\frac{\sqrt3}{108}<0.016038.
\]

Consequently

\[
 \eta:=\|K-Q_3\|_\infty<\frac{\sqrt3}{108}+10^{-7}<0.01603761.
\]

For any \(\gamma,\beta\) with \(\|\gamma-\beta\|_\infty\le\eta\), their completed corners move by at most \((1+\sqrt2)\eta\), since \(c=(I-J)a+Jb\) and \(d=(I+J)b-Ja\) and each coefficient operator has norm \(\sqrt2\) or \(1\).

## 3. Integer-arithmetic interior certificate

At **3072** uniformly spaced midpoint samples \(t=(k+1/2)/3072\) in the normalized polygon parameter, the rational point-in-polygon ray test and exact squared distance to every rational polygon segment show that BOTH completed corners are **strictly inside \(Q_3\)** at signed-distance magnitude greater than \(1/23\). This is a complete check of \(2\cdot3072=6144\) corners, not of squares. All segment projections, squared distances, ray crossings, and comparisons are exact integers; no floating-point tolerance participates in these assertions.

Because the parameter speed of \(Q_3\) is below \(36/5\), the two completed-corner paths have speed less than

\[
 (1+\sqrt2)\frac{36}{5}<18.
\]

Every parameter is within \(1/(2\cdot3072)\) of a tested midpoint. Signed distance is 1-Lipschitz in the spatial input. Thus for **all** \(t\), the completed corners of \(Q_3\) are inside \(Q_3\), and their distance from the polygon boundary is strictly greater than

\[
 a=\frac1{23}-\frac{18}{2\cdot3072}
   =\frac{955}{23552}>0.04054857.
\]

In passing from \(Q_3\) to the true \(K\) parametrization, each completed corner moves by less than

\[
 (1+\sqrt2)\eta<0.03871823.
\]

The strict remaining clearance exceeds 0.00183, substantially larger than the \(10^{-7}\) rationalization difference between \(Q_3\) and the exact \(P_3\). Thus the two completed corners of **the exact Koch curve** lie strictly inside the genuine \(P_3\) polygon, whose domain lies inside the limiting Koch domain. This proves the *both-inside* assertion above and therefore gives an elementary fixed-scale negative-quadrant winding certificate.

## 4. Additional robustness: entire open neighborhood of Koch

A separate, coarser grid of **768** exact parameter midpoints certifies that the two-component signed-distance target loop \(G_{Q_3,1/8}\) has Euclidean norm >\(3/20\) at every midpoint. Exact segment-to-polygon distance comparisons are used for each pair of completed corners. Using the global target speed bound \(28\), a midpoint-to-all-parameters argument gives

\[
 m:=\inf_t\|G_{Q_3,1/8}(t)\|
 >\frac3{20}-\frac{28}{2\cdot768}
 =0.1317708333\ldots
\]

The 3072-grid certificate of the previous section already proves \(G_{Q_3,1/8}(t)\) remains in the negative-negative quadrant, so its winding is exactly 0. The norm estimate is for transfer of that winding to nearby arbitrary Jordan curves, which need **not** be nested.

Let \(\gamma\) be any positively oriented Jordan parametrization satisfying \(\|\gamma-K\|_\infty<0.004\). Set \(e=\|\gamma-Q_3\|_\infty<\eta+0.004\). The signed Euclidean boundary-distance functions of two positively oriented Jordan parametrizations within sup norm \(e\) differ at every spatial point by at most \(2e\) (in fact \(e\) suffices). To see why, at points where the interior/exterior sign agrees use the Hausdorff distance of boundaries; when signs disagree, the linear homotopy between the two parametrized loops must cross the spatial point, so it lies within \(e\) of both boundaries at crossing. Since signed distance is 1-Lipschitz as a function of spatial location,

\[
 \|G_{\gamma,1/8}-G_{Q_3,1/8}\|_\infty
 \le \sqrt2(3+\sqrt2)e.
\]

An exact rational inequality check with upper bounds \(\sqrt2<1.414214\) and \(\sqrt3<1.732051\) proves

\[
 \sqrt2(3+\sqrt2)\bigg(\frac{\sqrt3}{108}+10^{-7}+0.004\bigg)
 <0.125088<0.1317708333<m.
\]

The straight-line homotopy between the two target loops avoids 0. Thus \(G_{\gamma,1/8}\) also has winding zero. By Hugelmeyer's Lemma 1, \(\gamma\) contains a square. This proves the **0.004-radius C0 open neighborhood theorem** without counting any squares.

## 5. What this teaches us about the general conjecture

This gives an explicit instance of **mesoscopic geometric protection**: choosing a chord separation associated with the third polygonal level yields enough target clearance to survive every finer-scale oscillation, even though the boundary is not locally smooth. The strategy succeeds by matching separation scale to shape rather than requiring the smallest possible separation at each refinement.

The limits are genuine. For an arbitrary Jordan curve, it is unknown whether one can always find a polygon approximant and separation whose winding clearance exceeds the remaining approximation error. Koch's self-similarity and nested outward domains are additional geometric structure. The example does not force a zero-winding loop for general Jordan curves and does not resolve Toeplitz's conjecture.

## 6. Files

- `square_peg_round332_koch_inside.py`: exact integer 6144-corner and distance checks at 3072 parameters, with geometric bound.
- `square_peg_round331_koch_exact.py`: exact integer 768-point target norm check, winding sign data, and target margin.
- `square_peg_round332_run.py`: runs both and checks all final constants using `fractions.Fraction`.
- `square_peg_round332_certificate_output.txt`: captured output.
- `square_peg_round332_koch_interior_loci.png`: visualization of third polygonal level and its completed-corner trajectories (not part of proof).

External mathematical source: Cole Hugelmeyer (2023), *Inscribed Squares and Relation Avoiding Paths*, Lemma 1: https://arxiv.org/abs/2301.01340 .