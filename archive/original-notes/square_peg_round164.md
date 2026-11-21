# Square Peg Conjecture — Round 164: strip-width obstruction and parity localization

**Research status:** Rigorous elementary local estimates and a conditional parity-localization theorem; neither establishes the unrestricted Square Peg Conjecture. The numerical figure is illustrative only. This round does *not* depend on the computer-assisted claims of Rounds 160–162.

## A. Flatness at a scale

Let `Γ=γ(S¹)` be a Jordan curve. For `p ∈ Γ`, `R>0`, put

`β_Γ(p,R) = (1/R) inf_{affine lines ℓ} sup_{x∈Γ∩\overline{B}(p,R)} dist(x,ℓ)`.

This is half the minimum enclosing strip width, divided by radius `R`.

### Strip-width lemma

The width of a square of side `s` in any direction is `s(|cos θ|+|sin θ|)≥s`. Hence, if all four square vertices are at distance at most `d` from the same affine line, `s≤2d`.

### Theorem 164.1 (approximation-versus-flatness inequality)

Let `γ_n,γ:S¹→ℝ²` be parametrizations satisfying `δ=||γ_n−γ||_∞`. Suppose `γ_n` has a square of side `s>0` with vertex parameters `t_0,t_1,t_2,t_3`, and set `p=γ(t_0)`, `R=√2 s+2δ`, `β=β_Γ(p,R)`.
Then

`s(1−2√2 β) ≤ 2δ(1+2β)`.

Consequently if `β<1/(2√2)`, then

`s ≤ [2(1+2β)/(1−2√2 β)] δ`.

**Proof.** Write `q_i=γ_n(t_i)` for square vertices and `p_i=γ(t_i)`. For every i, `|q_i-p_i|≤δ`, while `|q_i-q_0|≤√2 s`. Hence `|p_i-p|≤√2 s+2δ=R`; in particular all p_i lie in `Γ∩\overline B(p,R)`. Given ε>0 choose a line ℓ with `dist(p_i,ℓ)≤βR+ε`. Then `dist(q_i,ℓ)≤δ+βR+ε`. The square strip-width lemma says `s≤2(δ+βR+ε)`. Take ε→0 and substitute R; rearrange. QED.

**Direct consequence.** If the *original* Γ itself contains a square of side s, using δ=0 shows `β_Γ(p,√2s)≥1/(2√2)` at each square vertex p. Therefore if `β_Γ(p,R)<1/(2√2)` for every boundary point and every `0<R<R_0`, Γ contains no square of side `s<R_0/√2`. This excludes *small* squares, not the macroscopic square asserted by Toeplitz.

**Degeneration dichotomy.** Let `δ_n→0`, `s_n→0`. If `δ_n/s_n→0`, then the inequality forces `liminf_n β_Γ(p_n,R_n)≥1/(2√2)`, i.e. persistent quantitative non-flatness at the square scale. Conversely, if β_n→0, then `s_n≤(2+o(1))δ_n`.

The lower-bound statement is asymptotic in the indicated limit. It does not assert the β-values converge.

## B. Two exactly analyzable examples

### Unit circle
At p=(1,0), for any 0<R≤1, points of the unit circle in \overline B(p,R) have x coordinates between `1−R²/2` and `1`. Choose the affine vertical line `x=1−R²/4`, obtaining

`β_circle(p,R)≤R/4→0`.

By rotational symmetry this holds at every point. In particular, if a perturbation is uniformly δ-close to the circle and contains squares of side s→0, the preceding estimate ensures `s≤(2+o(1))δ`.

### Double logarithmic spiral
Let `A(t)=e^{(-a+i)t}` for t≥0, joined with a second strand to make a Jordan curve with tip at 0. For any `0<R≤1`, a full 2π turn of A lies in radii `[R e^{−2πa},R]`. Given any line direction, choose two points of the turn whose normal projections have opposite signs and absolute magnitude at least `R e^{−2πa}`. Every enclosing affine strip therefore has width at least `2 R e^{−2πa}`. Thus

`β_spiral(0,R)≥e^{−2πa}`.

For a=1/10, this is approximately 0.533488, greater than `1/(2√2)≈0.353553`. This is a *local geometric* fact independent of any proposed winding-number computation in earlier rounds.

## C. Parity concentration if a counterexample existed

Use the classical result that generic smooth Jordan curves have an odd, finite number of *geometrically distinct* inscribed squares, counted modulo cyclic relabeling (Schnirelmann parity). Let `γ_n→γ` uniformly, where each γ_n is smooth and generic and the total square count is finite and odd.

**Lemma 164.2 (collapsing square parity).** If γ is square-free, the maximum side length of *all* squares on γ_n tends to zero.

**Proof.** Otherwise choose squares of side ≥ε along a subsequence. Their four parameter values have converging subsequences on compact S¹. Uniform convergence preserves the square equations and the positive side-length lower bound, producing a square on γ, contradiction. QED.

**Lemma 164.3 (one concentration point).** Under those hypotheses there is a parameter `t*∈S¹` and nested dyadic parameter arcs `I_1 ⊃ I_2 ⊃…` shrinking to t*, with a subsequence of n, such that for each fixed k the parity of the number of *square orbits whose least parameter vertex is in I_k* is odd along a tail of the subsequence.

**Proof.** Assign each geometric square the least of its four parameter representatives in [0,1) (use a fixed half-open convention on dyadic boundaries). At any n, an odd number of squares are assigned across the two halves of the parameter circle; at least one half has odd parity infinitely often. Restrict to that infinite subsequence and repeat with its two children. After choosing all nested arcs, select a diagonal subsequence whose n-th element lies in the first n chosen infinite sets. The intersection of the nested arcs gives t* (on the circle). QED.

**Regularity localization corollary (conditional on the approximation choice).** Suppose a closed set E is such that γ is regular C¹ on S¹\E and the selected smooth approximations γ_n converge in C¹ on every compact subarc of S¹\E. Then any t* constructed by Lemma 164.3 must lie in E.

**Proof.** If t* were on a regular C¹ arc, choose a smaller arc V where γ and eventually γ_n have nonzero tangent vectors uniformly confined to a cone with slopes |dy/dx|<1 after rotation. Consequently γ_n(V) is a graph with Lipschitz constant <1. No such graph can contain three vertices of a square: a right-angle pair of square edges would require both |dy|<|dx| and |dx|<|dy|. Because of injectivity of γ and compactness, if vertex coordinates of a square on γ_n coalesce, their parameter values also coalesce. By Lemma 164.2 all squares eventually shrink, so any square assigned a parameter sufficiently close to t* must have all four vertices in V. This is impossible. Hence t*∈E. QED.

This is a *localization* of the known parity obstruction for suitably controlled approximations, not a proof that the parity defect vanishes. Arbitrary C⁰ approximations can insert microscopic squares even near a smooth arc, at size comparable to the perturbation amplitude; this is exactly what the inequality in Theorem 164.1 allows.

## D. What is genuinely unresolved

For arbitrary Jordan curves the local best-strip β need not tend to zero anywhere. Even where it does, smoothly approximating the curve can create squares with side length comparable to the approximation error. Thus we cannot obtain a uniform macroscopic side-length lower bound by this inequality alone.

Two remaining tasks:

1. **Noise-scale parity:** prove that square orbits introduced by arbitrarily small perturbations of a nearly straight local arc contribute even parity, under assumptions weaker than C¹-convergent local approximation.
2. **Non-flat singularities:** understand whether an odd local parity defect near an infinitely turning or oscillatory point forces a square connecting to distant parts of the curve, without relying on a special reference curve.

The general Square Peg Conjecture remains open. No claimed novelty over the established square-peg literature has been independently established here.

## Sources

- Benjamin Matschke, *A Survey on the Square Peg Problem*, Notices AMS 61(4) (2014), https://www.ams.org/notices/201404/rnoti-p346.pdf (generic odd square parity, degeneration obstruction).
- Walter Stromquist, *Inscribed squares and square-like quadrilaterals in closed curves* (1989), https://doi.org/10.1112/S0025579300013061 (smooth and locally monotone cases).
- Benjamin Matschke, *On the Square Peg Problem and Its Relatives*, Transactions AMS 375 (2022), https://doi.org/10.1090/tran/8649 (open and dense classes, global configuration obstruction).