# Square Peg Conjecture — Round 172

**Topic:** Scale-weighted local degree, smooth ripple perturbations, and failure of uniform protection near successive square saddle-nodes.

**Status:** Exact symbolic normal form; rigorous sign-change existence of at least 20 square configurations in a single rounded local corner (other three supporting edges fixed); explicit removal of all selected local solutions by a comparably small graph perturbation; numerical root-count diagnostics and a geometric scaling ledger. **Not** a new unrestricted Square Peg theorem, and **not** yet one Jordan curve containing all the scaled models simultaneously.

## 1. Import the exact Round 171 local model

Let `k=3/152`, `eps=1/1000`, `z*=-(149/155)eps`, and

\[
\lambda_c=\frac{337900}{163203},\qquad
A(\lambda)=\frac{(1+k)\lambda}{4\varepsilon},\qquad
B=\frac{1053-12000\varepsilon/155}{4000}>0.
\]

After elimination of the other three square vertices from their supporting edges 11, 23, and 22, the remaining condition that vertex `P1` lies on the rounded corner graph is **exactly**

\[
F(z,\lambda)=A(\lambda)(z-z_*)^2-B(\lambda-\lambda_c)=0.
\]

For `Delta=lambda-lambda_c>0`, put `w=sqrt(B Delta/A(lambda))`; the two roots are `z=z* ± w`. The direct four-equation Jacobian determinant in the standard local coordinates from Round 171 is

\[
\det DH=\frac{4563}{250000}\lambda\,\partial_z g(z,\lambda)
=\pm\frac{4563}{250000}\lambda\,2\sqrt{A(\lambda)B\Delta}
\]

at the unperturbed roots. These indices cancel. The side length at criticality is approximately 0.399067625763 reference-geometry units.

All four-square equations are solved, not merely a necessary condition, since the eliminated other edge parameters are

\[
u_0=-\frac{13}{16}\lambda+\frac{25}{6}x-\frac{79}{12},\quad
u_2=\frac{473-200x}{39\lambda},\quad
u_3=\frac{17}{3}-\frac{100x}{39},\quad x=x_v+z.
\]

For the model range below, an exact-rational rectangle check keeps these three parameters strictly between 0 and 1 for the full 2.5w support. The corner modification is supported strictly inside the parabola's patch, away from its joins, so it can be made globally smooth at the patch endpoints without affecting the local calculation.

## 2. A smooth higher-frequency perturbation generates many squares

Write `y=(z-z*)/w`. On `|y|<=2`, replace the corner graph `g(z,lambda)` by

\[
\widetilde g(z,\lambda)
=g(z,\lambda)+\frac12 B\Delta\sin(20\pi y).
\]

Multiply the sinusoid by a standard `C^infinity` cutoff equal to 1 on `|y|<=2` and zero on `|y|>=5/2`; all its support lies within the rounded patch when `0<Delta<=1e-7`. In the core, the exact square equation becomes

\[
0=\frac{\widetilde g-y_L}{B\Delta}=y^2-1+\frac12\sin(20\pi y).
\]

**Rigorous square count lower bound.** At rational phases `y=j/40` with odd integers `j`, the sine is exactly `(-1)^((j-1)/2)`. Evaluating the polynomial term exactly at those rational points, together with `y=-2,0,2`, yields **20 disjoint open intervals** whose endpoints have opposite strict signs. By IVT there is at least one distinct root in each. The exact sign intervals are saved in `rigorous_sign_brackets.csv`. Every root in these brackets corresponds to a genuine nonzero-side square with all four vertices on their assigned local boundary portions. Thus **at least 20 local squares** are established for each `0<Delta<=1e-7` (within the specified local model and graph cutoff).

Numerical dense bracketing finds **22** roots for perturbation amplitude 0.5, and 2, 8, 32 roots for amplitudes 0, 0.2, 0.75 respectively. These *total counts* are numerical diagnostics, not exhaustive mathematical root certificates.

**Signed-degree conservation.** The normalized residual is positive at `y=±2` and negative at `y=0`. Consequently its Brouwer degree on `[-2,0]` is `-1` and on `[0,2]` is `+1`. Thus the **total local degree remains zero**, independent of how many additional roots the sinusoid produces. For generic transverse roots, the additional roots appear in degree-cancelling pairs. At nontransverse roots, the same conclusion holds as a statement about total degree.

## 3. A comparably small perturbation removes the pair

With the same normalized coordinate, choose a smooth nonnegative cutoff `chi(y)` equal to 1 for `|y|<=2` and zero for `|y|>=5/2`, and add `2 B Delta chi(y)` to the corner graph. Then the normalized residual becomes `y^2-1+2 chi(y)`, strictly positive for all y: inside `|y|<=2` it is at least 1, on `|y|>=2` it is at least 3, and the transition is nonnegative. Hence the *selected local edge-assignment family* has no squares after this perturbation. Its graph displacement is at most `2 B Delta` reference units.

This does **not** eliminate squares elsewhere on the entire Jordan curve. It proves that the chosen local pair is not protected by a uniform perturbation tolerance as `Delta` tends to zero.

## 4. Ten geometrically decreasing levels

Choose `s_n=4^-n` and `Delta_n=10^-7 s_n`, and scale each **local** rounded-corner motif and its other three supporting edge portions by `s_n` in the plane.

Then the square side is of order `s_n`, the physical root separation is `2s_n sqrt(B Delta_n/A(lambda_n)) = Theta(s_n^(3/2))`, and the positive graph-height perturbation preserving at least one root on each side of the critical point is `s_n B Delta_n/2 = Theta(s_n^2)`.

Conversely, the localized positive graph displacement of `2s_n B Delta_n = Theta(s_n^2)` deletes the full chosen local pair. Therefore the stability requirement becomes **strictly more demanding** than merely controlling graph errors relative to fold size.

The determinant with all four original local domain coordinates dimensionless scales as `s_n^4 sqrt(Delta_n)=Theta(s_n^(9/2))`. **Warning:** this determinant scaling depends on the choice of coordinates and is *not* itself a topological invariant; the local degree signs do not change under positive similarity. The quantitative graph-height sensitivity is the more geometrically relevant statement.

See `scale_ledger.csv` and `round172_scaling_and_roots.png`.

## 5. Interpretation and unresolved bridge

1. A smooth ripple of vertical size `O(s_n^2)` can generate many small squares at level n while preserving its **net local degree zero**.
2. Another perturbation of the *same size order* can remove every square in the selected local family, again without altering the local degree.
3. This is a model of **scale-to-scale sensitivity**, not a global cross-fold parity theorem. We have not embedded all these small models into one single Jordan curve and enumerated cross-level squares. The global type-I mod-2 square parity and the behavior of squares involving remote boundary portions are not addressed by this scalar reduction.
4. The next genuine experiment should assemble an explicit infinite family of such patches on one Jordan curve, keep four-vertex parameter neighborhoods distinguishable, and audit cross-patch square orbits. Merely summing local signed degrees (all zero) cannot prove a positive-size square exists in an arbitrary Jordan limit.

**Literature check (October 16, 2026):** the unrestricted Square Peg Conjecture remains open. Cantarella–Denne–McCleary (2021), *Configuration Spaces, Multijet Transversality, and the Square-Peg Problem*, https://arxiv.org/abs/2103.07506, establish odd square parity for generic smooth embeddings; TheoremDB's July 31, 2026 status review, https://theoremdb.org/statements/square-peg-problem/, describes the arbitrary-Jordan-curve question as unresolved. This experiment is an independent calculation on a special local model, not a claimed novel existence result for all Jordan curves.

## Reproduce

Run `python verify_round172.py` (SymPy, NumPy, SciPy, Matplotlib). It checks the symbolic normal form, constructs 20 exact sign-change brackets, verifies strict edge-parameter admissibility bounds, computes local scaling, and generates visual/numerical diagnostics. Files: `certificate.json`, `rigorous_sign_brackets.csv`, `scale_ledger.csv`, `numerical_root_diagnostics.csv`, `round172_scaling_and_roots.png`, `verification_log.txt`.