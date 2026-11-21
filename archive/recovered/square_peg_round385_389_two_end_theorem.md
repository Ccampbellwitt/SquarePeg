# Square Peg research, Rounds 385–389 — Exact end symmetry and the forced two-end boundary layers

Date: 2026-10-20. This is a research note, not a solution of the general Square Peg Conjecture.

## Setup

Let gamma:S^1→R² be a positively oriented Jordan embedding and f_gamma a continuous signed defining function (negative in its bounded component and positive outside). For a pair of boundary points a=gamma(t), b=gamma(t+delta), put v=b-a and J(x,y)=(-y,x). Let

    G^+_delta(t)=(f_gamma(a+Jv), f_gamma(b+Jv)),
    G^-_delta(t)=(f_gamma(a-Jv), f_gamma(b-Jv)).

Winds W^+ and W^- are defined when the corresponding target loops avoid the origin. A zero of G^± with distinct a and b is a nondegenerate square, so for a square-free Jordan curve these windings are defined at every 0<delta<1.

## Theorem 1 — Exact opposite-side reflection

For **every** Jordan curve and each delta∈(0,1),

    G^+_{1-delta}(t+delta) = S G^-_delta(t),
    S(x,y)=(y,x).

Proof: Starting with (b,a) rather than (a,b), the rotated vector is -Jv, so its left completed corners are b-Jv and a-Jv, the two right completed corners in reversed order. The parameter shift t→t+delta preserves source-circle orientation, while the target-coordinate swap S reverses target-plane orientation. Thus, whenever nonzero,

    W^+(1-delta)=-W^-(delta).

This identity is pointwise and does not require smoothness or any spiral-specific hypothesis.

## Corollary 2 — Two-ended chirality required of a hypothetical square-free curve

Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths*, arXiv:2301.01340, proves that the bad wrapping number of a hypothetical square-free Jordan curve is odd. Because no positive-separation map G^+ can vanish, W^+(delta) is the same odd integer k for all delta∈(0,1). By the exact reflection,

    W^+(delta)=k, W^-(delta)=-k for all delta, k odd.

Thus if at even one delta, both maps are nonzero and W^+(delta)=W^-(delta), there is an inscribed square. Also a condition W^+(delta)-W^-(delta)≡0 (mod 4) forces a square under the same zero-free assumptions: for a square-free curve this difference would be 2k≡2 (mod 4).

These are topological sufficient criteria, not a proof they apply to all Jordan curves.

## Theorem 3 — The forced two-ended flux in smooth approximations

Assume, for contradiction, that gamma is a square-free Jordan curve. Let gamma_n be *any* sequence of positively oriented smooth regular Jordan embeddings converging uniformly, with matching parametrization, to gamma. Use signed Euclidean boundary distances f_n and f. For each fixed delta>0, the completed-square points converge uniformly and the signed distances converge uniformly on their bounded range. As G_gamma,delta stays a positive distance from zero, for all sufficiently large n the target loop G^+_{gamma_n,delta} is zero-free with

    W^+_{gamma_n}(delta)=k,

where k is the same odd bad wrapping number from Corollary 2.

For each smooth gamma_n, regularity and compactness imply there is a small eta_n>0 such that

    W^+_{gamma_n}(eta)=0,
    W^+_{gamma_n}(1-eta)=0

for every 0<eta<eta_n. Indeed, for small forward separation the two left completed vertices are strictly inside, and for backward separation they are strictly outside, in each case yielding a constant-quadrant target loop. Choose eta_n→0 satisfying these conditions.

Fix any e in (0,1/2). For n sufficiently large, all four endpoint loops below are nonzero, and the cylinder degree identity gives

    deg(G^+_{gamma_n}, (eta_n,e)×S¹,0)
       = W^+_{gamma_n}(e)-W^+_{gamma_n}(eta_n)= k,

    deg(G^+_{gamma_n}, (1-e,1-eta_n)×S¹,0)
       = W^+_{gamma_n}(1-eta_n)-W^+_{gamma_n}(1-e)= -k.

In particular **both end-boundary layers are forced to have odd mod-2 degree**; their oriented degrees have opposite signs. Total degree between eta_n and 1-eta_n is zero:

    deg(G^+_{gamma_n},(eta_n,1-eta_n)×S¹,0)=0.

This does not contradict the square-free hypothesis. It identifies the exact obstruction for any proof by approximation: showing only that the two ends cancel cannot prove anything, because that cancellation is automatic. One must find a geometric rule prohibiting odd degree at **one end**, or another independent incompatibility.

Note: the degree is a total oriented degree of square-completion zeros in parameter space, not a claim that one has enumerated or isolated all squares. If zeros are not transverse, standard Brouwer degree remains meaningful as long as boundary loops avoid zero.

## What was verified computationally (exploratory, not formal)

The scripts `square_peg_round386_two_ended_test.py` and `square_peg_round387_adaptive_winding.py` build finite **four-turn** and **six-turn** polygonal caps of the analytic logarithmic double spiral. Winding is evaluated with signed Euclidean distance to the polygon. Rather than trust a uniform sample, the adaptive verifier subdivides parameter intervals at all polygon knots and uses the **1-Lipschitz property of signed distance**: an affine completed-corner image remains in one open target half-plane if its midpoint signed distance exceeds half its endpoint displacement. Every accepted arc is homotopic to the straight target chord. Shapely uses ordinary double precision, so the check is numerically stable and conceptually validated but **not a formally outward-rounded interval proof**.

For one four-turn polygon (t step 0.08) the adaptive output was:

| delta | W^+(delta) |
|---|---|
| .02 | +2 |
| .10 | +2 |
| .25 | +2 |
| .50 | 0 |
| .75 | +1 |
| .90 | -3 |
| .98 | -2 |

In the *same* finite polygon, small separation delta=1e-5 gave zero winding with 82,732 accepted subintervals (double-precision test, fine numerical tolerance). This corroborates the phenomenon that finite smooth/polygonal approximations have zero winding at sufficiently small scales, but can have complicated nonzero winding at intermediate scales. The intermediate values depend on the cap/refinement and cannot be substituted for windings of the infinite spiral; in particular the finite approximations all already have squares.

Ordinary uniform sampling gave inconsistent winding (e.g. with a 6-turn cap and delta .02, the sampled estimates were 0, -5, -6 at increasing sample densities), motivating the adaptive check.

## Next geometric research target

Find hypotheses that force the **one-ended** degree flux

    deg(G^+_{gamma_n}, (eta_n,e)×S¹,0)

to be even, without assuming smoothness or requiring a uniform positive square-size bound. Local spacing-gradient and three-point-crossing laws are candidates for controlling its orientation. Opposite-polarity contacts belonging to different separation slices do not prove this property; they may simply be manifestations of the unavoidable opposite-end flux.

The general Square Peg Conjecture remains open as of this note. Li and Pan (Sept. 2026, arXiv:2609.04918) cover Jordan curves of finite p-variation p<2, not all Jordan curves.

## Theorem 4 — A completely explicit abstract countermodel to the purely topological shortcut

Let n≥4 and define the continuous scale cutoff

    chi_n(delta)=min{1, n delta, n(1-delta)},  0≤delta≤1.

Define a family of planar target loops by

    F_n(delta,t)=(1-chi_n(delta)+chi_n(delta)cos(t), chi_n(delta)sin(t)).

At each fixed delta this loop is a circle of radius chi_n and center (1-chi_n,0). Its winding is 0 when chi_n<1/2, is 1 when chi_n>1/2, and is undefined at chi_n=1/2 (a zero at t=pi). Those two zero levels occur **exactly** at

    delta_left=1/(2n), delta_right=1-1/(2n).

Their Jacobian signs relative to the orientation (delta,t) are + and −, respectively: at t=pi and chi=1/2, det(∂_delta F_n, ∂_t F_n)=chi_n'(delta). Thus the two-ended flux is (+1,−1).

Yet on every compact interior band e≤delta≤1−e, F_n is identically (cos t,sin t) for all sufficiently large n. The limiting map F_infinity=(cos t,sin t) has winding +1 at every interior separation and no zeros anywhere in that interior cylinder.

This **abstract countermodel** proves that continuity, uniform convergence on compact interior bands, and total degree zero by themselves cannot exclude persistent odd end flux. Crucially F_n is NOT asserted to arise as the square-completion map of Jordan curves. A proof of Square Peg must exploit additional geometry not present in an arbitrary continuous two-parameter target map.

The executable rational check is `square_peg_round389_topological_stress_test.py`.