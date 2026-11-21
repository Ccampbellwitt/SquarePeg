# Inscribed Square Research: Beyond the Annulus Bound

**Status:** Reproducible, computer-assisted demonstrations for a specifically constructed family of infinitely irregular Jordan curves. **Not a proof of the general Square Peg Conjecture.**

## The family

Put \(q=18/25=0.72\). For \(0\le x\le1\), define

\[
 W_T(x)=\sum_{k=0}^{\infty}q^k\sin(2\pi(3\cdot2^k)x-1.20+1.18k),
\qquad
 W_B(x)=\sum_{k=0}^{\infty}q^k\sin(2\pi(3\cdot2^k)x+1.20+1.44k),
\]

and the upper and lower graphs \(T_A(x)=\frac12+A W_T(x)\), \(B_A(x)=-\frac12+A W_B(x)\). Join corresponding endpoints at \(x=0\) and \(x=1\) with vertical line segments. These are not centrally symmetric graphs. Both infinite series converge uniformly by comparison with \(\sum q^k\). For every amplitude at which \(T_A>B_A\) throughout the interval, the resulting boundary is a Jordan curve.

The enclosed area is **exactly 1** because every harmonic has integer frequency and integrates to zero over \([0,1]\). For every \(A>0\), dyadic increments of one graph have squared-sum lower bound

\[
Q_m\ge\frac{A^2}{q^4}(2q^2)^m,\qquad 2q^2=1.0368>1.
\]

The bound follows from the orthogonality on the \(2^m\)-point dyadic mesh of the frequency \(3\cdot2^{m-2}\) against all other nonconstant sampled harmonics; higher frequencies are constant on this mesh. Hence the limiting graph has **infinite 2-variation and infinite length**. This excludes the finite-\(p\)-variation theorem for \(p<2\).

## The computer-assisted proof methodology

All reported calculations evaluate a finite partial sum of 20 exact-frequency terms using *outward-rounded* `mpmath.iv` interval arithmetic (45–50 decimal digits). Every omitted infinite tail is bounded by \(q^{20}/(1-q)\). To bound an entire interval of length \(h\), at its midpoint the normalized sum can change by at most

\[
E(h)=\sum_{k=0}^{19}q^k\min\left(2,\frac{44}{7}\,3\,2^k\frac h2\right)+\frac{q^{20}}{1-q},
\]

using \(\pi<22/7\) and \(|\sin u-\sin v|\le\min(2,|u-v|)\). The bounds use exact rational arithmetic for the error terms and outward rounding for sine evaluations; they do not rely on dense floating-point samples detecting an optimum. Re-running the enclosed scripts independently is recommended for checking the software-based certificates.

### Finding a square via the Intermediate Value Theorem

Define \(G_A(x)=T_A(x)-B_A(x)-x\). If \(G_A(a)>0>G_A(b)\), then some \(s\in(a,b)\) satisfies \(T_A(s)-B_A(s)=s\). If throughout \([a,b]\) we also have \(B_A(0)<B_A(x)<T_A(x)<T_A(0)\), then the four boundary points

\[
(0,B_A(s)),\ (s,B_A(s)),\ (s,T_A(s)),\ (0,T_A(s))
\]

are the vertices of an **exact, nonzero, axis-aligned square**.

## The certified findings

| A | Jordan curve? | Rigorous square-side interval | Key method |
|---:|:---:|---:|---|
| 0.090 | Yes | at least 0.3380 | Matschke's square-annulus theorem plus interval bounds |
| 0.0915 | Yes | at least 0.33508 | Sharper square-annulus bounds |
| 0.120 | Yes | between 0.62295 and 0.62300 | IVT, left connector |
| 0.190 | Yes | between 0.3076 and 0.3079 | IVT, left connector |
| 0.193 | Yes | between 0.3072 and 0.3079 | IVT, left connector |
| 0.1942 | No | Not applicable as a Jordan-curve counterexample | Upper and lower graphs intersect |

For \(A=0.193\), the interval proof establishes \(W_T(x)-W_B(x)>-5.17\) for **every** \(x\in[0,1]\). Thus \(T_A(x)-B_A(x)>1-0.193(5.17)=0.00219\). At \(a=0.3072\) and \(b=0.3079\), the interval certificate gives

\[
G_A(a)>0.02028,\qquad G_A(b)<-0.02796,
\]

and throughout \([a,b]\) gives \(T_A(x)<0.29237<T_A(0)\) and \(B_A(x)>-0.30037>B_A(0)\). Therefore an exact square of side \(s\in(0.3072,0.3079)\) exists on the *infinite limiting curve*.

The global gap estimate also shows **all amplitudes \(0<A\le0.193\)** retain the simple closed-loop property, though this report does not provide a square certificate at every one of those amplitudes.

For \(A=0.1942\), using 36 harmonics and a bounded infinite tail, the gap at the left connector is \(T_A(0)-B_A(0)>0.75184\), but at \(x=5197/8192\) it satisfies \(T_A(x)-B_A(x)<-0.0000049275\). By continuity the two graphs intersect at some interior point, so the curve **is not a Jordan curve**. The geometric/topological transition in this fixed family lies between \(0.193\) and \(0.1942\).

## Interpretation and open questions

This is evidence for *classifying curves by geometry and regularity*, not evidence of any square-free Jordan curve. In our family, increasing amplitude eventually destroys the **simple-loop condition** before eliminating all inscribed-square solutions. A surviving square can even be constructed by a one-dimensional Intermediate Value Theorem argument when a global annulus theorem has become inapplicable.

What remains genuinely unknown is whether another infinite-complexity **Jordan** curve can avoid every exact square. The general Square Peg Conjecture is still open (as of October 2026).

## Sources

- Benjamin Matschke, *On the Square Peg Problem and Its Relatives*, Theorem 2.3 (square annulus): https://arxiv.org/pdf/1001.0186
- Xiangfei Li and Yichen Pan, *Rectangular Pegs on Jordan Curves of Finite p-Variation*, September 2026 preprint: https://arxiv.org/abs/2609.04918
- Greene and Lobb, *Square pegs between two graphs*, published 2026: https://ems.press/journals/cmh/articles/14299791

## Reproduction

Run with Python, NumPy, SciPy and `mpmath`:

- `square_peg_interval_proof.py`: phase-aware annulus at \(A=0.090\).
- `square_peg_interval_proof_0915.py`: phase-aware annulus at \(A=0.0915\).
- `square_peg_axis_ivt_certificate.py`: direct IVT at \(A=0.120\).
- `square_peg_A019_certificate.py`: global separation and IVT at \(A=0.190\).
- `square_peg_A0193_certificate.py`: global separation and IVT at \(A=0.193\).
- `square_peg_topology_transition.py`: graph intersection at \(A=0.1942\).
- `square_peg_make_figures.py`: illustrative approximations (plots are *not* the proof).

The accompanying `*_verified.json` outputs record the actual certified inequalities and numbers of adaptive intervals visited. The code has not been formally verified in a proof assistant; all certification is conditional on the interval arithmetic implementation and the clearly stated analytic inequalities.