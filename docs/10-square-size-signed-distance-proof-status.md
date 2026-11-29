# Square-size compactness and signed-distance research: proof-status ledger

> **Status:** Research note referencing existing Lean algebraic lemmas. **Not a proof of the Square Peg conjecture.** No degree, inradius, or square-existence claim is formalized by this PR.

## A. Established mathematics (mathematical arguments, not all Lean-formalized)

### A1. Maximum side length is attained
For a nonempty compact set (K\subset\mathbb R^2), define
[
M(K)=\max\{s\ge 0:\exists p_0,p_1,p_2,p_3\in K
\text{ forming a possibly degenerate square of side }s\}.
]
This maximum exists: the parameterized square configurations form a closed subset of the compact space (K^4); the side-length function is continuous; the all-equal quadruple gives (s=0). Thus (M(K)>0) exactly when (K) contains a nondegenerate inscribed square.

### A2. Upper semicontinuity
If nonempty compact sets (K_n\to K) in Hausdorff distance, then
[
\limsup_n M(K_n)\le M(K).
]
Proof: choose maximizing squares along a subsequence realizing the limsup. Their vertices are uniformly bounded, so a further subsequence converges; Hausdorff convergence puts all limiting vertices in (K); closed square equations preserve the square and its side length.

**Important:** This inequality is in the *wrong direction* to prevent approximating squares from collapsing. It does **not** establish lower semicontinuity or a positive lower bound.

### A3. No universal diameter lower bound
For the boundary of a rectangle of length (L) and width (w), any inscribed square lies inside the width-(w) strip. The projection width of a square of side (s) onto any line is at least (s), hence (s\le w). Since the boundary diameter is (\sqrt{L^2+w^2}), the ratio (M(C)/\operatorname{diam}(C)\le w/\sqrt{L^2+w^2}\to0) as (L/w\to\infty).

### A4. Exact signed-distance variance identity
For arbitrary real (g_0,g_1,g_2,g_3), set
[
A=(g_0+g_1+g_2+g_3)/4,\quad
B=(g_0-g_2)/2,\quad D=(g_1-g_3)/2,\quad
E=(g_0-g_1+g_2-g_3)/4.
]
Then
[
\sum_{j=0}^3(g_j-A)^2=2B^2+2D^2+4E^2.
]
Consequently (B=D=E=0\) iff all four numbers are equal. The equivalent identity is already formalized as `SquarePeg.balance_variance` in `SquarePeg/SignedDistanceBalance.lean`; no duplicate theorem is added. Its proof is algebraic, independent of Jordan curves.

### A5. Quarter-turn symmetry
For a square with center (x), radius (t>0), orientation (\theta), and signed-distance samples (g_j=d(x+t e^{i(\theta+j\pi/2)})), the quarter-turn relabels ((g_0,g_1,g_2,g_3)\mapsto(g_1,g_2,g_3,g_0)). Hence (A\mapsto A), ((B,D)\mapsto(D,-B)), (E\mapsto-E). This is a direct algebraic observation, **not** a zero theorem.

## B. Plausible analytical argument requiring a written proof and review

### B1. Opposite-distance balancing
For each fixed (t>0) and orientation (u\in S^1), consider
[
V(x)=\big(d(x+tu)-d(x-tu),\ d(x+tJu)-d(x-tJu)\big).
]
For a bounded Jordan domain, signed distance agrees with distance to the boundary far outside if the exterior-positive convention is used; with exterior-negative convention the displayed asymptotic changes sign, without changing the planar degree. The expected uniform far-field asymptotic is
[
V(Rv)\to 2t(v\cdot u,v\cdot Ju),\qquad R\to\infty.
]
If rigorously established uniformly in (v), this gives winding/degree one on a sufficiently large circle and a balanced center. **This PR does not formalize the asymptotic, degree, or conclusion.** These must be checked against the precise definition of signed distance and the degree theorem.

### B2. Fixed-scale equal-distance configuration
A degree-weighted sign argument was proposed to obtain (B=D=E=0) at every (t>0). It depends on compactness of balancing zeros, generic regularization, invariance of index sums, and compatibility of the quarter-turn action. **Not a verified theorem in this repository.** In particular, a symmetry pairing of components alone is not a proof.

## C. Unproved statements / actual Square Peg gap

1. **Positive-scale survival:** show that for approximating smooth Jordan curves (C_n\to C), some inscribed-square side lengths remain bounded below by a positive constant. The existing Lean survival-or-collapse dichotomy does not exclude the collapse branch.
2. **Inradius lower bound:** the candidate (M(C)\ge c\,r_{\mathrm{in}}(C)) for a universal (c>0) is **not proved**; it must not be used as an assumption disguised as a lemma.
3. **Continuation:** even if fixed-scale equal-distance configurations exist, they need not admit a continuous selection or a connected branch carrying common signed distance from negative to positive.
4. **Full degree:** no nonzero degree on a fixed positive-scale configuration region has been established.
5. **Regularity:** signed distance is Lipschitz, generally nonsmooth at medial-axis points; Hessian calculations apply only under explicitly stated local (C^2) hypotheses.
6. **Boundary:** the normalized total-collision stratum may contain nondegenerate limiting square shapes. Compactness of normalized shapes alone does not yield an inscribed square on the original curve.

## D. Suggested proof obligations before claiming progress toward existence

- Write and independently verify a complete opposite-distance balancing proof.
- Establish (or disprove) the fixed-scale equal-distance theorem with all degree assumptions explicit.
- Find a rigorous positive-scale invariant, or construct a counterexample to the proposed inradius estimate.
- Formalize the compact maximum and upper-semicontinuity theorem using the repository's existing point/square definitions.
- Connect any new Lean result to existing modules without axioms, `sorry`, or unverified imported claims.

## Relationship to existing formal work

`SquarePeg/SurvivalDichotomy.lean` handles subsequential survival **or** collapse. `SquarePeg/BlowupNormalization.lean` normalizes a nonzero side vector. Neither establishes noncollapse on arbitrary Jordan curves. This documentation-only PR references the existing algebraic module instead of duplicating it.

**Verification status:** No Lean source changes are introduced by this revised PR. The existing `balance_variance` and `balance_cyclic` lemmas are in main.

## Subsequent research status

The consolidated phases 72–195 research ledger records later signed-distance, chord-lift, and rectangle approaches. These include paper-level fixed-scale balancing arguments and conditional continuation results; they are not Lean-certified existence or noncollapse theorems. The arbitrary Jordan curve conjecture remains open in this project.
