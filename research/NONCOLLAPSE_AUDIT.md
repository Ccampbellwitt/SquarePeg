# Square Peg: noncollapse research audit (November 2026)

## What our Lean project actually proves

PRs #1–#7 establish algebraic square identities and conditional limit theorems.
The key theorem `noncollapsed_square_limit` assumes:
1. a **fixed closed set** C containing all four vertices of every approximating square;
2. convergence of the square parameters;
3. a **uniform positive lower bound** on squared side length.

These hypotheses do **not** follow from uniform approximation of an arbitrary Jordan curve. In particular, the theorem is not yet a theorem about varying curves C_n.

## Crucial correction to the research plan

Two separate missing steps must be addressed:

(A) **Varying-curve transfer.** Suppose γ_n : S¹ → ℝ² converges uniformly to γ, and each of the four square vertices on γ_n has a parameter t_{i,n}. Compactness of (S¹)^4 gives a convergent subsequence of parameter quadruples. Uniform convergence plus continuity of γ transfers the four vertices to γ. This does not guarantee the limiting vertices are distinct.

(B) **Noncollapse.** Show one can select a sequence of inscribed squares on γ_n with side length bounded away from zero, OR find a different topological argument that produces a nondegenerate square on γ directly. This is the substantive unsolved difficulty.

Avoid claiming that every square on an approximating curve has a uniform lower bound: such a statement is far stronger than necessary and generally unsuitable.

## Three investigative tracks

### Track I — Local regularity / graph barriers

Our `Lipschitz.lean` lemma forbids three vertices of a square from lying on a graph with Lipschitz constant L < 1. To use this, one needs **a single common graph chart** covering a sufficiently small neighborhood around a proposed collapse point, and one needs all four vertices of a collapsing square to lie in that chart. A family of graph charts whose scale shrinks with n does not give a uniform obstruction.

This route can establish conditional noncollapse for curves with uniform local graph structure, but not arbitrary Jordan curves. Compare Tao's integration method for unions of two Lipschitz graphs (2017).

### Track II — Configuration space / parity / winding

Study square detector zeros on ordered quadruples of distinct circle parameters. Degenerate configurations lie on the boundary of the compactified configuration space. A homotopy-invariant signed count requires controlling zeros escaping to that boundary. The mere existence of an odd count for smooth approximations does not settle boundary escape for arbitrary Jordan curves.

Candidate research question: can a local boundary contribution be assigned canonically to arbitrarily rough embeddings, and shown to vanish or cancel? This is a question, not an established lemma.

### Track III — Multiscale / tangent blowups

If square side lengths tend to zero near x, rescale each curve around x by the reciprocal side length. Each rescaled square has unit side length, but the rescaled curves need not have a locally convergent subsequence without additional geometric control (doubling, bounded turning, uniform regularity, etc.).

A limit of blowups, even if it exists, does not automatically contradict the presence of a square. We must identify a restrictive property of blowup limits and prove it is inherited.

## Suggested Lean work (batch)

1. Formalize planar points as ℝ × ℝ and a continuous Jordan parametrization.
2. Prove the uniform-convergence evaluation lemma:
   if γ_n → γ uniformly, t_n → t, and γ continuous, then γ_n(t_n) → γ(t).
3. Use the lemma four times to obtain a **possibly degenerate** limiting square from parameter convergence.
4. Combine with a uniform lower bound to obtain a nondegenerate limit.
5. Add a counterexample/assumption audit explaining why (4)'s lower bound is not supplied by mere uniform convergence.
6. Only after that, attempt new geometric noncollapse statements.

## Literature to compare (not claims of novelty)

- B. Matschke, *A survey on the Square Peg Problem* (2014); https://www.math.u-bordeaux.fr/~bmatschke/SurveyOnSquarePeg06.pdf
- T. Tao, *An integration approach to the Toeplitz square peg problem* (2017); https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/an-integration-approach-to-thetoeplitz-square-peg-problem/68DBDBA1E287FF36E74BFE1A656D3E03
- G. R. Chambers, *On the square peg problem* (2022); https://arxiv.org/abs/2203.02613
- Greene–Lobb, work on square pegs between two graphs (2024); https://arxiv.org/abs/2407.07798
- Matschke, *On the Square Peg Problem and Its Relatives* (2022); https://pure.mpg.de/pubman/item/item_3398432_3/component/file_3398433/1001.0186.pdf

## Claim discipline

**Established by the repository:** conditional algebraic/topological lemmas as compiled by Lean.

**Established in cited literature:** positive results for various regularity classes, not arbitrary Jordan curves.

**Still open:** a proof that every Jordan curve inscribes a nondegenerate square.

**Research hypothesis:** a usable multiscale/topological boundary invariant might rule out total collapse. No such invariant has been constructed here.
