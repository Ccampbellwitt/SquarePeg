# Square Peg research — Round 283–285: relative parity flux at a spiral tip

*Research note, October 19, 2026. This does not prove the unrestricted Square Peg Conjecture.*

## The rigorous setup

Let \(C\) be a Jordan curve with a marked boundary point \(p\), and let \(U_m\subset U_n\) be open disks about \(p\). Suppose \(\Gamma_n,\Gamma_m\) are **generic smooth Jordan curves** with finite, transverse type-I square sets, and their oriented portions outside the respective disks match \(C\) exactly. (Equivalently, \(\Gamma_n\) and \(\Gamma_m\) agree outside \(U_n\), and \(\Gamma_m\) agrees with \(C\) outside \(U_m\).) We count geometrically distinct type-I squares, not cyclic relabelings.

The assumptions are not automatic for our **raw** double spiral, which has corners where its outer connecting segment meets the spiral strands. To apply the smooth odd-parity theorem literally, those corners must first be smoothed in a common, fixed way; one must also recheck any original-curve claims that depend on the unsmoothed connector. The algebra below is a conditional theorem for the correctly regularized setup, not a claim that the raw curve already satisfies smoothness.

Define

\[
 a_j = \#\{\text{type-I squares }Q\subset\Gamma_j: V(Q)\cap U_j\ne\varnothing\}\pmod 2.
\]

Let \(F_{n,m}\) be the number modulo two of type-I squares on \(C\) with at least one vertex in \(U_n\) and **all** vertices outside \(U_m\). The required square counts are finite since the sets avoiding \(U_m\) coincide with a subset of the finite generic square set on \(\Gamma_m\).

**Parity-flux transport law:**

\[
\boxed{a_n+a_m=F_{n,m}\pmod 2.}
\]

**Proof:** Generic smooth curves have odd total type-I square count. The two capped curves agree outside \(U_n\), hence they have the same number modulo two of squares with all vertices outside \(U_n\). Their counts of squares touching \(U_n\) are therefore equal mod two. Partition the squares of \(\Gamma_m\) touching \(U_n\) into those touching \(U_m\) and those avoiding \(U_m\). The first portion gives \(a_m\). In the second, all vertices lie on unchanged pieces of \(C\), so it gives exactly \(F_{n,m}\). QED.

For three nested caps \(U_\ell\subset U_m\subset U_n\), the spatial shell sets partition and therefore

\[
\boxed{F_{n,\ell}=F_{n,m}+F_{m,\ell}\pmod2.}
\]

In particular, the parity charges stabilize for all sufficiently deep caps **if and only if** all sufficiently deep shell fluxes vanish mod two. This equivalence is purely topological bookkeeping; it does not assert the shell fluxes vanish for arbitrary Jordan curves.

## Consequence for a hypothetical square-free singular curve

If \(C\) contains **no** nondegenerate inscribed square at all, then \(F_{n,m}=0\), so \(a_n=a_m\) for every admissible pair of caps. Moreover, every square on a generic cap \(\Gamma_n\) must touch \(U_n\), because any square avoiding the cap would lie on \(C\), contrary to the assumption. The total generic type-I parity is odd, hence

\[
\boxed{a_n=1\quad\text{for all admissible }n.}
\]

Thus a hypothetical square-free curve with a single isolated singularity would carry a **stable odd local parity charge** under such caps. This is a *necessary condition* for a counterexample, not a contradiction: ruling out this stable odd charge requires an additional theorem. In particular, the earlier hope that shrinking-square parity must always cancel evenly is an unproved assertion and cannot be used in a general proof.

## Quantitative scale diagnostic for the known AABB spiral branch

For the original explicitly parameterized double spiral, the previously interval-verified branch has vertices \(A(t_0), A(t_1), B(t_2), B(t_3)\) and, as the turn index grows,

\[
 |z_j| \sim \frac1{\log k},\qquad
 s_k\sim\frac{\sqrt2}{\log k}.
\]

Consequently, on this **one tracked branch**,

\[
\boxed{\frac{s_k}{\min_j|z_j|}\longrightarrow\sqrt2.}
\]

That is a spatial/side-length scale relation. It does **not** imply the same relation for every spiral square or give complete local parity.

## Sample shell test (not exhaustive)

The companion script reads 79 previously verified AABB roots and 6 roots of the AAAB/ABBB types. For radial cutoffs \(r_n=q(2\pi n)\), it counts the **selected** roots satisfying \(r_m\le\min_j|z_j|<r_n\). These are examples of shell-crossing squares, **not a complete count** of all squares. It verifies the additivity identity for this sample. The shell parity of the complete geometric solution set remains undetermined.

## Correct remaining proof target

A universal local parity cancellation theorem would have to prove that an arbitrary Jordan singularity cannot support the stable odd local charge predicted above for a hypothetical square-free limit. The double spiral demonstrates why merely counting a selected infinite branch, or claiming that small geometry has zero winding, cannot establish this. One would need a boundary-sensitive invariant (possibly including the known square-envelope obstruction) that controls the complete configuration-space zero set near the degenerate diagonal.

## Background references

- Cantarella, Denne, McCleary, *Configuration Spaces, Multijet Transversality, and the Square-Peg Problem* (arXiv:2103.07506).
- Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths* (arXiv:2301.01340).
- Li and Pan, *Rectangular Pegs on Jordan Curves of Finite p-Variation* (arXiv:2609.04918).