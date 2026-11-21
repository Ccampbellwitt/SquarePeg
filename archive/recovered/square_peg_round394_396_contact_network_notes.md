# Square Peg Conjecture — Rounds 394–396: Contact-network cobordism and two spanning polarities

**Date:** 20 October 2026. **Status:** General mathematical deductions from topological degree, applied conditionally to the hypothetical square-free Jordan curve. No proof of the unrestricted conjecture. The explicit polynomial examples below are not realized as complete Jordan-curve square-completion maps.

## I. Orientation law on arbitrary (not necessarily monotone) contact networks

Take a compact oriented planar domain \(\overline\Omega\subset\mathbb R^2\), with coordinates \((x,u)\) and orientation \(dx\wedge du\). Let \(F=(X,Y)\in C^1(\overline\Omega,\mathbb R^2)\). Assume \(F\ne0\) on \(\partial\Omega\); \(0\) is a regular value of \(X\); and \(X^{-1}(0)\) meets \(\partial\Omega\) transversely. Set \(M=X^{-1}(0)\cap\overline\Omega\). It is a compact, oriented 1-manifold (a union of arcs and circles). Give it the tangent orientation
\[
T=(-X_u,X_x).
\]
Along \(M\), we have \(\nabla Y\cdot T=\det DF\). At any transverse zero of \(Y|_M\), the sign of this derivative is exactly the local Brouwer-degree sign of \(F\). The oriented number of such zeros of a function on an oriented compact 1-manifold is determined by its signs on arc endpoints:
\[
\boxed{\deg(F,\Omega,0)=\frac12\sum_{C\subset M\ \mathrm{arc}}\left(\operatorname{sgn}Y(C_{\mathrm{exit}})-\operatorname{sgn}Y(C_{\mathrm{entry}})\right).}\tag{1}
\]
Each circle contributes zero, because there are no endpoints and signed zeros cancel. Formula (1) remains valid when \(Y|_M\) has nontransverse zeros by degree stability and generic perturbation of \(Y\) supported in the interior. Folds in the projection of \(M\) onto the \(x\) or \(u\) axis do not affect the proof. Internal cuts of \(\Omega\) contribute twice with opposing boundary orientations and telescope automatically.

For the square-completion map, take \(a=\gamma(t)\), \(b=\gamma(t+\delta)\), \(c=a+J(b-a)\), \(d=b+J(b-a)\), and \(X=f(c),Y=f(d)\), with \(f<0\) inside the Jordan domain and \(f>0\) outside. The \(X=0\) network is exactly the family of three-point contacts (two chord endpoints and the first completed corner on the curve). Its endpoint contributions measure where a fourth-corner polarity enters or exits a contact region. Global degrees require actual parameter-domain and orientation conventions; local coordinate formulas alone never prove a universal matching law.

### Independent polynomial checks

All tests use \(\Omega=(-1,1.3)\times(-0.9,0.9)\). Their analytic degrees follow from (1). Numerical winding of the *target-map boundary* is an independent diagnostic only (not an interval certificate):

1. **Fold, odd:** \(X=x-u^2\), \(Y=u-1/4\). The contact parabola has a fold in its projection to \(x\), but its oriented \(Y\) runs from negative to positive: degree \(+1\).
2. **Fold, even:** \(X=x-u^2\), \(Y=u^2-1/4\). The defect has the same positive sign at both contact endpoints: degree \(0\).
3. **Closed contact oval:** \(X=x^2+u^2-9/25\), \(Y=u-1/4\). The compact contact circle has no endpoints: degree \(0\).
4. **Fold plus closed oval:** \(X=(x-u^2)((x+1/2)^2+u^2-1/25)\), \(Y=u-1/4\). The disjoint oval contributes \(0\) and the folded component contributes \(+1\), yielding total degree \(+1\).

The full formulas and independent boundary-winding diagnostics are reproducible in `square_peg_round394_396_contact_network.py`. No four-point squares are counted.

## II. A spanning-contact theorem that does not assume smoothness

**Theorem (two-ended spanning-contact continuum).** Let \(A=[a,b]\times S^1\), \(0<a<b<1\), and \(G:A\to\mathbb R^2\setminus\{0\}\) be continuous. Suppose the winding \(k=\deg(G(\delta,\cdot)/|G(\delta,\cdot)|)\) is nonzero (necessarily independent of \(\delta\)). For **every** prescribed point \(p\in S^1\), the set
\[
\{(\delta,t)\in A:G(\delta,t)/|G(\delta,t)|=p\}
\]
contains a nonempty compact connected subset meeting both boundary circles \(\{a\}\times S^1\) and \(\{b\}\times S^1\).

**Proof.** Write \(H=G/|G|\). Uniformly approximate \(H\) by smooth circle-valued maps \(H_n\) such that \(p\) is a regular value in the interior and on the boundary circles (smooth approximation plus transversality). The approximants are homotopic to \(H\), so each has the same nonzero degree \(k\) on every horizontal parameter circle. The inverse image \(M_n=H_n^{-1}(p)\) is a compact properly embedded 1-manifold in the annulus. Its signed intersection with a horizontal circle is \(k\). A circle component or an arc with both endpoints on the same boundary has algebraic intersection zero with every horizontal cross-section. Thus at least one arc in \(M_n\) connects the two distinct boundary circles. Choose such a compact connected arc \(C_n\). By compactness of nonempty compact subsets of a compact metric space in the Hausdorff metric, pass to a convergent subsequence. The limit \(C\) is compact and connected, meets both boundary circles, and belongs to \(H^{-1}(p)\) by uniform convergence. QED.

For the *square-completion* map of a hypothetical square-free Jordan curve \(\gamma\), Hugelmeyer (arXiv:2301.01340) proves that \(k\) is odd on the ordered-pair cylinder. Take
\[
p_+=(0,1),\qquad p_-=(0,-1).
\]
The theorem forces **two disjoint spanning continua, in every compact separation annulus** \([a,b]\times S^1\):
\[
C_+\subset\{f(c)=0,\ f(d)>0\},\qquad C_-\subset\{f(c)=0,\ f(d)<0\}.
\]
Every point on either continuum is a nondegenerate right-isosceles triangle contact (chord endpoints \(a,b\) and completed corner \(c\) on the Jordan curve); its fourth corner remains outside for \(C_+\) and inside for \(C_-\).

This is much stronger than the earlier statement that both types of contact merely exist **at each fixed separation**: each type has a connected presence across an entire interval of scales, even with a nowhere differentiable Jordan curve. It does not assert that a **single** connected continuum spans the entire open cylinder \((0,1)\times S^1\) for an arbitrary continuous curve; that additional noncompact passage requires care.

The theorem is an application of standard topological degree and level-set separation; it is not a new solution of Toeplitz's conjecture or necessarily new in the literature.

## III. A new global label: cyclic order of the contact triangle

For an actual Jordan curve, three-point contacts carry an additional discrete label not present in an arbitrary planar contact map. If \(c=a+J(b-a)\in C\), set \(s=\gamma^{-1}(c)\in S^1\) and let \(\lambda=(s-t)\pmod1\in(0,1)\), with \(b=\gamma(t+\delta)\) and \(0<\delta<1\). The three vertices are pairwise distinct for every nonzero chord, hence \(\lambda\ne\delta\) and \(\lambda\ne0\). The cyclic-order label
\[
\boxed{\omega(\delta,t)=\begin{cases}+1,&\delta<\lambda<1\quad(\text{boundary order }a,b,c),\\-1,&0<\lambda<\delta\quad(\text{boundary order }a,c,b)\end{cases}}
\]
is locally constant throughout the three-point-contact set. Indeed, the inverse of a Jordan parametrization is continuous and the inequality cannot change without a collision of distinct triangle vertices. It is therefore **constant on each connected spanning contact continuum** \(C_+\) or \(C_-\).

This supplies a geometric *braid/order label* beyond the contact polarity. The two spanning continua from Section II each carry one fixed order label, although the labels need not be equal and need not determine the polarity. It narrows the next research question: can the two disjoint, order-labeled contact continua be continued toward both ends of the cylinder compatibly with the rigid right-isosceles relation and Jordan separation?

The result is rigorous but does not itself constrain the possible pair \((\omega(C_+),\omega(C_-))\) enough to yield a contradiction. Any proposed endpoint-order impossibility needs an independent proof; an abstract degree-one map has disjoint spanning polarity lines and therefore refutes a **pure topology** obstruction.

## III. Why this still does not finish the conjecture

Two disjoint spanning contact continua are topologically possible. The abstract zero-free map
\[
H(\delta,t)=\exp\{2\pi i(t+0.2\sin2\pi\delta)\}
\]
has winding \(+1\) at every separation, and its level sets for \(p_\pm\) are two disjoint curves running from \(\delta=0\) to \(\delta=1\). The generated plot `square_peg_round395_two_polarity_spanning.png` illustrates this. **This abstract map is NOT known to arise from completing squares on a Jordan curve.** It shows only that topology and oriented endpoint matching cannot themselves exclude the required two families.

The missing geometric law must exploit rigid square completion and the *boundary order of four derived locations*, rather than contact-network topology alone. A possible target is a **nonbraiding / interlacing obstruction** for the two spanning triangle-contact continua under the map
\[
(a,b)\mapsto(a+J(b-a),\ b+J(b-a)).
\]
One would need to show those continua cannot coexist for a Jordan curve without causing a simultaneous boundary contact somewhere. Neither the present theorem nor numerical double-spiral results prove this.

### Further technical precision

- The degree depends on the actual parameter-domain orientation. For the examples, \((x,u)\) carries \(dx\wedge du\). Reordering source or target coordinates reverses degree.
- A different continuous signed boundary function \(f\) with the same inside/outside sign changes does not change the zero-free degree; a sign-preserving linear homotopy of the two components connects the maps.
- Contact-network components may fold; closed components have zero *total* degree, not necessarily no three-point contacts.
- The spanning-contact theorem uses only continuity of \(G\) and nonzero winding. It makes no claim about the local smoothness or local connectedness of the actual contact sets.
- Polynomial test targets are analytical stress tests, **not constructions of square-free Jordan curves**.

## IV. Concrete next task

Derive a **Jordan-order constraint** on the relative winding and placement of the two spanning polarities when \(\delta\) tends to the same endpoint. Test it on the explicit double spiral using bounded positive-separation annuli and **certified** contact-region computations. The obstacle is the same one identified in Rounds 385–389: both families may escape to the degenerate diagonal, and no universal no-escape theorem has yet been established.

Sources: Cole Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths*, arXiv:2301.01340; Greene–Lobb, *Square pegs between two graphs*, Comment. Math. Helv. 2026. Unrestricted square peg conjecture open as of October 2026.