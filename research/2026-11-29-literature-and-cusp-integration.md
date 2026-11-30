# Literature correction and integrated local cusp argument (2026-11-29)

## Scope correction

Asano and Ike, *The Rectifiable Rectangular Peg Problem*, arXiv:2412.21057v4, revised 2026-11-11, Theorem 1.3 and Corollaries 1.4/5.9, give rectangle existence for all rectifiable Jordan curves, including curves with finite total curvature and reversal cusps. https://arxiv.org/html/2412.21057v4

Li and Pan, *Rectangular Pegs on Jordan Curves of Finite p-Variation*, arXiv:2609.04918, 2026-09-04, Theorem 1.1, extend the conclusion to finite p-variation for 1 <= p < 2. https://arxiv.org/abs/2609.04918

Asano and Ike, *Liouville regular Jordan curves*, arXiv:2609.11598, give additional local variation and conformal-map criteria. https://arxiv.org/abs/2609.11598

Greene and Lobb, *Jordan curves inscribe a positive measure of rectangles*, arXiv:2604.17116, give a positive-measure set of attainable diagonal angles for arbitrary Jordan curves; positive measure does not ensure inclusion of pi/2. https://arxiv.org/abs/2604.17116

These are literature results, not verified Lean declarations here. We have not independently refereed these preprints. Ordinary square existence for FTC is not a novel target. The manuscript's cyclically ordered square claim and elementary proof via local index cancellation should be distinguished from unrestricted rectangle existence; no claim of novelty for cyclic order is made until the literature is checked specifically for that condition.

## Consolidated local theorem (paper proof using standard mod-2 degree)

Let an oriented Jordan curve have a cusp neighborhood consisting of ordered graphs f>g on (0,R), with common endpoint and global extensions of Lipschitz constant at most 1/2. Let L(a) be the unique fixed contact width, continuous and positive on [A,B] with 0<A<B<R/3. Define D(a)=f(a+L(a))-L(a)-g(a+L(a)+f(a+L(a))-f(a)). Assume D(A),D(B)>0. Then the mod-2 local zero index of the cyclic square section for configurations lying wholly in the graph chart with upper-left coordinate a in (A,B) is zero. This assumes the standard local degree/index construction for sections with compact zero sets; it does not assume the desired cancellation as a black-box axiom.

### 1. Exhaustion of cyclic zeros

No three square vertices lie on a graph of Lipschitz constant <1: among any three square vertices one vertex is adjacent to both of the others, producing two perpendicular chords. Both chords would lie in the horizontal double cone |dy|<=|dx|/2, which cannot contain two perpendicular nonzero vectors. A square through the cusp tip is impossible since all other chart points lie in the forward cone |dy|<=dx/2 relative to the tip; two perpendicular sides cannot fit there.

Thus there are exactly two vertices on each branch. Since the square is cyclically ordered along the curve, the upper pair is adjacent and the lower pair adjacent. Orient the local cyclic labels as P,Q,R,S with P,Q on the upper branch from smaller to larger abscissa. If necessary reverse the curve orientation in this chart; mod-2 degree does not depend on orientation. Write P=(a,f(a)), Q=(a+l,f(a+l)), l>0, q=f(a+l)-f(a). The counterclockwise choice for S gives abscissa a-q and ordinate f(a)+l. But g(a-q)<=g(a)+|q|/2<f(a)+l since |q|<=l/2. Hence only the clockwise choice can be a square. It has S=(a+q,f(a)-l), R=(a+l+q,f(a+l)-l). The first contact forces l=L(a), and the second forces D(a)=0. Conversely these equations give a genuine square in the chart by confinement. In particular the full zero set is a closed subset of the continuous graph of L over [A,B], with endpoints excluded, hence compact.

### 2. Explicit configuration chart

Use horizontal coordinates (a,d,b,c) for P,Q,S,R, respectively, with 0<a<d<R and 0<b<c<R. The two graph maps have continuous inverses given by first projection. The four distinct graph points give a unique representative of each cyclic orbit: start at the upper vertex with smaller abscissa, follow the chosen orientation. More explicitly the quotient restricted to this open label region is a homeomorphism onto its image: its four cyclic translates are pairwise disjoint open label regions, so saturation of any open subset is open. Reversing orientation if necessary is a homeomorphism of the cyclic configuration spaces.

The coordinate change to (a,w,u,v) is
  l=d-a; w=l-L(a); q=f(d)-f(a);
  u=b-a-q; v=c-a-l-q.
Its explicit inverse is d=a+L(a)+w, b=a+q+u, c=d+q+v, where q=f(d)-f(a). Both maps are continuous.

By contact confinement and compactness the six margins in PR 64 are uniformly positive; take eta smaller than one fifth of their minimum. PR 63 supplies the pointwise estimates in the centered box; strict graph separation supplies distinctness across branches. Thus the closed box [A,B] x [-eta,eta]^3 is inside the chart, and all zeros in the specified cusp region are in its interior. The box can be chosen so that the clockwise residual X satisfies |X|^2<|U|^2 everywhere. No appeal to isolated or transverse zeros is needed.

### 3. Explicit global-to-zero-free deformation

In the above chart put U=(l,q), J clockwise, X=S-P-JU=(u,g(b)-f(a)+l), Y=R-Q-JU=(v,g(c)-f(d)+l). The global section, in the local cyclic trivialization, is (Y-X,E,O), where E is the difference of squared diagonal norms and O their dot product.

First keep Y-X fixed and replace Y in the diagonal terms by X+s(Y-X), s going from 1 to 0. On zeros Y=X, so no zero set changes. At s=0 the diagonal terms are exactly E=4 U dot X and O=2 JU dot X+|X|^2. Next multiply the quadratic term by t decreasing from 1 to 0. If both diagonal terms vanish, the identity
  |X|^2(4|U|^2-t^2|X|^2)=0
and the strict small-residual inequality force X=0; then Y=0. This establishes zero preservation on the whole box for both legs.

The remaining linear comparison A(U) sends (Xx,Xy,Yx,Yy) to (Yx-Xx,Yy-Xy,4 U dot X,2 JU dot X). Its determinant is -8|U|^2. The side has l>0; deform U to (1,0) through ((1-s)l+s,(1-s)q). The comparison stays invertible. The resulting fixed invertible map A(1,0) acts on the local residual (up to the fixed permutation to (u,v,first vertical,second vertical)).

The centered contact homotopy of PR 59, and boundary-safe second homotopy of PR 60, now deform the local residual to (u,v,w,-1). Composing both homotopies with the fixed invertible comparison and permutation yields an explicit boundary-nonvanishing deformation of the original global section on the box to a zero-free map. Consequently its local mod-2 degree is zero by the ordinary homotopy and zero-free properties. Excision transfers the value to the cusp region because every zero there belongs to the box interior. The construction avoids needing to prove a separate variable-matrix degree-invariance theorem.

### 4. Formal and paper status

PRs 55–62 contain Lean-certified supporting results on main; 63–64 are pending CI when this note is prepared. The local theorem above is an integrated paper-level argument, not a Lean proof of a topological index theorem. Outstanding formal obligations include chart homeomorphism/quotient, compactness and excision, concatenation of homotopies, and the general local-degree infrastructure. The FTC representation and global polygonal parity remain independent integrations. All cited preprints remain external dependencies rather than new repository proofs.

## Forward research

Preserve and complete the elementary cyclic-order proof as a separate track. Do not spend the entire project proving an already established unrestricted FTC existence statement.

The genuinely open general target requires handling curves beyond the recent rectifiable and variation criteria, not merely adding more finite-curvature lemmas. Study the exact limitations of Liouville regularity and spectral-angle bounds; neither should be assumed universal. A possible independent target for our approach is a family-dependent exclusion of degeneration for an exhaustion of singular regions, or a rigorous replacement for finite additivity when infinitely many exceptional regions accumulate. The current finite-cusp proof gives neither result; no claim of a solution.
