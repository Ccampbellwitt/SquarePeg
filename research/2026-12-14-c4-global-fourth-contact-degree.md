# C4-G — Global fourth-contact degree, with connected crossed-diagonal transport

2026-12-14. PAPER LEVEL. Main C4 priority, R4 retained separately. Uses the SAME opposite-exterior proper odd-degree component from collar-sweep-opposite-domain-degree.md, its absolute boundary charges from opposite-exterior-boundary-charge.md, and the signed midpoint homotopies from physical-opposite-degree-and-half-diagonal.md. It removes the zero-winding-label prerequisite for an essential fourth-contact relation, and upgrades the previous pointwise half-diagonal coverage to connected transport of genuine fourth contacts over prescribed interior regions. Neither the fourth point nor the shorter perpendicular chord is automatically an exact square completion. C4/ROOT OPEN.

## 1. The missing-diagonal phase has charge minus twice the original integer degree

Use the notation of the earlier opposite-exterior proper-degree construction: U is the connected oriented open component of genuine chords AB, both perpendicular completions C,D strictly exterior on U, S=cl U, L=S minus U. On L the genuine completion H and missing exterior completion Q are continuous, including coalescence A=B=H=Q at collapse. Let E denote the finite closed exterior, alpha_e:E->S^1 its degree-one phase extension. Alpha is its restriction to Gamma.

The previous absolute boundary charge calculation gives extensions to a neighborhood of L in S of the two phases
    F_H,A=alpha(H)/alpha(A),
    F_Q,A=alpha_e(Q)/alpha(A).
For every sufficiently large compact oriented subsurface W of U, their extensions have total boundary winding I and -I, respectively, for a fixed nonzero odd integer I (with the previously fixed orientation convention). Thus their quotient extends as well, and
    F_Q,H = alpha_e(Q)/alpha(H)
has total boundary winding -2I on those same boundary circles. In particular F_Q,H admits NO absolute continuous real lift on L. Indeed such a lift extends by Tietze to S and principal-corrects to a real lift of the extended phase near L; an exhaustion W with boundary in that neighborhood would have total winding zero, contradiction.

This uses the genuine original proper boundary, not a selected minimum-scale triple subcontinuum; the sign and magnitude of the charge are not asserted on every individual fixed-type piece. No assumption that the six genuine/missing winding indices vanish.

## 2. Transfer to an actual fourth-contact relation without any winding-label restriction

Define the compact relation
    R={(k,t): k in L, 0<=t<=1, X=H+t(Q-H) in Gamma}.
The phase G=alpha(X)/alpha(H) on R has no absolute lift. Suppose otherwise. Extend the real lift to L x [0,1] by Tietze and paste its exponential on the closed interior preimage with alpha_e(H+t(Q-H))/alpha(H) on the closed exterior preimage. They agree at every genuine contact. The resulting continuous circle homotopy is one at t=0 and F_Q,H at t=1. Covering homotopy lifting would give an absolute lift of F_Q,H on L, a contradiction.

Use the physical image (k,X) of R to avoid artificial t fibers at collapse. Its phase is likewise absolutely nonliftable, by pullback. Let R* be the compact closure of its subset X!=H, and Z*={X=H} intersect R*. The phase on R* admits NO real lift vanishing on Z*. Otherwise paste that lift with zero on the closed trivial-contact section X=H; those two closed sets cover the whole physical relation and agree on their overlap. This would contradict its absolute nonliftability. The assertion on R* is relative, not necessarily absolute.

By compact component extraction there is ONE compact connected component K4 of R* with no real lift zero on its own Z* subset. The standard proof uses Tietze extension and principal correction of any component lift, then a finite clopen refinement, preserving zero normalization near the closed coincidence subset. This is the exact type of relative obstruction used in minimal-essential-triple-scale.md, now on the actual genuine chord HX. Its image in genuine ordered chord space is essential relative to coincidence. At every nontrivial point of K4 the four points A,B,H,X are distinct and genuine: the only possible genuine contact equal to H is excluded by X!=H, and A,B are off the entire perpendicular line. X!=Q by square-freeness. At a trivial contact where the original triple does not collapse the two other original genuine vertices remain distinct. Such attachments are retained in the relative subset Z*, not silently identified with original collapse.

On the compact set with original triple noncollapsed one can lift locally, even at trivial X=H, by cutting the boundary at A: tau(A,X)-tau(A,H) is a real argument and is zero at X=H. More precisely this formula is continuous on the entire noncollapsed part of R*, where tau is the positive offset for distinct points. Thus K4 must contain an original triple collapse as well: if it did not, this cut would give the forbidden relative lift on all K4. No conclusion that all trivial X=H contacts are original collapse.

For M=max_L |AB|>0 we have the STRICT uniform bound
    max_K4 |HX| <= max_R |HX| < M.
At every noncollapsed triple |HX|<|HQ|=|AB| (Q exterior), while at original collapse it is zero; compactness gives the strict maximum bound. Thus this is an actual essential shorter perpendicular CHORD family with four genuine contacts at its nontrivial points, not just arbitrary chord shortening or an extra point on one selected winding stratum.

## 3. One connected actual four-contact incidence over every protected interior region

Apply the existing relative phase localization theorem (connected-leg-incidence-sweep.md) directly to K4 and its genuine endpoints H,X, with the relative coincidence subset Z*. For p in Omega the boundary angular phase beta_p=(Y-p)/|Y-p| differs from alpha by a jointly continuously liftable factor, so beta_p(X)/beta_p(H) retains the nonzero relative class. Its antipodal incidence is exactly p in (H,X).

For every compact nonempty connected P in Omega, there is therefore a single compact connected component of the incidence relation in K4 x P projecting onto ALL P. All witnesses are genuine four-contact configurations, with
    p in (H,X), X in (H,Q), HX perpendicular to AB,
    2 dist(P,Gamma) <= |HX| < |AB|,
    |AB|-|HX|=|XQ| >= mu_Gamma(sqrt(2) dist(P,Gamma))>0.
Here the original square side is |AB|/sqrt(2)>=sqrt(2)dist(P,Gamma), so fixed-scale clearance gives the last inequality. All four genuine contacts remain on the original Gamma. Compactness also protects their mutual separations on this incidence. This is a single connected four-contact relation covering an arbitrary prescribed interior region, not an assumption of simultaneous choices from separate witnesses. It does not force X to lie beyond the original center M(x) for every incidence point. HX may end before crossing AB.

## 4. Connected boundary leakage for the two signed midpoint homotopies

This strengthens the preceding physical-opposite-degree-and-half-diagonal theorem in the even-midpoint branch, where actual crossed chords are wanted. Let P be any nonempty compact connected subset of Omega disjoint from M(L), where M(x)=(A+B)/2 is the ordinary square center. The integer midpoint index J_p of U is defined there and constant on P by compact isolation and homotopy invariance. Use the earlier physical weighted phase map G_p and its two continuous homotopies G_{p,t}^{+},G_{p,t}^{-} on S, t in [0,1], to the length and inverse-length weights. In the notation of that note the total integer endpoint indices on U are
    I at t=0, epsilon J_p at t=1 for +,
    I at t=0, -epsilon J_p at t=1 for -.
Here I denotes the physical sum-map index; it may differ by a fixed orientation sign from the boundary phase charge convention in section 1. Only nonzero oddness and the signed comparison matter. In this section keep the convention of the physical-opposite-degree note.

For either homotopy whose difference of these indices is nonzero, define its compact boundary leakage relation
    B={(k,p,t) in L x P x [0,1]: G_{p,t}^{sign}(k)=0}.
It avoids t=0,1, uniformly over P: both endpoint maps are nonzero on L (the final one by p notin M(L)). It also avoids original collapse. We claim some single compact connected component of B projects onto ALL P.

Here is a relative integer-degree proof that does not treat L itself as a manifold. For a clopen V in B, choose disjoint isolating open neighborhoods of V and B minus V in S x P x [0,1], with disjoint closures. By compactness, there exists a neighborhood N of L in S such that ALL zeros over N x P x [0,1] are in those two neighborhoods, and the endpoint maps have no zeros there. Choose a compact oriented subsurface W of U with S minus int W contained in N; it exists by compact exhaustion, and contains every endpoint zero fiber over P. On the oriented cylinder surface boundary W x [0,1], localize the ordinary two-dimensional zero degree of G_{p,t}^{sign} to the compact zero subset in the neighborhood of V. Its complement is isolated by the other neighborhood. With product orientation dt then oriented boundary W, the total degree equals the winding on the t=1 boundary minus that on t=0, namely the difference of the two integer endpoint indices. The cylinder has no zero on its two end boundaries.

The localized integer is locally constant in p by compact isolation, then constant on connected P. It is independent of sufficiently large W. To verify the latter take two nested exhaustion subsurfaces W_a contained in int W_b; the oriented 3-manifold (W_b minus int W_a) x [0,1] lies over N and has no endpoint zeros. Its compact zero relation splits into the same two isolated pieces. Approximate the continuous two-coordinate map by a generic smooth transverse map on this compact 3-manifold with boundary (corners can be rounded away from the zeros); sufficiently close approximation and perturbation retain boundary nonvanishing at t endpoints and isolation of the two pieces. The selected transverse zero set is a compact oriented 1-manifold, whose oriented boundary count is zero. Its boundary points on the two cylinder surfaces compute the two localized degrees with opposite signs. This proves their equality; it uses standard oriented regular-value index theory and no smoothness of the original curve. For a different choice of isolating neighborhoods choose a sufficiently small common neighborhood of L where zeros lie in the intersections of the appropriate labels; compactness and independence of the exhaustion give the same localized index. This also handles comparisons of nonnested choices via a common larger exhaustion member.

These localized integers are additive under finite clopen partitions, by choosing a common sufficiently large W. If V misses a p0 fiber of B, sufficiently small localization near L ensures there are no zeros with that label at p0 (otherwise compactness would produce a point of V in that fiber). Hence its localized degree is zero. Total degree is the nonzero difference of endpoint indices. As in the earlier clopen degree transport, nested finite chain partitions select nested nonzero-degree blocks, each meeting every fiber, whose intersection is a compact connected component meeting every fiber. This establishes the claim. No assumed path in L or continuous selection of contact points.

If J_p is even, both differences are nonzero (indeed odd). If J_p is odd, at least one difference is nonzero because the two final indices are opposite and I!=0. In particular, whenever the inverse-length difference is nonzero, the selected connected leakage component has the exact geometry
    p in (M(k),Q(k)),
by the earlier strict boundary weight comparison. When the length difference is nonzero its connected leakage component has p in (H(k),M(k)). For even J_p these are two separately obtained connected families over the SAME P; they are not asserted to coincide.

## 5. Use the old fourth-contact theorem on the connected Q-side component

On the inverse-weight leakage component B_minus from section 4, p is strictly between M and Q, p interior and Q strictly exterior. The signed distance along the segment p->Q starts positive and ends negative. The compact B_minus and fixed P give uniform endpoint separation from zero. Its genuine zero relation has odd scalar degree, so the old clopen contact transport gives a single compact connected relation projecting onto all B_minus (including all P). Write X for its physical contact. Then at every point
    M in (H,X), p in (M,X), X in (p,Q),
    A,B,H,X all genuine and distinct,
    AB and HX cross transversely and perpendicularly,
    0<|HX|<|AB|.
In normalized square coordinates A=(-a,0), B=(a,0), H=(0,a), Q=(0,-a), X=(0,-z), one has 0<z<a and
    |AX|=|BX|=sqrt(a²+z²) < |AH|=sqrt(2)a,
    |AB|-|HX|=a-z=|XQ|.
This strengthens the previous pointwise Q-side witnesses and provides an ACTUAL connected crossed-four-contact continuum over P. The length gap is protected by the same fixed-curve square clearance. For a point p in M(L) the earlier center witness similarly provides a genuine X on (p,Q), but we do not infer connected continuation across M(L) from the above degree argument.

The earlier crossed-return parity theorem applies whenever the genuine boundary order supplies disjoint return arcs with alternating geometric endpoints; the mere fact of perpendicular chord crossing is not enough to assert that particular order. No extra winding label is silently imposed. The Q-side component need not be essential relative to collapse (it is protected from collapse on P); do not identify it with the essential K4 from section 2 without a further comparison. On K4 the opposite-diagonal phase is essential, but the position of X relative to M is not fixed.

## 6. Exact next step — use the fourth point rather than just count it

For every nontrivial point of K4 (and on the connected Q-side relation) the square with genuine diagonal HX is the homothetic original square about H with parameter t=|HX|/|AB| strictly between 0 and 1. Its two missing completions are
    A'=H+t(A-H), B'=H+t(B-H).
If either completion is genuine on a subcontinuum retaining the HX phase obstruction, this produces actual smaller exact triples with diagonal <=max_K4|HX|<max_L|AB|, and the usual subtraction of the two smaller leg lifts transfers essentiality to at least one smaller triple. If both completions are genuine at any nontrivial configuration, the conjecture is proved. This is the precise contact-inheritance implication from the existing minimum-scale framework, applied to the new all-label essential fourth-contact family. It would be a descent below the full proper-boundary cap, not automatically below the global minimum M_* (which need not equal that cap).

The remaining obligation is to force this actual completion inheritance on the essential relation or match the two protected half-diagonal families so a fourth SQUARE vertex is genuine, or contradict the proper degree. Our earlier convex polygon/ellipse local countermodels still apply, so finite local contact and winding data alone do not force A' or B'. The nonzero global missing-diagonal charge and the connected crossed-contact transport are new inputs for the matching step. No smaller essential exact-triple family or square has been obtained in this note. The opposite-interior branch remains separate. No redundant scalar-only Lean lemma; substantive topology paper-level. C4/ROOT OPEN; R4 separate.
