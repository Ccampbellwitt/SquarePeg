# C4-G: Opposite-exterior boundary charge — remove the zero missing-edge obstruction on the full proper-degree boundary

2026-12-14. PAPER LEVEL, conditional on the proper opposite-domain degree construction and its boundary extension. This revisits the original essential exact-triple mechanism instead of introducing a new extremal problem. C4/ROOT OPEN. Main result: if the opposite side is exterior, BOTH missing-adjacent phases are absolutely nonliftable on the entire boundary of the odd-degree proper component. This was not a premise in the prior exterior-edge contact-pasting branch. It does not exclude the zero missing-edge class on an arbitrary selected or minimum-scale triple subcontinuum.

## 1. Boundary index conservation using the SAME proper-degree component

Retain the connected orientable open genuine chord component U of odd proper degree H_D:U->D from collar-sweep-opposite-domain-degree.md, in the case D is the exterior complementary disk on the sphere (the selected gate sign is interior). Write S=cl U in the compact genuine chord space and L=S minus U. Use the ordering A,B by h>0, which extends to noncollapsed points of S; at collapse both endpoint maps agree and extend continuously. The perpendicular completions C,D' are continuous finite physical points on S. Both belong to the finite closed exterior E=R² minus Omega on all of S, by closure. On L, the continuous boundary value H of H_D is the unique genuine completion at noncollapse, and Q=C+D'-H is the missing exterior completion. At collapse all four vertices agree. This is precisely the earlier proper-map boundary estimate; no new continuous choice of a contact is being assumed.

Let alpha_e:E->S¹ be the finite-exterior boundary phase extension, not an extension to infinity. For V=A or B define on L
    F_H,V=alpha(H)/alpha(V),
    F_Q,V=alpha_e(Q)/alpha(V).
On ALL S define the continuous circle map
    G_V=alpha_e(C)alpha_e(D')/alpha(V)^2.
It is defined even if the hyperbolic midpoint H_D reaches infinity: C,D' themselves are finite square completions of compact genuine endpoints. On L, where the unordered completion pair is {H,Q}, including coincidence at collapse, there is the exact equality
    F_H,V * F_Q,V = G_V|L.

Choose a disk chart for the exterior disk on the sphere. Near its boundary use the radial retraction phase rho of opposite-boundary-phase-obstruction.md. The phase F_H,V extends to a neighborhood of L in S via rho(H_D)/alpha(V); call this extension Ftilde_H,V. Therefore F_Q,V extends to the SAME neighborhood as
    Ftilde_Q,V = G_V / Ftilde_H,V.
This formula does not select Q in the interior of U. The product identity holds on the neighborhood itself.

Take a sufficiently large compact oriented subsurface W of U containing in its interior the entire inverse image of the disk of chart radius 1/2 and the compact complement in S of the neighborhood of L. Such subsurfaces exist by compact exhaustion of an open surface. Its oriented boundary lies in the phase extension neighborhood. By the proper-degree boundary formula in opposite-boundary-phase-obstruction.md,
    sum over boundary circles c of deg(Ftilde_H,V|c) = epsilon * deg(H_D) =: I,
where epsilon is the degree sign of the boundary coordinate chart and I is a fixed nonzero odd integer. The contribution of alpha(V) vanishes because it extends over W. In contrast, G_V extends to all of W, so its total boundary winding is zero. Additivity of circle winding in the exact product gives
    sum over c of deg(Ftilde_Q,V|c) = -I.
This is the same nonzero integer for V=A and B. It is an absolute winding calculation, not just a relative lifting obstruction.

Suppose F_Q,V on L had a continuous real lift. Extend that real lift to S by Tietze, and principal-correct it on a sufficiently small neighborhood of L to lift Ftilde_Q,V there. Then choose W containing the compact complement of the smaller neighborhood and the proper central fiber. The sum of its boundary degrees would be zero, contradicting -I. Consequently BOTH F_Q,A and F_Q,B on L admit NO continuous real lift, even without imposing normalization at collapse. This proves that the zero missing-edge class cannot hold globally on the actual proper-degree boundary in the selected-interior/opposite-exterior branch. In particular, it is not necessary to hope that an additional nonzero missing-edge hypothesis holds on that full boundary.

This is a global identity: individual boundary components or fixed-label continua can carry different winding contributions. It does NOT follow that a particular minimizing essential leg continuum has a nonzero missing-edge class, or that F_H,V and F_Q,V have opposite classes on every compact subset. G_V extends to S, but it need not have a real lift on S.

## 2. Direct absolute phase transfer along the two missing edges

Apply the contact-pasting theorem to the ENTIRE compact L, V=A or B and Q exterior. Along the continuous straight path from V to Q (constant at collapse), the genuine contact relation
    R_V={(x,t):x in L, 0<=t<=1, X=V+t(Q-V) in Gamma}
is compact. Its genuine phase alpha(X)/alpha(V) cannot have ANY continuous real lift, without imposing zero normalization at collapse. Indeed a hypothetical lift on R_V extends as a real function over L x [0,1] by Tietze. Paste its exponential on the preimage of the closed interior with alpha_e(path)/alpha(V) on the exterior preimage. The result is a continuous homotopy from the constant 1 to F_Q,V. Covering homotopy lifting starting at real zero would give an absolute real lift of F_Q,V, contradiction. A hypothesized contact lift need not be zero at collapse for this absolute version; its exponential there is one.

Compact connected-component extraction thus gives an absolutely nonliftable compact connected genuine chord family for each V separately. Let s_max=max_L |AB|/sqrt(2)>0. At every noncollapsed triple X on the straight missing edge is distinct from Q, so |VX|<s=|AB|/sqrt(2). At collapse |VX|=0. By compactness the maximum contact chord length on R_V is STRICTLY below s_max. Hence
    m_* < s_max = max_L |AB|/sqrt(2).
This is unconditional WITHIN the opposite-exterior proper-degree branch, rather than conditional on a chosen minimizing triple's missing-edge class. The two genuine contact families can differ; no simultaneous contact choices or smaller exact triple are asserted. The same absolute phase transfer works for the minor quarter-circle path V->Q, and its strict length bound follows as in essential-subedge-contact-pasting.md.

In the previously surviving no-short-triple branch with a genuine exchange separator avoiding all exact triple diagonals, the canonical separator-complement argument lifts the genuine diagonal phase alpha(B)/alpha(A) on L, normalized at collapse. Thus F_Q,A/F_Q,B has a real lift on L. Component extraction for one missing phase gives a single compact connected component on which BOTH missing-edge phases are absolutely nonliftable. This conclusion about a common component does not require the H leg phase to be absolutely nonliftable on that same component.

## 3. Fixed-type refinement and the exact limit of this result

One may split F_Q,V into factors supported on the locally constant noncollapsed fixed triple type, or combined type and winding label (six integers), with value one elsewhere. Each factor is continuous at collapse because F_Q,V=1 there. For a small open phase arc about one the compact set of points with F_Q,V outside that arc avoids collapse, so only finitely many labels occur there. The quotient after removing those finitely many factors has a principal lift. At least one selected factor therefore has no absolute lift on L. If F_Q,V on the closure of that stratum had a real lift normalized to zero at collapse, pasting by zero would lift its factor on L. Hence some connected component of that closure retains the relative missing-edge obstruction, with fixed type and winding label. This uses the previous compact component extraction; it does not prove that the uncorrected F_H,V on that same stratum is essential.

In particular, for the original opposite-exterior proper-degree boundary, research need not spend further effort proving that every missing-adjacent edge phase can vanish on the full boundary. That possibility is excluded by the odd proper degree. A one-sided collapse with both missing classes zero on an individually selected essential leg family remains a legitimate mathematical possibility; the previous reductions for such families are preserved. The interior-opposite-domain branch cannot use this finite-exterior argument because its missing Q is strictly interior.

## 4. The closing implication is unchanged

Actual strict shortening of genuine chords has now been obtained directly from an absolute boundary winding identity. But these are chords, not exact three-contact square configurations. At a returned chord VX, neither perpendicular completion is guaranteed genuine. This is exactly the unresolved contact-inheritance step identified in minimal-essential-triple-scale.md. A proof needs either an essential family of ACTUAL shorter triples (with its relative obstruction), an actual fourth square vertex at a positive scale, or a contradiction to the existence of the proper-degree boundary. Do not count additional chords or the existence of a selected-sign triple as closing C4. This update introduces no new conjectural extremal scale and adds no scalar Lean certificate: the substantive new assertion is the topological boundary index calculation, which remains paper-level. C4/ROOT OPEN.
