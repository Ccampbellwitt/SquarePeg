# C4-G: Minimum-chord exterior lens obstruction

2026-12-14. PAPER LEVEL. This is an independent consequence of the attained essential chord minimum on a fixed Jordan curve. It does not rely on the unverified proper opposite-side degree theorem for existence of the chord minimum, and is compatible with curves having squares. Application to C4's square-free hypothesis is conditional on the remaining geometric forcing step. C4/ROOT OPEN.

## 1. The chord minimum exists for every Jordan curve

Let Γ be a positively parametrized Jordan curve, Ω its interior, E=R²\Ω the finite closed exterior, and α:Γ→S¹ its boundary coordinate. For ordered genuine chords define F(A,B)=α(B)/α(A), Z={A=B}. A compact connected chord family is essential if F has no continuous real lift vanishing on its own diagonal subset. The family {A0}×Γ is essential since its phase has degree one on that circle. Therefore the minimum m_* of maximal chord length over essential compact connected families exists and is positive: the compact Hausdorff-limit argument in minimal-essential-triple-scale.md applies verbatim to Γ², with angular incidence giving m_*≥2r_*>0. Neither the essential triple existence nor square-freeness is required for this assertion. In particular the compact chord sublevel S_d={(A,B)∈Γ²:|A−B|≤d} has a relative real lift l_d of F for every d<m_*. Otherwise the compact component extraction produces a smaller essential continuum.

Fix a minimizing essential chord family K and a number d strictly between m_*/√2 and m_*. The use of d>m_*/√2 places the perpendicular completions strictly inside the common lens below. The proof also works for d=m_*/√2.

## 2. A genuine lift on the entire pointed disk bundle, with exact exterior phase

Extend α to α_e:E→S¹ by a global Schoenflies coordinate and radial retraction (finite exterior only). Consider the compact space
    W_d={(A,Y): A∈Γ, Y∈R², |Y−A|≤d}.
Its closed subspace Y∈Γ is exactly S_d. Extend l_d continuously from S_d to all W_d by Tietze, in turn units; call the extension h. On W_d define
    Ψ(A,Y)=α_e(Y)/α(A) for Y∈E,
    Ψ(A,Y)=exp(2πi h(A,Y)) for Y∈cl Ω.
The two closed preimages cover W_d and the formulas agree on Y∈Γ, so Ψ is continuous. It is 1 when Y=A. Contract each disk fiber by Y_t=A+t(Y−A); all points of the contraction remain in W_d. Apply the covering homotopy-lifting property to Ψ(A,Y_t), starting with the zero real lift at t=0. This gives a single continuous real lift L(A,Y) of Ψ on W_d, with L(A,A)=0. In particular
    exp(2πi L(A,Y))=α_e(Y)/α(A) whenever Y∈E.
There is no extension of α_e to all Ω independent of anchor A. It is not necessary that L agree with the original l_d on S_d: its exponential is correct there and it vanishes at coincidence. This is stronger than a lift constructed for a single path family: one simultaneous lift works for all allowed endpoints and intermediate points.

## 3. A common lens and its two exterior branch values

For (A,B)∈K put
    C=(A+B+i(B−A))/2,  D=(A+B−i(B−A))/2,
    Lens_d(A,B)={Y:|Y−A|≤d, |Y−B|≤d}.
The lens is compact convex, containing the segment [C,D]; the endpoints C,D have distance |AB|/√2≤m_*/√2<d from both A,B. On the compact bundle of these lenses over K define
    J(A,B,Y)=L(A,Y)−L(B,Y),
    H(A,B,Y)=F(A,B) exp(−2πi J(A,B,Y)).
Whenever Y∈E, exp(2πi J)=F(A,B) and hence H=1. When A=B, J=0 and H=1 for all Y in the fiber. For a fixed chord, J differs by a constant integer from any chosen argument of F on each connected component of E∩Lens_d(A,B). In particular J is constant on each such exterior component.

Define the closed subspaces K_C={C∈E}, K_D={D∈E}. On K_C the function J_C=J(A,B,C) is a real lift of F; on K_D the function J_D=J(A,B,D) is a real lift. Both are zero at diagonal. If K_C∪K_D=K and J_C=J_D on the intersection, closed pasting gives a real lift of F on K, contrary to essentiality. Hence there is the following concrete alternative at some noncollapsed chord in K:

(A) BOTH perpendicular completions are strictly interior, i.e. C,D∈Ω; or

(B) BOTH perpendicular completions lie in E and their real branch values differ:
    J_C−J_D∈Z\{0}.
In branch B, C and D lie in DIFFERENT CONNECTED COMPONENTS of E∩Lens_d(A,B), not merely different path components. Any connected exterior subset of the lens containing both would force the integer branch values equal by continuity. Under square-freeness at least one of C,D is strictly exterior in branch B, since if both are genuine there is a square. One can be genuine and the other exterior. The theorem does not prove that branch B forces both genuine.

In particular the following would suffice to contradict a hypothetical minimizing chord family: every chord has at least one exterior completion (including boundary), and whenever both are exterior they can be joined by a connected subset of the common exterior lens. A continuous choice of this joining set as the chord varies is NOT required. This is an actual gluing criterion, not an assumption that absence of a third contact forces it. The lens is in the original plane; no reflected-curve convexity is assumed.

## 4. A quantitative interior barrier in the separated branch

If branch B occurs, along ANY continuous path Y(t) in Lens_d(A,B) from C to D the real function J changes by a nonzero integer. The intermediate value theorem gives a point with J−J_C equal to a half-integer, hence H=−1. Such a point is strictly interior because H=1 on E. More strongly, the compact total bundle over K has a compact H=−1 subset, disjoint from the closed exterior preimage. If nonempty it has a positive minimum distance c_d from Γ, and its Y points are all in Ω. Thus every C→D path in the lens of any mismatch chord meets the interior core {Y∈Ω:dist(Y,Γ)≥c_d}. This is uniform over mismatch chords at the fixed d, not a rate as d approaches m_*. The same conclusion holds for connected subsets joining the endpoints by connectedness of their J images. Such paths always exist in the full lens (convex), but not in its exterior. A mismatch chord is protected from collapse, since J_C−J_D is integer-valued on the compact overlap and zero on diagonal; its nonzero locus is compact and disjoint from Z. These are exact genuine geometric constraints. No assertion that the barrier is itself a crosscut of the entire Ω is made.

## 5. All normalized short intermediate positions must have connected interior witnesses

For any compact connected S⊂{z∈C:|z|≤d/m_*, |1−z|≤d/m_*}, use Y_z=A+z(B−A). These points lie in the common lens for all (A,B)∈K. The continuous phase Φ((A,B),z)=H(A,B,Y_z) differs from F by the exponential of the real argument −J, zero on Z. Thus every slice has the nonzero relative phase class of F. Apply the connected phase localization theorem of connected-leg-incidence-sweep.md (or its independent compact pinch proof) with target −1. One compact connected component projects onto all S. At every witness Y_z is strictly inside Ω and separated from Γ by c_d; the chord is genuine and separated from collapse by compactness. In particular choose S the line from (1−i)/2 to (1+i)/2. This gives one connected family of strictly interior intermediate points over all positions along the candidate perpendicular diagonal, including its two ends, but NOT both completions interior at the same chord. The gluing alternative in section 3 is the stronger same-chord statement; it provides either simultaneous interior completions or an exterior separation barrier. The connected sweep alone does not exclude the separated branch.

## 6. A genuine countermodel to automatic exterior-lens connectivity

For the circle of radius a>0 centered at the origin, m_*=2a. The lower bound follows from the inradius bound m_*≥2a, and the anchored full-circle family gives the upper bound. Take the diameter endpoints A=(-a,0), B=(a,0); the perpendicular completions C=(0,a), D=(0,−a) are genuine. With √2 a<d<2a, every point (x,0) of the lens has |x+a|≤d and |x−a|≤d, whence −a<x<a. Thus its whole horizontal section lies strictly in the disk interior. Every connected subset of the lens containing C,D must meet this section, so they are disconnected in the closed exterior lens. The failure occurs even for a convex smooth Jordan curve; universal exterior-lens connectivity cannot be inferred from the Jordan property alone. This is a local obstruction example with actual squares, NOT a square-free counterexample. It explains why using square-freeness (or an actual return theorem) is indispensable to eliminate the separation branch.

## 7. Exact remaining task

For C4, apply the theorem to the same hypothetical square-free Γ. In the exterior nonzero missing-edge branch the earlier contact-pasting result gives m_*<M_*/√2. At the chord minimum, any exact third-contact locus is liftable by two smaller triple lifts (since m_*<M_*); the lens theorem gives either a same-chord pair of strictly interior completions or a separated exterior pair with a protected interior barrier. Need exploit actual winding, nested-return or global completion-sign constraints to exclude these two alternatives, or show the barrier forces an essential exact triple at a diagonal below M_*. It does not currently do so. In particular do not confuse an interior point of the lens with a boundary contact, or assume connectivity of the exterior lens from square-freeness without proof. Preserve the exterior zero-class and interior-Q branches. The topological statements are paper-level; the scalar midline estimate is the Lean support. C4/ROOT OPEN.
