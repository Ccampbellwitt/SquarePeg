# C4-G: Connected exact leg incidence and a moving-target protected gap

2026-12-14. PAPER LEVEL conditional on existence of the essential exact triple continuum and the critical-scale lift of minimal-essential-triple-scale.md. ROOT/C4 OPEN. This strengthens the actual geometric continuation target; it does not force a fourth contact or a smaller essential triple. No continuous chord selection or finite multiplicity assumed.

## 1. Relative circle-phase localization over a connected compact base

Let K be a compact metric space, Z a nonempty closed subset, and F:K→S¹ continuous, with F|Z=1 and no continuous real lift vanishing on Z. Use turn units, exp(2πi·). Relative phase classes form an abelian group: two circle maps equal to 1 on Z are equivalent if their quotient has a continuous real lift vanishing on Z. Multiplication is the group operation; the zero class is exactly relative liftability. This elementary quotient construction suffices; no cohomological Künneth or transversality theorem is needed.

Let B be a nonempty compact connected metric base. Suppose Φ:K×B→S¹ is continuous, Φ(z,b)=1 for z∈Z, and each slice has the nonzero class of F. Let θ:B→(0,1) be continuous. Define the compact incidence relation
    I={(x,b): Φ(x,b)=exp(2πi θ(b))}.
It misses Z×B. We claim that one compact connected component of I projects onto all B.

For a clopen V⊂I choose disjoint open neighborhoods N_V,N_W in K×B of V and I\V with disjoint closures. They can be chosen with I∩cl N_V=V and I∩cl N_W=I\V by compact metric separation. Since θ(B) is bounded away from 0 and 1, choose d>0 sufficiently small so the entire closed phase neighborhood with forward angles in [θ(b)−d, θ(b)+d] lies inside N_V∪N_W. This follows by compactness, since outside these neighborhoods there are no exact incidence points. Define a continuous pinch map q_{t,d}:S¹→S¹ as follows for a forward angle u∈[0,1]: its real exponent is 0 on u≤t−d, increases linearly from 0 to 1 on [t−d,t+d], and equals 1 on u≥t+d. Its exponential is well-defined at u=0,1, is 1 outside that interval, fixes 1, and has degree one. The difference of this exponent and u is a well-defined continuous real lift of q_{t,d}(e^{2πiu})/e^{2πiu}, zero at 1.

Define G_V(x,b)=q_{θ(b),d}(Φ(x,b)) in N_V and 1 outside. This is continuous including at the boundary of N_V, since q is 1 off the protected phase neighborhood. It is 1 on Z×B. The relative class of G_V(·,b) is locally constant as b varies: uniformly nearby maps have quotient in a small arc about 1, whose principal argument is zero on Z. Thus it is constant on connected B. It is independent of the separating neighborhoods and sufficiently small d: shrink d continuously to a common smaller value, keeping support inside the original neighborhoods; the slice classes do not change by continuity of this homotopy. For two choices, a sufficiently small common support lies in the corresponding intersections of the two respective neighborhoods of V and I\V, so the resulting maps agree. This also proves independence if either piece is empty.

For a finite clopen partition of I, choose disjoint neighborhoods and a common sufficiently small support. The product of the piece maps is the total pinch q_{θ,d}∘Φ, whose class equals [F] by the explicit relative argument above. Hence the classes add and at least one is nonzero. A piece with nonzero class meets EVERY fiber of I: if V misses the fiber over b0, shrink d further, if necessary, so its closed neighborhood at b0 has no points in the support. The compactness argument works because cl N_V has no exact incidence in that slice. Its slice map is then identically 1, a contradiction.

Take finite clopen chain partitions of compact metric I at thresholds 1/n, refining as n increases. Choose a nested piece of nonzero class at each refinement by additivity. Every piece meets every fiber; their compact nested intersection does too. The intersection is connected: if it split into two separated compact sets, a sufficiently late chain-connected piece would lie in disjoint separated neighborhoods of those sets and meet both, impossible at its small chain threshold. It is in fact a component, because every connected subset meeting it lies in all the clopen pieces. This proves the claimed connected universal incidence. No assertion that this component admits a continuous section over B, or that the circle phase on the component itself is essential, is made.

## 2. Exact interior leg incidence, protected on compact interior regions

Apply section 1 to an essential compact triple continuum K (in particular the minimum-scale K_*). Here Z consists of collapsed triples, F=α(H)/α(A), and for any p∈Ω put
    β_p(Y)=(Y−p)/|Y−p|,
    Φ_p(x)=β_p(H(x))/β_p(A(x)).
The map β_p has degree one around the positively oriented Γ. More strongly, there exists a continuous real function l(p,Y) on Ω×Γ with
    β_p(Y)/α(Y)=exp(2πi l(p,Y)).
Indeed Ω is homeomorphic to an open disk, so contract its center variable to a fixed p0 continuously in Ω. The degree-zero map at p0 admits a real lift; the circle covering homotopy-lifting property lifts the contraction homotopy in reverse. This also follows from the lifting criterion on Ω×Γ. Thus Φ_p=F exp(2πi(l(p,H)−l(p,A))) with the added real function zero on Z.

For any nonempty compact connected P⊂Ω take B=P, θ=1/2. The preceding theorem gives one compact connected component of {(x,p)∈K×P: p∈(A,H)} that projects onto P. All witnesses have L=|A−B|≥2√2 dist(P,Γ)>0; the missing fourth vertex is also protected by the fixed-curve square clearance. If K was refined to a fixed handedness, cyclic type and six-integer winding vector, the incidence component retains all these labels at its noncollapsed triples. It works for every winding branch.

Exhaust Ω by connected compact closed subdisks using a Jordan disk chart. Apply the theorem to each and take a Hausdorff-convergent subsequence in compact K×cl Ω. The limit is connected and projects onto cl Ω, with p∈[A,H] throughout and strict interior leg incidence at every p∈Ω. Boundary witnesses may be collapsed or on a leg endpoint; the restriction of this limiting continuum to Ω need not itself be connected. For compact interior paths use the stronger protected component theorem above. This improves the earlier pointwise coverage without assuming simultaneous witnesses for two different leg families.

## 3. Directional separation certificate for an actual path

In the fixed handedness branch write B−H=κ i(H−A), κ∈{−1,+1} fixed. At p∈(A,H), use unit direction e=(H−p)/|H−p| and positive numbers x=|A−p|, y=|H−p|. The genuine triple and missing fourth point are precisely
    A=p−xe, H=p+ye,
    B=p+ye+κ i(x+y)e,
    Q=p−xe+κ i(x+y)e.
Here x,y≥dist(p,Γ), x+y≤M_*/√2 in the minimizing family. The exact three contact equations, fixed fourth sign and winding labels constrain these variables. On a compact connected P the new incidence component yields continuous direction e and covers all p∈P, in the set of tuples (p,e,x,y) satisfying those constraints. There is no claim of a continuous direction selection as a function of p.

Consequently, if one can find an interior path P from p0 to p1 and a continuous real direction test d(p,e) that is nonzero at ALL admissible incidence tuples along P, strictly positive at all admissible tuples over p0 and strictly negative over p1, the given essential fixed-type family is impossible. For example take d(p,e)=e·n(p) for a specified continuous unit vector field n. A continuous real nonzero function on a connected incidence component cannot change sign. More generally any two relatively separated sectors that exhaust all admissible tuples but do not both meet the endpoint fibers give an exclusion. The certificate can be applied to a superset of the actual incidence tuples, using length and genuine-contact constraints and known labels. It does NOT assert that such a separating direction field/path exists for every hypothetical square-free curve. This is a concrete global continuation test rather than a pointwise ray-existence test.

## 4. Interpolated moving-target sweep through any compact interior region

Let λ:[0,1]→[0,1] be continuous, zero on [0,1/4] and [3/4,1], and equal to 1 at 1/2. For compact connected P⊂Ω and 0<ε<1/4 take B=P×[ε,1−ε], θ(p,t)=t, and
    Ψ(x,p,t)=F(x) exp(2πi λ(t)(l(p,H)−l(p,A))).
Every slice in x has the nonzero relative class of F. Section 1 gives a compact connected sweep C_ε in the exact relation Ψ=e^{2πit}, projecting onto ALL P×[ε,1−ε]. The middle stage t=1/2 consists of genuine leg incidences, and contains a witness for every p∈P. The end stages satisfy the ORIGINAL parameter phase F=e^{2πit}. In particular the endpoint sequences as ε→0 tend to collapse, by injectivity of α. It would be incorrect to assert this for a sweep using only β_p: two distinct boundary points can lie on the same ray about an interior p. The interpolation explicitly avoids that flaw.

As ε→0 a Hausdorff limit in K×P×[0,1] remains connected and projects onto the full product. Its K-projection is itself an essential exact triple continuum. To verify this, suppose it admitted a real lift of F zero on its collapse set. Extend and principal-correct this lift to a neighborhood of that projection. For large j the entire projected C_εj is there. On C_εj the corrected real lift plus λ(t)(l(p,H)−l(p,A)) minus t is integer-valued and constant by connectedness. At the two endpoint levels λ=0, and every limit point of the associated triples is collapsed. Hence the difference of the corrected endpoint lift values tends to 0, whereas the constant-integer identity gives difference 1−2ε_j→1. Contradiction. For a minimizer the resulting essential projection necessarily has maximal L=M_*. This does not imply that its middle-stage incidence subset is essential (it may have no collapse at all).

The same construction applies to arbitrary prescribed continuous p(t)∈P by taking the graph as base, or to a continuous target θ and interpolation λ on any connected compact base; for preservation of essentiality in a collapse limit use the original parameter phase at both ends.

## 5. Uniform positive shorter-completion gap through every such sweep at the minimum

For K=K_* let O=(A+B)/2 and T_A=A+H−O be the two perpendicular completions of the shorter genuine leg AH. Define g=min(dist(O,Γ),dist(T_A,Γ)); its zero set E includes Z. By critical minimality the previous note constructed a real lift l_E of F on E, vanishing on Z, via the two smaller exact triple phases. Extend l_E to K_* by Tietze and principal-correct to a genuine lift l' on an open neighborhood N of E, agreeing with l_E there. Compactness gives c>0 with {g<c}⊂N. Because F=1 only on Z and l'=0 there, for sufficiently small ε_0>0 the values of l' on the compact low-gap set at either of the original phase levels t=ε or t=1−ε have absolute value <1/4 turn for all 0<ε≤ε_0 (shrink c first to ensure {g≤c}⊂N, and choose ε_0<1/4). Otherwise compact limits at one of these levels would lie in Z and contradict continuity.

Now take ANY compact connected crossing C of the moving sweep relation in section 4, meeting both t=ε and t=1−ε, regardless of whether it covers the whole base. If max_C g<c, the real quantity
    l'(x)+λ(t)(l(p,H)−l(p,A))−t
is integer-valued and constant. At the two endpoint levels λ=0; the difference of the endpoint l' values is <1/2 turn in absolute value, but the constant-integer identity requires it to be 1−2ε>1/2. This contradiction establishes
    max_C g ≥ c.
The constants c and ε_0 depend only on K_* and its relative lift near E, not on the compact interior region P or on an arbitrary moving center p(t) in P. Thus the shorter-contact obstruction is robust even for sweeps required to include exact leg incidence at prescribed interior locations. The gap is forced at some configuration of each sweep, not necessarily at its middle t=1/2 stage. No universal rate relative to a shrinking chord or general contradiction is claimed.

## 6. Next target

Use actual directional restrictions along an interior path to separate the fixed-type incidence relation (section 3), or exploit the genuine winding/nested-cap constraints to build an interpolated sweep that stays in the shorter-contact locus or has maximum gap arbitrarily small, contradicting section 5. The new theorem provides a single connected continuation with all prescribed interior witnesses at positive scale, rather than arbitrary unrelated choices. It does not make two independently covering leg families simultaneous, force a center contact, or establish the missing general geometric estimate. C4/ROOT OPEN. The localization and topology remain paper-level. No new axioms or sorry introduced.
