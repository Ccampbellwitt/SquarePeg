# Diagonal parity, completion coverage, and balanced straddling (2026-12-09)

Paper-level deductions; not a proof of the unrestricted square peg conjecture.
The accompanying Lean module certifies real-coordinate algebra only.

## Setup and global parity

Let Γ be a Jordan curve, Ω its bounded complementary domain, K=closure Ω, and d signed distance (negative in Ω). For distinct a,b∈Γ define p=(a+b+J(a-b))/2 and q=(a+b-J(a-b))/2, J the positive quarter-turn. Let S=d(p)+d(q), T=d(p)-d(q). A nondegenerate square is S=T=0.

If square-free, normalize (S,T) to a map from X=S¹×(0,1) to S¹. In coordinates a=γ(t), b=γ(t+h), swapping is τ(t,h)=(t+h,1-h). It induces +1 on π₁(X), whereas on the normalized target it is reflection. Thus the map has degree zero and a real angular lift φ. The sum φ∘τ+φ=2πn is constant. Write ψ=φ−nπ, σ=(-1)^n. Then ψ∘τ=−ψ. Every endpoint exchange path crosses ψ=0, giving d(p)=d(q) of sign σ. The same proof applies on any closed swap-invariant parameter band Xδ, δ∈(0,1/2). Compactness gives a positive minimum diagonal and positive residual clearance there under square-freeness.

Three cyclic anchors a,b,c give an exchange path (a,b)→(c,b)→(c,a)→(b,a) on opposite arcs. If the product d(p)d(q) is at most ε² throughout the three fans, continuity of T gives an equal-distance pair with each absolute error at most ε and diagonal bounded below by the minimum anchor-to-opposite-arc distance. Exact straddling (ε=0) forces a square. A single-anchor path (0,δ)→(0,1−δ)→(δ,0), the last stage (t,t−δ), gives either an anchored preferred diagonal or arbitrarily small preferred configurations at that anchor. On a local Lipschitz graph of slope constant <1 the completions strictly straddle: their slopes to the endpoints have reciprocal positive magnitudes, one ≥1 on each side. This excludes the collapsing alternative there.

## Completion coverage

For any x, p=x iff b−x=J(a−x). Thus the set P(K×K) of completions equals P(Γ×Γ): intersection of K and its quarter-turn about x implies intersection of their boundaries (if boundaries disjoint, Jordan nesting or disjointness; nesting contradicts congruent areas). For x∈Ω these intersections give distinct a,b. The diagonal length is at least sqrt(2) dist(x,Γ). Brunn–Minkowski applied to P(K×K)=((I+J)/2)K+((I−J)/2)K gives area at least 2 area(K). Since K⊂P(K×K), exterior completion image has area at least area(K). This is a marginal coverage statement, not a joint-contact result.

## New: strict signed-sum signs

A largest inscribed disk B(o,r) has at least two distinct contacts with Γ. Otherwise shift its center a sufficiently small amount directly away from its unique closest boundary point: distances to a neighborhood of that point increase (positive dot product), and the compact remaining boundary has a strictly positive distance margin. This contradicts maximality.

For two contacts a,b of that disk, let θ∈(0,π] be their smaller central angle, c=cos(θ/2), s=sin(θ/2). The distances of p,q from o, in some order, are r(c+s), r|c−s|. Globally d(z)≤|z−o|−r because the disk is contained in K. Hence S≤2r(max(c,s)−1)<0 unless θ=π. In the antipodal case both completions lie on the disk and hence have d≤0; if square-free at least one is strictly negative. So there is always a strict negative S witness under square-freeness.

Let a,b be a diameter of Γ of length D=diam K. The completions satisfy |p−q|=D. Both cannot lie in K with one interior (extend the diagonal from that point); if both on Γ there is a square. If both are exterior or one exterior and the other on Γ, S>0. Otherwise p∈Ω, q∉K, and let t=−d(p)>0, e=d(q)>0, u=(q−p)/D. The point p−tu belongs to K; choose a nearest point c∈K to q. Then D+t=|q−(p−tu)|≤e+D, so e≥t and S≥0.
If equality, the triangle inequality is sharp and c=q−tu. The pair c,p−tu is a diameter of K, whose endpoints therefore lie on Γ. Its completions are a−tu,b−tu. Both lie outside K: each has distance sqrt(D²+t²)>D from the opposite original endpoint. Thus this translated diameter has S>0. Consequently a strict positive witness exists.

Choose δ small enough to include the two witnesses in Xδ, then connect them inside this band. Continuity forces S=0; square-freeness implies T≠0. This is a balanced straddling diagonal with |d(p)|=|d(q)|>0 and side at least mδ/sqrt(2). Both opposite signs are therefore achieved by the sum map, not merely by individual distances. On the band the balance magnitude is at least ηδ=min max(|d(p)|,|d(q)|)>0.

## Preferred-side bridge

Exchange a balanced straddling diagonal within Xδ. The lifted ψ begins and ends outside [-π/4,π/4] on opposite sides (since S=0 and T≠0). A subpath traverses that interval with strict interior. In the interval σ S>|T|, so both completion distances have sign σ. At its endpoints exactly one completion is on Γ, the other is at distance ≥ηδ; the zero coordinate switches. This produces a noncollapsing continuous bridge between exact three-contact configurations. It does not force a fourth contact.

## Remaining geometric barrier

Under square-freeness the S=0 set splits into disjoint nonempty relatively closed subsets T>0 and T<0, swapped by τ. No connected component of S=0 can contain an exchange path. The preferred equal-distance set T=0, σS>0 is disjoint from S=0. A connected balanced-sum exchange path, or an intersection of these two sets, would give a square. Neither follows from the two strict witnesses. For example the abstract nonvanishing residual in midpoint coordinates (S,T)=(h(1-h) cos(2π(h−1/2)), h(1-h) sin(2π(h−1/2))) has the correct swap symmetry and both signs of S, but no joint zero for 0<h<1. This is not a geometric realization.

## Audit boundaries

The earlier rectangular-shell proof, convex/polygonal parity continuation, connected-barrier limit argument, and multi-pocket extraction are not certified by this module and are not promoted to proved registry entries here. In particular no inference from Hausdorff stabilization to a regular reference shape is justified. No claims of novelty or independent review. The unrestricted conjecture remains open.
