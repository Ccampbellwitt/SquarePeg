# C4-G: Missing-vertex winding and a forced genuine square-segment contact

2026-12-14. PAPER LEVEL conditional on the inherited essential opposite-side boundary continuum. C4/ROOT OPEN. The local index identities and segment crossing tests themselves apply to any positively parametrized Jordan curve with an exact nondegenerate three-contact square candidate and missing fourth vertex off the curve. Preserve the original three-anchor winding route and all prior branches.

## 1. A second exact integer vector

Let A,B be genuine opposite vertices, H the genuine perpendicular completion, Q=A+B-H the missing completion, off Γ. Let δ=+1 if Q∈Ω and −1 if exterior, and η=±1 the orientation of the triangle in positive cyclic boundary order relative to its geometric orientation. For each anchor i∈{A,B,H}, form J_i by following the positive original boundary arc between the other two vertices which avoids i and closing by their straight segment in reverse direction. Denote
    n_i=ind(J_i,i),    w_i=ind(J_i,Q).
The second index is defined because Q is off Γ and outside the closed triangle, so misses all closing segments. Both vectors are locally constant on the noncollapsed fixed-type triple space, by the continuity of the original arc as its endpoints vary and invariance of winding under homotopies avoiding the moving anchor.

As oriented loops the three J_i add to Γ minus the oriented triangle boundary. The winding of that triangle about Q is zero. Additivity gives
    w_A+w_B+w_H=1_Ω(Q)=(1+δ)/2.
Retain the earlier exact identity n_A+n_B+n_H=(1−η)/2. No sign restriction on individual indices is asserted.

The finite phase-factor extraction in fixed-triple-winding-labels.md works unchanged for the combined integer label (n,w)∈Z^6: only finitely many combined labels occur in the compact fixed-type region where F avoids a chosen open semicircle about 1, and the remaining factor takes values in that semicircle. At least one combined-label phase factor has no lift. The relative-component lemma therefore supplies one compact connected K with that fixed label, the same genuine completion and cyclic order/real phase level, with F(K)=S¹, a collapse point and its protected positive length ladder. The preceding ordered-collapse dichotomy and its two different local middle labels apply to this same K.

## 2. An exact index-transfer test along the square segments

For each i consider the straight closed segment [i,Q]. For i=A or B this is a square edge and misses the closing segment of J_i (the opposite triangle leg): the endpoints i,Q lie on the same strict side of the line through that leg. If the open segment (i,Q) also misses the genuine arc of J_i, index is constant along the whole segment, hence
    w_A=n_A or w_B=n_B, respectively.
The genuine arc avoids i and Q by definition. Consequently if w_i≠n_i for i=A or B, the genuine arc opposite i contains a point of the open square edge (i,Q).

For i=H the segment [H,Q] is the other square diagonal. It intersects the closing segment [A,B] at the square center, transversely. If (H,Q) misses the genuine arc of J_H, then the center is not on that arc, and the only crossing of the trace is the straight closing chord. Its signed index jump is η: for a positively oriented triangle the closing chord is directed with H on its right and Q on its left, so travel H→Q increases the index by one; for the reversed orientation it decreases by one. This is the standard local index jump across a single oriented segment, applicable because the compact genuine arc misses a neighborhood of the crossing. Thus in the absence of a genuine-arc contact,
    w_H=n_H+η.
Consequently if w_H≠n_H+η there is a point X of the genuine arc opposite H on (H,Q), including the possibility X is exactly the center. This is an extra genuine contact on the other diagonal, not necessarily its missing endpoint Q.

In particular if all three open square segments avoid the corresponding genuine arcs then w=n+η e_H. Summing gives
    (1+δ)/2=(1−η)/2+η=(1+η)/2.
Therefore δ≠η forces at least one of these three genuine-arc crossings. This does not assume that the rest of a square edge avoids Γ; we are testing the particular opposite arc for each anchor.

## 3. Refine the zero-original-winding branch

If n=0 then η=+1. There are the following exact possibilities for the fixed combined label.

* Missing vertex exterior (δ=−1): w sums to zero. If w≠0, it has at least two nonzero entries, one indexed by A or B. Thus at least one genuine arc crosses its corresponding open square edge (i,Q) by section 2. On EVERY collapse sequence at least one nonzero w-index is on a shrinking arc, since at most one arc is long. Its anchor Q is a nearby exterior point, not a genuine anchor; do not claim the earlier genuine-anchor propagation lemma applies automatically. If w=0, the H-diagonal mismatch w_H−n_H−η=−1 forces a genuine contact X∈(H,Q) on the arc from A to B avoiding H. The previous distinct-middle-label collapse sequences guarantee one with H not the local middle vertex; along that sequence the A–B arc avoiding H is a shrinking genuine arc. Therefore this contact occurs on a shrinking arc with exactly controlled parameter order as well as in a fixed protected-scale configuration in the SAME K. Neither case is excluded, but both force additional geometric contact at every noncollapsed configuration of K.

* Missing vertex interior (δ=+1): w sums to one, hence is nonzero. By the distinct-middle-label collapse property, some nonzero w-index occurs on a shrinking genuine arc along at least one of the two collapse sequences. The winding anchor Q is now a nearby interior point. If w differs from e_H, the mismatch test in section 2 forces at least one additional edge or diagonal contact (indeed some leg index is nonzero if w_H differs from one). The exceptional vector w=e_H is not excluded: it forces a shrinking genuine arc opposite H with index one around the missing interior vertex along a sequence where H is not the local middle, but need not force a segment crossing by this index test. In all cases nonzero winding of a short arc about Q implies Q lies in the convex hull of that arc (including its closing segment), since outside a convex hull the winding index is zero. This is not winding about a genuine anchor and does not imply a uniform shape or scale ratio.

Thus the completely zero-index branch is only possible with an exterior Q and carries an actual additional genuine contact on the perpendicular diagonal. The zero-original-index branch is not eliminated in full. No fourth vertex has been obtained.

## 4. Positive-scale clearance for the additional contact

For a fixed hypothetical square-free Γ and a fixed diagonal length cutoff λ>0, let μ(λ/√2)>0 be the earlier fixed-curve square clearance (minimum over squares of side at least λ/√2 of the maximum vertex residual, with the usual bounded compact reduction). For these three-contact configurations it gives dist(Q,Γ)≥μ(λ/√2). Thus any crossing point X in section 2 satisfies |X−Q|≥μ(λ/√2).

Also the crossing is on the genuine arc opposite its anchor i. Every endpoint of that arc has distance at least λ/√2 from i. Choose ρ>0 by uniform continuity of γ so that circular parameter distance <ρ implies physical distance <λ/√2. The circular parameter distance from i to the closed opposite arc is the minimum of its distances to the two endpoints: either parameter direction from i to the arc first meets an endpoint. Consequently every X on that arc has parameter distance at least ρ from i. Compact injectivity gives
    b(ρ)=min_{d_circ(s,t)≥ρ}|γ(s)−γ(t)|>0,
so |X−i|≥b(ρ). In particular the extra genuine chord {i,X} has nonzero length with a fixed-curve positive lower bound on the protected part of K. Its missing endpoint gap is protected too. As λ→0 there is no asserted rate for these cutoffs; they need not be comparable to λ. Nor is X chosen continuously.

For exterior Q and n=w=0 the additional chord {H,X} is exactly parallel to the missing perpendicular diagonal, shorter than it, with its midpoint displaced from the original square center by |X−Q|/2. This follows from H,X,Q collinear and X between H and Q; its length is |H−Q|−|X−Q|. It does not supply an equal-length chord at the original center. The actual protected crossing and its order on the genuine arc are new inputs for the earlier cap/return matching problem.

## 5. Next obligation

Use the combined fixed winding labels and square-segment contact to force a matched return or a fourth vertex, concentrating first on the exterior all-zero label where the additional perpendicular chord occurs on a shrinking arc opposite H. For the interior exceptional label w=e_H, use the short genuine arc winding about the missing interior completion; a further bridge to winding about a genuine anchor is required. The remaining nonzero original index branch retains its earlier genuine-anchor witness. No extra premise of a common collapse center, comparable scales, finite fiber count, or continuous selection is introduced. C4 and ROOT OPEN. The topological identity and extraction are paper-level; only elementary supporting algebra is proposed for Lean.
