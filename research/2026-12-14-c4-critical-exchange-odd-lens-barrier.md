# C4-G: Odd reciprocal returns at the critical exchange scale and ordered-cylinder separation

2026-12-14. PAPER LEVEL. Continues minimal-exchange-completion-descent.md. This strengthens the old nonzero lens mismatch to odd parity at the smaller exchange scale, obtains mutually charged actual crosscuts without a symmetry-defect branch, and links the genuine short exchange family to the proper opposite-side construction via separation of the ordered chord cylinder. The general geometric contradiction is not proved. C4/ROOT OPEN.

## 1. Use the genuinely antisymmetric lift BELOW the exchange minimum

Suppose the subcritical genuine exchange obstruction exists, with attained minimum e_*<m_*, minimizing compact connected swap-invariant K, and fixed full exterior relative lift l_1 at d_1>e_*, d_1<m_*. Its symmetry sum S_1(A,B)=s_0 is a fixed odd integer on K. These objects are those of minimal-exchange-completion-descent.md. Choose
    e_*/sqrt(2)<d<e_*.
By minimality there is no genuine invariant odd continuum at length <=d. By the genuine/exterior normalization equivalence of equivariant-odd-contact-transfer.md, an antisymmetric exterior relative lift l_0 exists on ALL exterior pairs at length <=d. Extend its restriction to genuine anchor A and exterior target Y to the full pointed disk bundle |Y-A|<=d as a REAL function L_0 by Tietze; on the genuine short pair space it remains antisymmetric. We use l_1 for the full original pair and l_0 (or its extension) for the shorter side pairs. Their restrictions need not coincide, and no such coincidence is used.

For (A,B) in K and Y in its common lens of radius d, define
    J(A,B,Y)=L_0(A,Y)-L_0(B,Y).
At every exterior Y in that lens,
    n(A,B,Y)=l_1(A,B)-J(A,B,Y)
is a continuous integer. At the exchanged original chord with the SAME physical Y, we have J(B,A,Y)=-J(A,B,Y), and hence
    n(B,A,Y)=s_0-n(A,B,Y).
The parity of n therefore reverses under exchange. This is a stronger property than merely having a real lift on an exterior contact locus.

## 2. Odd lens alternative at the minimum exchange scale

Let C,D be the perpendicular completions of AB, with fixed ordered convention C=(A+B+i(B-A))/2, D=(A+B-i(B-A))/2. They lie in the radius-d common lens. Let K_C,K_D be the respective closed exterior completion loci (including boundary). On these define signs
    q_C=(-1)^{n(A,B,C)}, q_D=(-1)^{n(A,B,D)}.
They are continuous, and exchange sends q_C to -q_D and q_D to -q_C. If K_C union K_D=K and q_C=q_D on the overlap, closed pasting gives a continuous odd map K->{-1,+1}, impossible by connectedness and swap invariance. Therefore at least one of the following occurs:
    (I) some chord of K has BOTH perpendicular completions strictly interior;
    (II) some chord of K has BOTH perpendicular completions in the closed exterior and J(D)-J(C) is ODD.
In (II) the odd mismatch locus is compact and invariant under swap (both completions and the anchor roles exchange). It may have distinct exchanged connected components, as the earlier strict descent excludes any invariant connected subcontinuum of the both-exterior locus. Do not infer an invariant mismatch component from invariance of the locus.

This alternative also holds for any prescribed continuous pair of intermediate point maps Y_1,Y_2 in the common lens that are exchanged by swapping A,B, even if they coincide at some configurations. In that case an odd mismatch can occur only at distinct points. We concentrate on the perpendicular positions so the recovered contacts are perpendicular to the original chord.

## 3. Actual mutually ODD charged perpendicular crosscuts

Take a chord in case (II). By the finite signed-gap decomposition of lens-genuine-crosscut-jump.md, the genuine interior crosscuts UV of the segment CD carry integer jumps whose sum is odd. At least one such crosscut has an odd charge
    n_UV=J(V)-J(U).
All four genuine cross-distances AU,AV,BU,BV are <=d<e_*, and the segment AB lies in the reciprocal radius-d lens of U,V. Define J_rev(Y)=L_0(U,Y)-L_0(V,Y). Because the ACTUAL shorter lift is antisymmetric on genuine pairs, the reciprocal identity from reciprocal-crosscut-symmetry-defect.md now gives
    J_rev(B)-J_rev(A)=-n_UV,
which is odd. The same finite signed-gap decomposition on AB produces an actual genuine interior crosscut A'B' contained in AB with odd charge
    n_rev=J_rev(B')-J_rev(A').
Every cross-distance A'U,A'V,B'U,B'V is <=d by convexity of the anchor disks. Apply the reciprocal algebra a SECOND time, now using A',B',U,V and the same antisymmetric lift. With J_new(Y)=L_0(A',Y)-L_0(B',Y), obtain
    J_new(V)-J_new(U)=-n_rev.
Thus these TWO ACTUAL genuine perpendicular interior crosscuts carry mutually opposite odd charges, with respect to their own reciprocal lenses, not just the original anchor lens. No residual symmetry-defect alternative is needed.

Both genuine boundary arcs joining A',B' exit the radius-d common lens of U,V, and both genuine boundary arcs joining U,V exit the common lens of A',B'. Indeed J is constant on connected exterior sets in the relevant lens, and each endpoint pair has nonzero integer difference. Every connected path joining the endpoints inside the corresponding reciprocal lens meets the interior half-integer core. Uniform protection follows on the compact common-lens bundle over all genuine pairs of length <=e_* using the continuous phase alpha(B)/alpha(A) exp(-2 pi i J), equal to 1 on the exterior. Its -1 level is compact and a positive distance c from Gamma if nonempty. Every charged crosscut has length >=2c. Under square-freeness, the original minimizing K has a positive lower chord length and a fixed completion clearance mu>0, so |UV|<=e_*-mu strictly; |A'B'|<=e_* and may equal e_*. These are both below m_* (and below M_* in the inherited essential triple branch, since m_*<=M_*/sqrt(2)). No equality of lengths or midpoints, and no intersection of the crosscuts is asserted. If they intersect in their interiors, actual boundary endpoints alternate by the Jordan crosscut theorem; if disjoint, they do not alternate.

There is an explicit odd short-edge cycle: with l_0 on the four genuine cross-edges, the sum along A'->U->B'->V->A' is
    l_0(A',U)+l_0(U,B')+l_0(B',V)+l_0(V,A')
      = J_new(U)-J_new(V)=n_rev,
an odd integer. Because |UV|<=e_*-mu<e_*, choose a larger short cutoff d2 strictly between max(d,e_*-mu) and e_* and an antisymmetric exterior lift there. To claim that the old cycle retains odd parity for the new lift would require control of integer adjustments, which is not automatic. Instead extend a real lift of the single genuine UV phase (at its length) for the algebraic splitting; for the original four side lifts their odd sum splits into the two triangle defects along UV with opposite choices of the UV lift. At least one of the two actual triangles has an odd defect; if one uses the same l_0 on UV when |UV|<=d, this is the ordinary short-triangle cocycle. No contradiction from the existence of an odd triangle alone: short edges around a circle can carry such a cycle. The useful new fact is the mutual odd charge of the ACTUAL perpendicular interior crosscuts, with both pairs' real return arcs leaving the other pair's lens.

## 4. A genuine minimum exchange continuum separates the ordered chord cylinder

Independently of the lens alternative, any compact connected swap-invariant genuine continuum K avoiding coincidence separates the two ordered diagonal ends of the genuine chord cylinder. Use coordinates (s,t) with s mod 1, 0<t<1, A=gamma(s), B=gamma(s+t). The circle map
    w(A,B)=exp(2 pi i (s+t/2))
is well-defined and satisfies w(swap k)=-w(k). It cannot have a real lift v on K: v(swap k)-v(k) would be a continuous half-integer-valued function, constant by connectedness, and applying swap twice makes that constant zero, impossible. The map w is homotopic on the whole cylinder to the s-circle coordinate by scaling t/2 to zero. Thus the s-coordinate also has no real lift on K. The same holds for each endpoint coordinate (the other differs from the first by exp(2 pi i t) with a global real argument).

For a direct separation proof, compactness and noncoincidence place K inside the interior of a closed annulus S^1 times [eta,1-eta] for sufficiently small eta>0. If a path from the lower to the upper boundary avoided K, the open complement provides a simple crosscut joining the two circles, disjoint from K (one may replace a compact connecting path in its open neighborhood by a polygonal arc in annular charts and remove loops). Cutting a closed annulus along such a crosscut yields a disk; the s-coordinate has a real lift on its complement of the cut, in particular on K. Contradiction. Equivalently any connected subset of the open cylinder disjoint from K cannot have points arbitrarily close to BOTH diagonal ends: it lies in a path-connected component of the open complement, which would otherwise contain such a crossing path. The proof uses actual topology of the genuine ordered cylinder, not a direction-map surjectivity inference. In particular every boundary-anchor fiber {A} times (Gamma minus {A}) meets K; this also follows from nonliftability of the endpoint coordinate.

Any compact connected exact triple continuum in the ordered closed cylinder that meets BOTH ordered diagonal circles t=0 and t=1 must therefore intersect K at a noncollapsed exact triple, provided its noncollapsed projection is the genuine ordered chord coordinate. To see this even when its noncollapsed subset is not connected, use that the compact separator K separates neighborhoods of the two ends in the CLOSED annulus: components of its complement are relatively open, and the two boundary circles lie in distinct components. A connected projected continuum meeting both cannot lie in that complement. Thus the resulting triple has original diagonal <=e_* and positive length, with actual fourth clearance under square-freeness. This conclusion does not make the smaller triple continuum essential.

## 5. Apply the separator to the selected-interior and opposite-exterior degree branch

If there is NO exact triple on the minimizing K, square-freeness and connectedness imply both completion signs are constant there. The odd global completion phase h meets zero on K, so the signs must both equal the selected global sign sigma. The all-exterior case was excluded by strict minimum-exchange descent. Hence sigma=+1 and BOTH completions are strictly interior at EVERY point of K.

The earlier proper opposite-domain degree construction for sigma=+1 provides a connected ordered opposite EXTERIOR region U^+ (the order h>0) in the genuine ordered cylinder, with both completions strictly exterior. Its ordered closure in the compact cylinder retaining t=0 and t=1 is disjoint from K: even the closure has both completions in the CLOSED exterior, whereas K has both strictly interior. By the separator property its closure cannot meet both ordered diagonal circles. On this closure the genuine diagonal phase alpha(B)/alpha(A) consequently has a real lift vanishing on collapse: use the canonical t if the t=1 circle is absent, t-1 if the t=0 circle is absent. If no collapse at all, either canonical choice works.

In particular the earlier essential exterior triple boundary continuum extracted from this ordered U^+ must be of the ONE-sided ordered-collapse type, not the full-cylinder crossing type. Its diagonal phase class is zero. For exterior missing vertex Q, the four edge classes a,b,c,d of exterior-edge-phase-transport.md therefore satisfy b=-a and d=-c, with a nonzero. If either missing-edge class is nonzero, BOTH are nonzero (opposite), and the earlier contact-pasting theorem applies to both missing sides separately. If c=d=0, retain the previous outer-extreme collapse branch. This is an exact restriction on the inherited proper-degree family, conditional on its earlier paper-level construction. Conversely, if that ordered proper-degree boundary has an essential exact triple continuum crossing BOTH ordered ends, the short exchange continuum must contain an exact triple, including in the previously unresolved selected-interior case. No proof that the proper-degree boundary must cross both ends is given.

## 6. Next obligation and limitations

At e_* the separated lens branch now supplies two actual perpendicular interior crosscuts with reciprocal odd charges and genuine two-sided returns from both reciprocal lenses, without an antisymmetry extension or collinear symmetry-defect escape. Need force equal lengths and matching midpoints (or an essential smaller exact triple) using the original paired-cap/winding constraints. In the no-short-triple alternative the selected sign must be interior, and the proper opposite-exterior degree boundary has only one ordered collapse side and opposite leg/missing-side phase classes. The missing implication is to exclude that one-sided outer-extreme geometry or force a full ordered crossing, not to assume it away. Earlier lens both-interior and normalized (no subcritical exchange) branches still survive. C4/ROOT OPEN. Topology remains paper-level; new scalar parity/cancellation identities in Lean do not certify it.
