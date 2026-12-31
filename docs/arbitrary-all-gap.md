# Arbitrary-order all-gap protection and the two-role dichotomy

**Conditional paper theorem, no spiral profile.** Use the original odd inside label and square exclusion from [matched-ends](matched-ends.md) with its ordinary localized geometric degree and compact continuation on paper. This eliminates the fixed-wide-observer restriction in [all-gap-charge](all-gap-charge.md), not the mismatch itself.

Use matched-ends notation Y right-angle, X,Z acute, g(t)=γ(σt), Y=g(t−a), Z=g(t), X=g(t+r−a), 0<a<r<1, F=(Y−Z)/(X−Z), c=(1+i)/2. The g-order true turns D_X,D_Y,D_Z have residues π/4,π/2,π/4 plus 2π times respective fixed integers n_X,n_Y,n_Z; sum n=(σ−1)/2.

## 1. Protected cells for every label

If any n_T≠0, its true turn has modulus≥3π/2. Fix that observer and use dense exterior tangent disk cuts by the earlier tiny Schoenflies chord estimate. This protects either gap end. Otherwise n=(0,0,0), necessarily σ=+1.

For sufficiently small side, all three true parameters lie in a common cyclic interval of length <1/4 by uniform inverse continuity (geodesic distances <1/8 about one parameter). Exactly one of the gaps a,r−a,1−r exceeds 3/4. Define local middle M on the complementary short triple arc, continuous as circle parameter and locally constant in role. At r→0 M=Z; at r→1 M=X if a largest, Y if r−a largest.

In the all-zero case use *interior* tangent disk cuts at this M. For a disk centered b with radius R touching M, the whole short local boundary arc through M lies uniformly in the radius-R ball about M for sufficiently small side. Nearby boundary V satisfies 2(V−M)·(b−M)≤|V−M|², so the endpoint directions lie in a common open sector of width 4π/3 opposite b−M. Close the long opposite arc by angular/radial interpolation between the endpoints in that sector inside the ball, avoiding M. This replacement and the short arc are homotopic rel endpoints in the open ball missing b. The resulting loop has winding one about b. It misses [M,b]: the long arc avoids M and the open disk, and the interpolation misses the disk direction. Its winding about M is therefore one, so the true long turn differs from 2π by <4π/3 and exceeds 2π/3. Contradiction to n_M=0 and residue π/4 or π/2. All roles obey this same cut bound.

On all positive distinct triples define open U by the union over strict unique-largest-gap roles of local-middle∈int J for a cell J between two cuts. Its wall consists only of gap ties or middle cuts. Neither is possible at sufficiently small true side. In the nonzero label case use the fixed wide {T∈int J} cap. Thus all-gap guarded cells exist for EVERY selected label without a spiral model.

## 2. Two-collar difference and distinct physical limits

Use the common oriented base residual with last size row L−ell, L=|X−Y|. On a middle compact r-band L has positive minimum; L→0 uniformly at either gap end. Choose near-end strips so ALL moving true roots during the scalar size homotopies are below the wall cutoff (not merely roots where L=ell). Formula D_J=d_J^0−d_J^1 holds by the same paper excision/end signs/product argument; see [actual-gap-chart](actual-gap-chart.md). High gap splits into local-middle roles X,Y, clopen on small roots. Compact actual marker selections with correct endpoints/clopen clearance transfer unchanged, using their OWN weighted d-values.

A nonzero D_J gives a physical-side inner cap charge. Apply the original s≥e, (s≥d or outside U) cap with 0<e<d below the wall cutoff b. The active fixed seed connects at positive size to arbitrarily small outer slices outside U and crosses side≥b. Outer collapse limits are outside int J because small roots have a unique middle and all true marks collapse together. A cap restricted to one role alone could instead return to the SAME physical p in another role; all-role U is essential.

## 3. Signed local cancellation of the UNMARKED label at BOTH ends

Fix sufficiently small r at either end, one protected cell and a clopen local-middle role when needed. Use the matched-ends rational functions G_X=1/(1−F), G_Y=(F−1)/F, G_Z=F, whose arguments give the turns. Choose G_T of the fixed wide observer or G_M of the adaptive interior cut. At c their values are 1+i, i, (1+i)/2. If modulus=1 (G_Y=i), first move radially to i/2 at fixed angle. Then rotate the modulus-fixed circle avoiding 0 and 1; inverse Möbius map yields a compact path of F targets away from 0,1,∞, for arbitrarily many turns. Transport all target lifts using the three rational functions, select roots with precisely those lifts (not prediction labels on moving F).

At either gap end |X−Y|→0 uniformly and on every moving root |X−Z|=|X−Y|/|1−F|→0, so all true marks and short local arcs become uniformly small, and the largest role cannot switch. Exterior disk cut gives a small absolute bound on true D_T by the tiny chord estimate, independent of moving shape. Move the selected wide lift farther from zero to avoid the cut. Adaptive interior disks give D_M>2π/3 at a cut for all these moving shapes, so rotate to decrease the lift from its initial value ≤π/2. The radial step preserves the lift. No cut/root role crossing occurs. Fixed-r compact F targets prevent a=0,r; the transported lift selection is relatively clopen on the moving root set by integer discrepancies. All true turns are bounded on that compact chart; enough rotations leave no selected roots. Localized degree invariance gives total index zero.

Thus for each end and even each high middle-role piece, unmarked interior and exterior degrees of the fixed order/vector sum to zero. In particular
$$d0^I+d0^E=0,\quad d1^I+d1^E=0,\quad D_J^I=-(D_J^E).$$
A signed mismatch for either sign supplies two opposite signed caps in a common cell with common positive seed side. This cancellation does NOT transport independent q/marker refinements over moving F, where the prediction may hit Γ. Their weighted charge identities remain separate. Global conservation does not force mismatch.

## 4. Model-free dichotomy preserving the original odd label

Starting with the original odd global inside low-gap degree, partition by dense protected cells and choose nested odd cells by additivity and stabilization with mesh→0, intersection p. Local cancellation gives odd outside degree there.

If some nested cell has nonzero signed all-gap difference, obtain opposite-sign distinct remote caps by §§2–3. If EVERY nested odd cell balances, then d1^I=d0^I is odd in each. High-end X,Y middle roles partition d1^I, so a fixed one is odd along a cofinal subsequence of cells by finiteness; rolewise cancellation gives odd exterior there as well. Physical-side end-sign homotopies give four odd degrees on all sufficiently small common positive sides in those cells: I and E at low-end middle Z, I and E at the same fixed high-end middle X or Y. All four triples are genuine, distinguished by role or prediction sign, though vertices across triples can coincide. Their joint product degree is odd and over any compact common-size band the clopen-component continuation gives a compact connected family of quadruples projecting onto the whole band. All may still shrink to the same p. No prescribed fixed seed across all shrinking scales or common ordered pair is inferred.

This removes the unprotected-label obstruction and gives a precise compensated two-role alternative. Neither branch proves a square. The scalar bookkeeping is in LocalMiddleCharge.lean; arbitrary-curve geometry, winding and ordinary-degree assembly remain paper. Independently audited by Erdős and Gauss; Lean source awaiting CI.
