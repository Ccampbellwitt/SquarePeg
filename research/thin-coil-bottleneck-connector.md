# Thin circular coils: bottleneck counterexample and connector recovery

## 1. Scope

This note tests the proposed elimination of the bottleneck alternative in PR130 using the common winding mass and alternating contacts of PR124–125. The earlier disconnected paired affine tracks of PR101 provide the starting model. Here the radial band also collapses after normalization, while the physical winding mass stays bounded away from zero. The two tracks alone contain no square. They can be realized as actual boundary flanks of a zero-area Jordan curve with short interior end crosscuts.

This is a counterexample to a proposed LOCAL geometric implication from the extracted properties alone, not to Square Peg, and not to the prior canonical conformal action theorem. We do not assert that the model arises from canonical conformal concentration on one fixed curve, or that the containing Jordan curves are square-free. In fact we prove a macroscopic relative square on the full connected model even in the thin-band limit, by an adaptation of the earlier connector inverse argument (PR102–103).

## 2. Finite thin affine paired tracks

In normalized coordinates choose 0<delta<=1 and integer N>=4, with tau=delta/(2*pi*N). The two tracks are
 T_0(theta)=sqrt(1+delta-tau*theta) exp(i*theta),
 T_1(theta)=sqrt(1+delta-pi*tau-tau*theta) exp(i*theta),
 0<=theta<=2*pi*N.
All radii are positive. Each track is embedded by strict radial decrease, and they are disjoint because equality of angles modulo 2*pi would require their squared-radius difference pi*tau to be an integer multiple of 2*pi*tau. On each fixed radius the union has at most two points, and if two they are antipodal: equality of the squared radii of the two tracks requires their parameters to differ by pi.

The map of the closed rectangle [0,2*pi*N] x [0,pi*tau] given by
 (theta,s) -> sqrt(1+delta-tau*theta-s) exp(i*theta)
is continuous and injective, since on different lifts of the same angle the squared-radius bands differ by integer multiples of 2*pi*tau and the band width is only pi*tau. It is therefore a homeomorphism onto its image by compactness. The image is a closed Jordan disk by invariance of domain and Jordan separation; its boundary is exactly the two tracks and the two radial end connectors. Equivalently its boundary is visibly an embedded Jordan loop and the image of the rectangle interior is the bounded region. All edges of this model are piecewise smooth, so its boundary has zero planar area. Its disk area is at most pi*(delta+pi*tau), the area of the containing annulus. In fact the polar area formula gives pi²*N*tau.

At any theta strictly between the two parameter ends, the segment at fixed theta and varying s is an interior proper crosscut with endpoints on the actual boundary. Its length is at most pi*tau/(2*sqrt(1-pi*tau)), by rationalizing the difference of endpoint radii. In particular the two crosscuts at theta=2*pi and theta=2*pi*(N-1) cut off a Jordan sector with two original boundary flanks, each making N-2 full turns, and short artificial end crosscuts. This permits the precise boundary-flank interpretation without treating the original end connectors as artificial crosscuts. Both flanks traversed in the direction of increasing theta have the same winding sign; reversing both gives the same-sign outward orientation used in PR124.

## 3. Winding mass and the positive-fraction bottleneck coexist

Let physical scaling factors s_n>0 tend to zero, and normalized band widths delta_n>0 tend to zero. Take N_n->infinity with (N_n-2)*s_n²>=1 and tau_n=delta_n/(2*pi*N_n). We may choose N_n arbitrarily larger, in particular to satisfy Section 5 below. Dilate each model by s_n. Its physical diameter is at most 2*s_n*sqrt(1+delta_n); the flanks and the short end crosscuts lie in the disk about zero of radius rho_n=s_n*sqrt(1+delta_n). Their entire sector area is at most pi*s_n²*(delta_n+pi*tau_n)->0. The two artificial crosscut lengths are O(s_n*tau_n).

Close each of the trimmed flanks by its straight radial chord. Both chord-closed loops avoid the open disk of radius s_n*sqrt(1-pi*tau_n) and their winding indices on that disk are exactly N_n-2 in the positive orientation. This follows from the net lifted argument along the flank (2*pi*(N_n-2)) and the zero argument change of its positive-real closing chord; index is constant on the connected avoided disk. Thus the integral of the common positive winding minimum of the two loops is at least
 pi*s_n²*(1-pi*tau_n)*(N_n-2),
bounded below by a fixed positive number for all large n. The indices are integrable since the closed loops are rectifiable. Their difference is the index of the trimmed Jordan sector, up to sign: the straight radial closing chords and the two artificial end crosscuts are collinear, and their residual closed chain along the positive real line has zero index off the line. Hence their winding functions have L¹ discrepancy at most the sector area, tending to zero. At the center zero the total absolute argument variation of the artificial radial end crosscuts is zero. These are exactly the relevant common winding and short-crosscut properties of the paper-level geometric reduction, though we make no assertion about actual canonical conformal parametrization.

Fix an angular sector strictly inside (0,2*pi) with opening greater than 3*pi/2 but less than 2*pi. For each full turn of the trimmed flanks, restrict both tracks to this angular sector in that turn. This supplies 2*(N_n-2) disjoint proper angular crosscuts of a polar rectangle with radius bounds, for example, 1/2 and 2 in normalized coordinates. At every ray in the sector they have strict alternating track labels in their radial order because each pair's squared-radius gap is pi*tau_n and successive pairs have separation 2*pi*tau_n. Four quarter-spaced interior rays can be chosen. Every selected cut in the sector lies in
 sqrt(1-pi*tau_n)<=r<=sqrt(1+delta_n).
At any fixed interior ray angle theta*, all cut intersections lie in a parameter ball around (1,theta*) of radius at most 2*delta_n (for sufficiently large n), and that radius tends to zero. Thus the normalized cut count in shrinking parameter balls tends to one, not merely a positive fraction. The same is true in the physical normalized sector about the corresponding point of the unit circle. Exact ordered phases with unit mesh normalization cannot be equicontinuous: their smallest and largest interior lattice labels tend to zero and one although the corresponding contacts become arbitrarily close. This shows that nonvanishing common winding mass and even negligible discrepancy between the two winding functions cannot by themselves eliminate the PR130 bottleneck.

## 4. No exact square on the disconnected tracks

For any point z of the two tracks, and any chosen local argument phi(z),
 |z|²+tau*phi(z) belongs to 1+pi*tau*Z.
For a square with cyclic vertices z0=c+v,z1=c+i*v,z2=c-v,z3=c-i*v, v!=0, the alternating sum of squared radii is exactly zero. If all four vertices lay on the two tracks, the alternating sum of their chosen arguments would therefore belong to pi*Z. All four vertices are nonzero. Exponentiating the argument relation shows that
 (z0*z2)/(z1*z3)=(c²-v²)/(c²+v²)
is a nonzero real number. Its denominator is nonzero since both denominator vertices are nonzero. Setting w=c²/v², the condition (w-1)/(w+1) real implies Im w=0, by multiplying by the conjugate of w+1 (the imaginary numerator is 2 Im w). Therefore c/v is either real or purely imaginary. Equivalently one of the two orthogonal projections of c onto v and i*v vanishes. In the first case one opposite pair c±i*v has equal radii; in the second case the pair c±v does. This includes c=0.

Two distinct equal-radius points on the union must be antipodal by Section 2. The center, which is their midpoint, would consequently be zero. But then all four square vertices would have the same radius, impossible because at most two track points occupy any given radius. Thus even the full disconnected tracks contain no exact square for every N and delta above. In particular the trimmed flanks do not. This is the earlier affine-track obstruction specialized to a collapsing normalized radial band.

The example does not show that the full connected Jordan curve avoids squares. The following result explains precisely how an otherwise tiny connecting arc can restore an exact square.

## 5. Macroscopic relative square using the inner radial connector

For each fixed 0<delta<=1, as N->infinity the full model contains exact squares using one vertex on its inner connector and three on the actual two finite tracks. We give explicit reference parameters depending on delta, so the side length tends to sqrt(2) in a suitable joint thin-band, small-pitch limit.

The inner radial connector is the positive-real interval [sqrt(1-pi*tau),1]. Use a square with anchor P=X real positive, Q=P+v, S=P+i*v, O=P+(1+i)*v where v=u+i*w. Set d=delta/16 and take the reference (X,u,w)=(1,-1-d,1+2*d). Then
 Q=-d+i*(1+2*d), S=-2*d-i*(1+d), O=-1-3*d+i*d.
Their squared radii respectively are
 q=1+4*d+5*d², s=1+2*d+5*d², o=1+6*d+10*d².
All are strictly in (1,1+delta) since 0<d<=1/16. Choose independent smooth argument branches beta_Q,beta_S,beta_O near these nonzero reference points, and let B=beta_Q+beta_S-beta_O. The imaginary part of Q*S*conj(O) at the reference is 3*d²+5*d³>0 (expand Q*S=(1+3*d+4*d²)+i*(-d-3*d²)). Hence the reference B is not in pi*Z. Choose an integer m with -pi<m*pi-B_ref<0, and restrict the parameter neighborhood so both inequalities stay strict, X>0, and all three squared radii remain in (1,1+delta).

Let F_tau(z)=|z|²+tau*beta(z) with the appropriate local branches. The smooth map
 (X,u,w) -> (F_tau(Q),F_tau(S),X²+tau*B)
has invertible derivative at the reference when tau=0. Indeed the third coordinate has derivative (2,0,0), and the determinant of the first two coordinates in u,w is 4*X*(w-X-u)=4*(1+3*d)>0 there. For each sufficiently large N choose two values A_tau,C_tau in 1+pi*tau*Z nearest q,s, respectively, and the third target 1+pi*tau*m. These three targets converge to (q,s,1) as tau->0 for fixed delta. The parameter-dependent inverse function theorem supplies a solution tending to the reference. It satisfies
 F_tau(Q)=A_tau, F_tau(S)=C_tau, X²+tau*B=1+pi*tau*m.
The strict angular inequalities imply 1-pi*tau<X²<1, so P lies on the actual inner connector. The squared-radius identity for the square gives
 F_tau(Q)+F_tau(S)-F_tau(O)=X²+tau*B.
Thus all three nonanchor points meet the exact lattice membership criterion. Conversely for any z with 1<|z|²<1+delta satisfying the lattice relation, z belongs to one of the actual finite tracks: if |z|²+tau*beta=1+pi*tau*k, parity of k selects T_0 or T_1, since delta=2*pi*N*tau. For T_0 the required parameter is theta=(1+delta-|z|²)/tau in (0,2*pi*N); for T_1 it is theta=(1+delta-pi*tau-|z|²)/tau, which lies below 2*pi*N and above -pi, but could be negative near the outer edge. Our three reference points have a fixed strictly positive upper radial margin for fixed delta. Restrict their parameter neighborhood so this margin is at least some eta_delta>0. Choose pi*tau<eta_delta. Then the T_1 parameter is also strictly positive, and the lattice parity makes the selected parameter congruent to beta modulo 2*pi. Hence all three points lie on the finite tracks. This upper-end margin is necessary for the exact membership test with both tracks parametrized on the same interval.

The square has side approaching sqrt((-1-d)^2+(1+2*d)^2) for fixed delta as N->infinity. For any delta_n->0 and physical scales s_n->0, choose N_n sufficiently large at each n so that the normalized square parameters are within 1/n of that reference and (N_n-2)*s_n²>=1. This is possible because the fixed-delta inverse statement holds for all sufficiently large N; no uniform inverse threshold in delta is claimed. Then the physical side length divided by s_n tends to sqrt(2), the side of a square inscribed in the normalized unit circle. Its relative circumradius tends to one. The connector's physical length is only O(s_n*tau_n), much smaller than even the thin band's width. Thus a vanishingly short original connecting arc can restore a macroscopic relative square, despite the complete absence of squares on the two long winding tracks alone.

## 6. Consequence and remaining gap

The proposed strategy of ruling out the bottleneck solely from high common winding, alternating contacts, short end crosscuts and common signed winding mass is invalid for this local model class. No contradiction with the necessary conditions for a square-free curve follows because the full containing Jordan curves do have squares. One would need to use additional global or original connector information, or special properties of canonical conformal concentration not encoded in the local conditions. In particular no assertion is made that the models occur along a canonical sequence for a single fixed Jordan curve. The positive result shows that the thin circular affine case can be handled with the exact original inner connector, not that arbitrary winding regions have such a connector or satisfy the required finite-track membership. A square on a shrinking approximant with a macroscopic relative size is not by itself a positive absolute noncollapse theorem.

Lean additions in LocalCutoff.lean certify the projection factorization and equal-radius-pair implication, thin reference radial margins, angular-defect arithmetic and inner connector interval inequality. The geometric embedding, winding computations, complex argument implication, compactness counterexample and inverse function theorem application are paper-level and require independent review. This is an extension and test of earlier model results, not a literature-priority claim or a general Square Peg proof.
