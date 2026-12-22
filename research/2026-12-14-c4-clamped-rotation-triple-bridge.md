# C4-G: Clamped genuine rotation and fixed-radius exact-triple bridges

2026-12-14. PAPER LEVEL. Direct attempt at third-contact inheritance, following all-square-interpretations-contact-cycle.md and opposite-exterior-boundary-charge.md. This uses an actual genuine boundary rotation so that third-contact inheritance is automatic except at a fixed-radius truncation. It obtains a connected physical bridge with exact smaller triples at both attachments when a specified phase relation fails. It does not prove that this bridge is itself an exact-triple family, or that the phase relation always fails. C4/ROOT OPEN.

## 1. Rotate the actual boundary, not a straight interpolating chord

Let K be a compact connected actual original triple family, with original diagonal cap M>0, genuine endpoint V, its genuine adjacent square vertex H, and its missing adjacent vertex Q strictly exterior at noncollapse. Work on one fixed handedness family: Q=V+kappa*i*(H-V), kappa in {+1,-1}, throughout, including collapse Z where V=H=Q. This restriction is available for fixed-label families, but is not automatic for the entire boundary L of the proper component. Define phases in turns
    F_H=alpha(H)/alpha(V), F_Q=alpha_e(Q)/alpha(V).
Assume the relevant missing-edge phase is nonliftable (relative to Z, or absolute as explicitly specified).

Let b be the maximum length of genuine contacts VX on the straight edge VQ, over all K. Compactness and the missing Q strictly exterior at noncollapse give b<M/sqrt(2) as in essential-subedge-contact-pasting.md. Fix ANY
    b<r<M/sqrt(2).
Choose a positive boundary parametrization gamma:R/Z->Gamma, with alpha(gamma(s))=exp(2 pi i s). For (k,t) in K x S^1 (t a turn parameter relative to V), define the genuine boundary point
    Y(k,t)=gamma(gamma^{-1}(V(k))+t),
    U(k,t)=kappa*i*(Y(k,t)-V(k)).
The sum of circle parameters is well-defined without a real lift of gamma^{-1}(V). Define the radial truncation
    X_r(k,t)=V(k)+c_r(U(k,t)),
    c_r(u)=u if |u|<=r, and r*u/|u| otherwise.
This is continuous, including at u=0. At t=0, X_r=Y=V. At t equal to the relative boundary phase of H (a point of S^1, not a continuously chosen real offset), the output is the truncated point Q_r on the straight VQ segment.

The tail segment from Q_r to Q lies in the closed exterior E and misses Gamma at noncollapse, unless it is degenerate at Q itself. Indeed if |Q-V|>r, every point of that tail has distance >=r>b from V, hence cannot be a genuine contact by the definition of b. Its endpoint Q is strictly exterior, so the whole connected tail is strictly exterior. If |Q-V|<=r, Q_r=Q. At collapse the tail is constant at the common genuine vertex. Thus alpha_e(Q_r)/alpha(V) and F_Q are related by a continuous homotopy constant at 1 on Z, and differ by an exponential of a real function zero on Z. The same statement holds absolutely.

This is not a claim that X_r(k,t) is a path to Q with a continuously selected t for H; F_H may have no real lift. The full circle sweep is necessary.

## 2. Every contact is either an actual smaller triple or a fixed-radius chord

Let R be the compact parameter contact relation
    R={(k,t): X_r(k,t) in Gamma},
    G=alpha(X_r)/alpha(V) on R.
Write R_in for its closed subset |Y-V|<=r, and R_cap for its closed subset |Y-V|>=r. They cover R and overlap at equality. On R_in, X_r=V+kappa*i*(Y-V). Thus V,Y,X_r are actual genuine right-isosceles triples with true diagonal X_rY of length sqrt(2)|Y-V|<=sqrt(2)r<M, or a collapsed triple at Y=V. In particular all such contacts have genuine third contact by construction, not by a heuristic continuity argument. On R_cap, |X_r-V|=r>0; all these contacts are genuine noncollapsed chords at exactly one fixed length.

If the complete exact-triple sublevel at diagonal <=sqrt(2)r does not admit the standard relative leg lift, the established compact component extraction gives a smaller essential ACTUAL exact-triple continuum. Hence assume that a continuous lift ell of alpha(apex)/alpha(first diagonal endpoint) exists on that sublevel and vanishes at its collapse set. This is guaranteed if M=M_* is the minimum essential exact-triple scale. For other M it is a meaningful conditional alternative (failure gives a real strict descent below M).

On R_in put
    l_in(k,t)=-ell(X_r(k,t),Y(k,t),V(k)).
This is a continuous real lift of G and is zero where X_r=V. On R_cap, the canonical positive forward boundary offset from V to X_r defines a real lift u_cap in (0,1) (the endpoints never coincide). In particular no small-scale behavior of u_cap needs to be assumed. On their compact overlap define
    q=l_in-u_cap in Z.
It is continuous integer-valued and has finite image. These values refer to actual smaller triples at EXACTLY diagonal sqrt(2)r on the truncation circle.

## 3. A physical connected bridge is forced when the contact lifts cannot be pasted

Suppose no connected component of R_cap meets two different q labels on the overlap. Then there is a continuous integer function j:R_cap->Z agreeing with q on R_in intersect R_cap. Proof: the finitely many compact q level sets on the overlap are disjoint. For each connected component of the compact metric R_cap at most one level set meets it. Separate it from all incompatible compact level sets using component=quasicomponent and finite clopen separation. Obtain a clopen neighborhood of that component meeting at most its one permitted label set. A finite cover by these neighborhoods and disjoint clopen refinement allows a constant integer on each piece, agreeing with the overlap labels. Pieces missing all labels may take any integer. This proves the extension without local connectedness or a finite number of components.

Then l_in on R_in and u_cap+j on R_cap agree on their overlap, giving a continuous real lift l_R of G on R by closed pasting. At t=0 the contact lies in R_in only (r>0) and l_R=0. Conversely the following argument does not require that the existence of a bridge itself rules out all possible lift normalizations.

If there is NO lift on R, for ANY allowed choice of ell there must be a single compact connected component B of R_cap containing two points of the overlap with distinct q integers. Its physical image (k,V,Y,X_r) is a compact connected relation of genuine chords at EXACT length r, containing two actual smaller right-isosceles triangles at its attachments. The difference of their exact-triple lift branches relative to the canonical chord offset is nonzero. This is an actual physical continuum, not just a graph walk of clopen overlap blocks. It need not be path connected, and the third vertex Y need not be the perpendicular completion of X_r on the whole bridge (only at its overlap attachments). We have not shown that the two attachment points lie at the same original base k or that the bridge itself is essential relative to coincidence. Its chord phase alone has the canonical real lift u_cap.

## 4. Degree of the whole clamped loop gives an exact phase relation

Assume a lift l_R is obtained as above, or ANY continuous real lift of G on R exists. In the latter case one may normalize it at t=0: l_R(k,0) is a continuous integer on connected K, hence constant, which can be subtracted. Extend l_R as a real function to the compact K x S^1 by Tietze. Paste the exponential of this extension on the closed interior preimage of X_r with alpha_e(X_r)/alpha(V) on the closed exterior preimage. They agree on R. Thus one obtains a continuous circle map
    Psi:K x S^1 -> S^1,
    Psi(k,0)=1.
No extension of alpha_e independent of the rotating family into Omega is asserted.

Its circle degree n in the second variable is constant on connected K: local constancy follows from uniform closeness of the maps on the circle and the principal quotient argument. Lift Psi on K x [0,1] starting at zero at t=0 by covering homotopy lifting, obtaining L(k,t) with L(k,1)=n. Hence L(k,t)-n*t descends to a continuous real function a(k,t) on K x S^1, vanishing at t=0, and
    Psi(k,t)=exp(2 pi i a(k,t))*exp(2 pi i n*t).
At the genuine endpoint H take t=F_H(k) in circle notation. The output X_r=Q_r is exterior, so
    alpha_e(Q_r)/alpha(V) = exp(2 pi i a(k,F_H(k))) * F_H(k)^n.
Section 1 gives the additional real lift of the exterior tail Q_r->Q, zero on Z. At original collapse F_H=1 (t=0), a is zero as well. Consequently
    [F_Q] = n [F_H]
in the relative circle-phase group modulo real lifts zero on Z; and the same equality holds in the absolute circle-phase group. The proof does NOT require choosing a continuous real argument for the genuine leg phase or a continuous proper boundary arc through collapse.

Thus if the missing-edge phase class is not an integer multiple of the genuine adjacent leg phase class, every cutoff b<r<M/sqrt(2) has either a smaller essential ACTUAL triple (if the smaller sublevel lift fails), or a connected physical fixed-radius bridge as in section 3, for every allowed smaller triple lift. In particular this applies if F_H admits the specified real lift but F_Q does not. No condition of nonzero winding labels or differentiability is needed for this implication. In the special case F_H does lift relatively, one may alternatively take its real lifted boundary-arc path directly, clamp it, and append the exterior tail; contact pasting gives the same obstruction with no loop-degree computation. The loop computation is stronger because it identifies the precise possible escape even when the genuine adjacent leg does not lift.

The integer-multiple alternative is real, not yet excluded. The circle-phase groups here are torsion-free: if F^m admits the specified lift for nonzero integer m, divide that lift by m and correct the residual finite-root-of-unity map by a real locally constant lift (zero on Z in the relative case). In particular if [F_Q]=-[F_H]!=0 on a given fixed-handedness K, a pasted lift would necessarily have n=-1. The previous proper-exterior boundary conservation only computes opposite TOTAL boundary winding numbers on the entire L. It does not imply this equality of classes on every fixed-handedness component, or rule out degree -1. Do not use total winding as if it established integer independence of these two phases.

## 5. Exact limit and next action

The third-contact geometry is now automatic on the rotated boundary path except at its fixed-radius clamp. This directly improves the straight missing-edge path, for which none of the six completion candidates is guaranteed genuine. If the phase relation fails, the obstruction at the clamp is a connected genuine constant-length bridge with two actual smaller triple attachments and incompatible integer branch values, not just a six-candidate gap or an abstract overlap cycle. However the clamp can genuinely contain non-triple chords. The argument does not establish integer independence on the actual proper-degree boundary, nor does it remove the physical bridge. The main closing task is still to force actual third contact across the clamp or to derive a contradiction to the permitted degree relation using the original proper-degree construction. In the fixed-family integer-multiple branch, in particular possible n=-1, no new contradiction is claimed. Keep earlier branches. No new extremal scale or scalar-only Lean lemma added. C4/ROOT OPEN.
