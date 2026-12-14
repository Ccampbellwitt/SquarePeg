# C4-G: Fixed exact triple winding indices and forced short-arc winding

2026-12-14. PAPER LEVEL. Conditional on the proper opposite-side degree and fixed-type reduction of the preceding notes. C4/ROOT OPEN. The three-arc winding identity itself holds for every positively parametrized Jordan curve and every noncollinear triple. This reconnects the fixed-type connected continuum to C4-A genuine arc winding; it does not assume the missing nested-cap propagation theorem.

## 1. Exact three-arc winding identity

Let γ:R/Z→Γ be positive. The direction map (s,t)↦(γ(s+t)−γ(s))/|γ(s+t)−γ(s)| on the ordered cylinder has degree one along the s circle for each 0<t<1. Indeed choose a Schoenflies disk chart of the closed Jordan interior; move γ(s+t) radially in that chart from the boundary to one fixed interior point p, keeping γ(s) fixed. The vector never vanishes (at the start t is nonzero modulo one, thereafter the moving point is interior). The terminal loop p−γ(s) has winding one. This uses no differentiability.

Lift the direction to a continuous real angle Θ(s,t) on R×(0,1). The degree gives Θ(s+1,t)=Θ(s,t)+2π. Swapping endpoints negates the vector, so Θ(s+t,1−t)−Θ(s,t) is a fixed odd multiple of π by connectedness. Applying the swap twice translates s by one, hence that multiple is exactly π.

Take three genuine noncollinear points P1=γ(a),P2=γ(b),P3=γ(c), a<b<c<a+1. Define L_i as the real angle increment of Q−P_i as Q runs positively along the genuine arc from the next vertex to the previous vertex, excluding P_i. Then
  L1=Θ(a,c−a)−Θ(a,b−a),
  L2=Θ(b,a+1−b)−Θ(b,c−b),
  L3=Θ(c,b+1−c)−Θ(c,a+1−c).
Using the swap identity gives L1+L2+L3=π exactly.

Let η=+1 if the geometric orientation of P1,P2,P3 agrees with their positive cyclic parameter order, and η=−1 otherwise. Let β_i>0 be the ordinary interior triangle angles, with sum π. The principal oriented angle from the next vertex vector to the previous one at P_i equals η β_i. The straight closing chord from the previous vertex to the next avoids P_i by noncollinearity and contributes the negative of this principal angle. Thus the integer winding n_i about P_i of the genuine positive arc followed by this closing segment satisfies
    2π n_i=L_i−η β_i,
    n1+n2+n3=(1−η)/2.
The integers are locally constant on the noncollinear cyclic-triple configuration space of this fixed curve. This is an actual index of the original arc plus its straight closure; the arc may cross the closing segment, which does not affect the index because the anchor is avoided. No claim that an individual n_i is nonnegative, bounded, or that the closed trace is Jordan. In particular a reversed triangle requires a nonzero winding index.

## 2. Preserve the full three-index label in a single essential fixed-type continuum

Use the compact ordered boundary L^+, collapse set Z, phase F=α(H)/α(A), and four types T_j of fixed-triple-type-ordered-collapse.md. There exists j for which G_j, equal to F on T_j and 1 elsewhere, has no real lift. On T_j the cyclic order of the three genuine points A,B,H and the geometric handedness are fixed. Relabel the three winding integers of section 1 by the physical anchor labels A,B,H and call the vector n=(n_A,n_B,n_H). It is locally constant on T_j, and its sum is the constant prescribed by η.

For each integer vector n let T_{j,n} be its stratum and define G_{j,n}=F there and 1 elsewhere on L^+. Each such function is continuous: the stratum is clopen off Z and F=1 at Z. To avoid any unsupported inference from an infinite product, choose an open circle arc V about 1 admitting a continuous real argument. The compact subset of L^+ where F lies outside V and the triple is of type j is separated from Z, and is closed since the type is clopen off Z. Local constancy implies only finitely many winding vectors n occur there. Let J be this finite list. The quotient R=G_j/(∏_{n∈J}G_{j,n}) takes all its values in V: outside the selected strata it equals either F with F∈V or 1. Hence R has a real lift. If every factor in the finite product lifted, so would G_j. Therefore at least one G_{j,n} has no real lift.

Apply the preceding relative lifting component lemma to E=closure(T_{j,n}) in L^+. Its noncollapsed part is exactly T_{j,n}; local constancy off Z guarantees no other winding labels appear there. Some compact connected component K admits no real lift of F|K vanishing on its collapse subset. As before F(K)=S¹, K contains a collapsed chord, and for every offset u in (0,1) it contains a genuine triple with that offset. Its entire length ladder reaches at least sqrt(2) min_s|γ(s+1/2)−γ(s)|. Every positive-length configuration in K has the SAME genuine completion, cyclic order, actual real phase level and winding vector n. This is stronger than merely choosing a fixed winding vector at one scale; no path selection or comparable-scale inference is made.

## 3. At least one forced short-arc winding sequence if n≠0

At a collapse of all three genuine points along a sequence, select a common proper parameter neighborhood of their limit; lift their local parameters. Of the three positive arcs between successive cyclic vertices, two have parameter lengths tending to zero (the short arcs), and one has parameter length tending to one (the long arc). The winding indexed by the local middle vertex is that of the long arc; the other two indices are of the short arcs. All short arcs and their straight closures have physical diameters tending to zero by uniform continuity. Their anchors are also approaching the same boundary point. A nonzero index on a short arc is thus a genuine shrinking arc winding about a genuine nearby third vertex. It does not imply a uniform ratio of arc diameter to anchor distance or a nonzero fourth clearance at the shrinking scale.

The ordered-cylinder dichotomy from fixed-triple-type-ordered-collapse.md applies to this same K. In BOTH alternatives there exist two collapse sequences in K with DIFFERENT local middle vertex labels:
- If K meets only one diagonal circle, the two outer-extreme sequences have H preceding both original endpoints and H following both, with fixed local A,B order. The local middle labels are A and B (in either order).
- If K meets both diagonal circles, choose sequences of genuine triples tending to points on each. Such sequences exist: K is contained in the closure of the fixed stratum, but a given collapse point of K need not be a limit of noncollapsed points IN K. To justify the choice, use connectedness and the continuous t-coordinate: choose in K t=1/n and t=1−1/n for n≥2, then extract limits. Each limit is collapsed and u→0 or 1 after a subsequence since F=1 there. For u<t, at t→0 necessarily u→0, and the local order is A,H,B, so H is the middle. At t→1 the local order is B,A,H if u→0, or H,B,A if u→1, so the middle is A or B. For u>t the symmetric conclusion holds: t→1 has order B,H,A with middle H, while t→0 has order A,B,H or H,A,B with middle B or A. These are genuine parameter-order statements, not claims of geometric convexity.

If n≠0, choose an anchor label with nonzero index. It cannot be the middle label on both of the two sequences, so on at least one sequence its complementary arc is short and has that SAME nonzero index at every configuration. In particular, if η=−1 the sum identity forces this alternative. In the one-diagonal-circle case, if n_H≠0 both extreme sequences have the H-anchored short-arc winding. The indices are independent of scale, not a bound on the number of winding returns.

For η=+1 the zero vector (0,0,0) remains possible. The extraction does not prove that the essential stratum can be chosen with η=−1 or n≠0. Even when it has nonzero winding the previous paired-cap results do not automatically supply the same-scale fourth contact: they require geometric return and matching premises, not just an integer index of a chord-closed arc. Preserve the exact winding index and the fixed physical completion label when applying those results.

## 4. Remaining target

There are now two concrete branches: an essential fixed-type continuum with zero winding vector (necessarily η=+1), or one with a nonzero winding vector and a forced shrinking genuine winding arc at its collapse, with positive-length exact triples of the same vector elsewhere in the continuum. For the latter try to use actual winding/return geometry with the original three anchors and protected fourth-completion sign, not arbitrary closing arcs. For the former need exclude the zero-index boundary-phase obstruction by additional global geometry or show that a different essential stratum has nonzero indices. No square, common collapse point, matched scale, or full C4 proof claimed. C4/ROOT OPEN.
