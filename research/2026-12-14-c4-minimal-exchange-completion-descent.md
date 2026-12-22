# C4-G: Minimal genuine exchange scale and strict exterior completion descent

2026-12-14. PAPER LEVEL. Continues equivariant-odd-contact-transfer.md. This eliminates the all-closed-exterior completion alternative at the minimum exchange scale, not the full odd-exchange branch or C4. Uses the earlier fixed-curve clearance and equivariant odd-contact transfer, which remain paper-level.

## 1. Attained minimum of subcritical genuine exchange continua

Assume the odd exterior exchange obstruction at some cutoff d<m_* occurs. The equivariant contact theorem yields a compact connected invariant genuine chord family at length <=d, with no diagonal and odd symmetry defect. Fix d<d_1<m_* and choose ONE real exterior pair lift l on the entire exterior sublevel of length <=d_1, normalized to zero at equality. Put S(P,R)=l(P,R)+l(R,P), a continuous symmetric integer-valued function. Its odd locus on the compact genuine sublevel at d_1 is compact and disjoint from equality. In particular its genuine chord lengths have a strictly positive minimum lambda_1. Every connected invariant genuine family disjoint from equality has odd defect for this lift: its canonical forward boundary parameter offset t in (0,1) satisfies l-t=constant integer, and t(swap)=1-t.

Define e_* as the infimum of max |AB| over nonempty compact connected swap-invariant genuine families lying in the odd locus of the fixed lift and with max length <=d. This class is nonempty by the preceding transfer theorem, and e_*>=lambda_1>0. Compactness of the hyperspace of nonempty compact subsets of the genuine pair space, and closedness of connectedness, swap invariance and odd parity under Hausdorff limits, yield an actual minimizing continuum K with max |AB|=e_*<=d<m_*. Any nonempty connected invariant genuine subcontinuum of K also has maximal length e_*, by minimality. The same minimum is obtained if one allows all genuine invariant odd continua of length <=d_1, because any smaller candidate would automatically have length <=d. Thus the choice of d does not constrain a strict descent. This argument needs neither path connectedness nor relative nonliftability of the ordinary chord phase; odd exchange is a different obstruction. In this branch the genuine angular incidence gives e_*>=2 inradius(Omega) as before.

## 2. Odd symmetry is transported to a perpendicular exterior completion pair

For an ordered chord k=(A,B) in K set
    C=(A+B+i(B-A))/2,
    D=(A+B-i(B-A))/2.
Then (C,D) is the perpendicular pair and swaps when (A,B) swaps. The two diagonal lengths coincide. All four side distances are |AB|/sqrt(2)<=d_1. Consider ANY compact connected invariant subcontinuum K_0 of K on which BOTH C,D belong to the finite closed exterior E=R²\Omega. All relevant pairs have length <=d_1 and endpoints in E. On K_0 define the integer
    n(k)=l(C,D)-l(A,B)-l(B,D)+l(A,C).
Its exponential in turns is one by cancellation of the four exterior phase ratios alpha_e, so n is continuous integer-valued and constant on connected K_0. Under swap of A,B and C,D, add its two expressions. The side terms cancel and give the exact identity
    2n=S(C,D)-S(A,B).
Consequently the completion-pair symmetry defect is odd, and the physical image of K_0 under (A,B)->(C,D) is a compact connected invariant exterior odd family of the SAME maximum length (<=e_*). This proves transport of odd exchange, not ordinary essentiality of the phase. It does not need a continuous choice of which completion is exterior, since both are assumed exterior on this subcontinuum. The hypothesis is critical.

## 3. Strict descent even if one of the perpendicular completions is already genuine

Under square-freeness the chord lengths of K are protected by lambda_1. The fixed-curve square clearance at side length >=lambda_1/sqrt(2) gives a constant mu>0 with
    max(dist(C,Gamma),dist(D,Gamma))>=mu
for every configuration of K. Indeed A,B are genuine, and both completions genuine would be a nondegenerate inscribed square; compactness gives the uniform minimum. On the both-closed-exterior subspace at least one of the two completion endpoints is therefore strictly exterior with this clearance.

Suppose K_0 from section 2 exists. Push the ordered completion pair (C,D) a common arbitrarily small amount into strict exterior using the Schoenflies radial deformation. Use the SAME exterior lift at d_1 throughout. Choose the deformation uniformly so that each endpoint moves by less than epsilon, with
    0<epsilon<min((d_1-e_*)/4,mu/8).
All pushed lengths are <=e_*+2epsilon<d_1, the odd defect is preserved by integer continuity through the homotopy, and the pushed endpoint which was at distance >=mu remains at distance >=mu-epsilon from Gamma. The equivariant odd-contact transfer theorem (whole-segment triangular degree and invariant clopen extraction, sections 1-2 of equivariant-odd-contact-transfer.md) gives a compact connected invariant genuine odd family of ordered contacts X,Y, in that order along a pushed segment C_e D_e. It projects, before the physical pair projection, onto the pushed exterior base. Since X,Y are genuine, the two discarded endpoint subsegments have total length at least mu-epsilon (even if only ONE completion had the protected clearance). Therefore
    |XY| = |C_e D_e|-|C_e X|-|Y D_e|
         <= e_*+2epsilon-(mu-epsilon)
         = e_*-mu+3epsilon < e_*.
This is a UNIFORM strict decrease of the maximal chord length. The family lies in the odd locus of the same d_1 lift, so it is an admissible competitor at a strictly smaller scale, contradiction. No equality-of-length assumption after extracting the contacts, nor uniform clearance of BOTH original completions, is needed. We do not assume a continuous contact selection.

Consequently the closed invariant subset
    E_2={k in K : C,D both belong to E}
contains NO nonempty compact connected invariant subcontinuum. In particular every component of E_2 is paired with a distinct exchanged component. The same finite clopen separation argument as in two-anchor-exterior-lift.md gives a continuous odd selector chi:E_2->{-1,+1} when E_2 is nonempty. This selector is only on E_2; it is NOT a global endpoint ordering on K. The full K is invariant and connected, so E_2 cannot equal K.

Thus every minimizing genuine exchange continuum K contains an actual configuration with at least one perpendicular completion strictly in Omega. This excludes the possibility that the full short exchange obstruction is carried entirely by the exterior-completion region. It does not assert that a chord with BOTH completions interior must occur.

## 4. A protected exact exterior triple if the selected gate sign is exterior

Now use the earlier square-free global completion phase h (K22) on the genuine ordered chord cylinder: h(swap k)=-h(k), and h=0 implies both perpendicular signed distances have the same strict globally selected sign sigma. Its restriction to K is continuous and odd. Hence h=0 at a point of K. If sigma=-1 (selected sign exterior), that point has both completions strictly exterior.

Section 3 supplies another point of the SAME connected K with at least one completion strictly interior. The continuous function
    g(k)=max(f(C),f(D)),
where f is signed distance positive inside, is negative at the gate and positive at the latter point. By connectedness g=0 at some k in K. Exactly one completion is genuine there and the other strictly exterior, because square-freeness excludes both residuals zero. The result is an actual right-isosceles triple (A,B,H) with missing fourth Q strictly exterior, with diagonal <=e_* and >=lambda_1. The missing fourth has the fixed positive clearance mu. This is a genuine new contact at the minimum exchange scale; it is not inferred just from h=0.

One can also obtain the two ordered boundary phase values h=+pi/4 and h=-pi/4 on K. At h=0 the residual pair is centered in the negative-negative quadrant, and any point with a positive residual has |h|>pi/4 in the real branch centered at zero. Connectedness and antisymmetry give both intervening real values. At those levels the corresponding residual is zero and the other strictly exterior. The two ordered levels are exchanged, not necessarily joined inside the exact triple locus. In the case sigma=+1 the gate itself already has both strict interior completions, and this proof gives NO automatic genuine third contact. In particular the earlier proper opposite-domain degree when sigma=+1 is not a substitute for an exchange-invariant exterior-completion family.

## 5. Why this still does not finish C4; next target

The strict descent closes an entire possibility at the minimum exchange scale and gives a protected exact triple in the selected-exterior case. However the exact triple locus on K may split into exchanged components; at every noncollapsed square-free triple the unique genuine completion supplies a discrete ordering label, so exchange invariance of a connected exact-triple family is impossible if it is formulated using that fixed diagonal. We have NOT shown that the triple leg phase is essential relative to collapse. In fact K avoids collapse. The existence of a protected triple at diagonal <=e_*<m_*<=M_*/sqrt(2) is not a contradiction to the minimum essential triple scale M_*. A single exact triple can occur at any subcritical scale without essentiality.

Next use the actual clopen orientation of E_2 and the two protected ordered exterior triple levels to transfer a nontrivial relative phase class to a genuine exact triple family (possibly via new diagonal choices), or force matching of the perpendicular returns in the normalized branch. In the selected-interior case a mechanism forcing a contact from the interior-completion region is still missing. The both-interior lens branch and the earlier missing-side/winding routes remain preserved. No proof of C4 or ROOT. The degree and continuum dependencies remain paper-level; the cancellation and strict clearance arithmetic are the new Lean support.
