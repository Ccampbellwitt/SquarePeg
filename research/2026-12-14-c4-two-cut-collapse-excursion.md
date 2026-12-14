# C4-G: Two genuine boundary cuts force a specific collapse excursion

2026-12-14. PAPER LEVEL. Continues variable-radius-rotation-obstruction.md, returning to the original straight missing-edge contact relation to retain both other genuine vertices. This does not establish equal-leg inheritance. It eliminates an explanation of the phase obstruction based only on a remote third point, and supplies a two-sector restriction on actual shrinking boundary arcs. C4/ROOT OPEN.

## 1. The original geometric relation, with both genuine cuts retained

Let K be a compact connected exterior-missing exact triple family with fixed cyclic order and handedness off its collapse set Z. Label V as the genuine endpoint adjacent to the missing vertex Q, H as the other genuine adjacent vertex to V, and B as the genuine vertex opposite V. Thus Q=V+kappa*i*(H-V), B=H+Q-V. All four coalesce at Z. Assume the missing-edge phase F=alpha_e(Q)/alpha(V) has no real lift zero on Z (absolute nonliftability also suffices).

Let R be the compact PHYSICAL genuine contact relation (k,X) with X in the closed straight segment VQ and in Gamma. Put Z_R=pi^{-1}(Z); each such fiber consists of the one point X=V=H=B. In fact X=V is permitted at noncollapsed k as well. By contact pasting the phase G=alpha(X)/alpha(V) has no real lift zero on Z_R, even without requiring zero on noncollapsed X=V contacts. All its physical VX lengths have a strict bound below max_K |VQ|; original H and B need not be shorter than the cutoff for smaller exact triples.

Off Z_R, H and B are both distinct from V and X, by the square geometry and the fact that X is on the missing side. Define tau(P,R') in (0,1) to be the canonical positive boundary parameter offset for distinct genuine endpoints. On R minus Z_R set
    l_H=tau(H,X)-tau(H,V),
    l_B=tau(B,X)-tau(B,V).
These are continuous real lifts of G with values in (-1,1), even at X=V (both are exactly zero there). This construction applies also to any actual right-angle relation (V,X,Y) in the preceding note with X allowed to equal V but Y distinct from V: cut at Y. It does not require Y to be near V. Thus on a compact family with a uniformly noncollapsed genuine cut point, this relative phase can always be lifted zero at X=V. In particular for the full straight contact relation, the only place these particular lifts can fail to extend by zero is where the ORIGINAL triple collapses, not an X=V subchord collapse with remote H or B.

## 2. Split the genuine contact relation by its actual cyclic order

Since the original cyclic type is fixed, let U and W be the two genuine cut points in their positive forward order from V (so {U,W}={H,B}, and 0<tau(V,U)<tau(V,W)<1). These labels are fixed on the original noncollapsed family. Define two disjoint relatively clopen subsets of R minus Z_R:
    R_mid: X is strictly on the positive boundary arc from U to W avoiding V;
    R_out: all other contacts, INCLUDING X=V.
The endpoint cut points U,W cannot equal X off Z_R, so the decomposition is indeed relatively clopen, including at X=V. On R_mid the canonical u=tau(V,X) satisfies tau(V,U)<u<tau(V,W). On R_out at X distinct from V the two cut lifts l_U,l_W agree. This follows directly by writing, for a cut P distinct from V,X,
    l_P = u-1 if tau(V,P)<u,
          u   if tau(V,P)>u.
At X=V both are zero. In particular on R_out the cut values cannot be made incompatible merely by choosing one of the two cuts instead of the other.

Define G_mid to equal G on R_mid and 1 elsewhere, and G_out to equal G on R_out and 1 elsewhere. They are continuous because the only possible interfaces between the two relatively clopen pieces occur over original collapse, where G=1. Their product equals G on R. At least one of them has no real lift zero on Z_R, by the original contact-pasting obstruction. The same argument holds absolutely if that stronger obstruction is given.

The following alternatives are precise consequences; they do not assume either piece is connected.

## 3. Middle-sector alternative: two forced local orders on shrinking actual arcs

If G_mid has no relative lift, there must be sequences of actual contacts in R_mid for which the forward offset u tends to 0 AND sequences for which it tends to 1 as the original triple collapses. Proof: on R_mid the canonical u is a real lift in (0,1). At any limiting point in Z_R, all physical vertices coalesce, hence the only possible limiting u values are 0 or 1 by continuity of alpha. If only the 0 approach occurs, extend u by zero on the closure's collapsed subset and paste zero outside R_mid; if only the 1 approach occurs use u-1. If neither occurs, R_mid has no collapsed limits and one can use u on this clopen set and zero elsewhere. Each would be a forbidden relative lift.

More strongly, restrict G to the compact closure of R_mid. It cannot have a relative lift there, or pasting zero off the stratum would lift G_mid. Compact connected-component extraction yields ONE compact connected component C with this relative obstruction, and on that same component both offset approaches occur. Every noncollapsed contact in C belongs to R_mid (the stratum is relatively closed away from Z_R). In particular the actual cyclic order V,U,X,W is fixed on its noncollapsed part. This is an actual four-point relation, not a continuous choice of X or a family of exact smaller square triples.

For a u->0 collapse sequence, tau(V,U)<u forces U to lie in the short positive parameter arc V->X whose length tends to zero. For a u->1 sequence, tau(V,W)>u forces W to lie in the short positive parameter arc X->V whose length tends to zero. Both types occur on C, though the original collapse points or rates need not match. Since U,W are respectively H or B, their physical distances from V are s=|VQ| or sqrt(2)s, while |VX|<s at every noncollapsed contact. Thus in EACH sequence the short genuine arc between the short-chord endpoints contains one of the actual original vertices farther from V than X is. The forced order selects opposite original cut vertices in the two sequences. This is stronger than saying a short chord has a third point somewhere on Gamma; the farther vertex occurs on the shrinking parameter arc itself.

## 4. Outside-sector alternative: both original vertices on the same shrinking arc

If G_out has no relative lift, use the common cut lift l=l_U=l_W on R_out. If it tended to zero at every original collapse limit, it would extend by zero at collapse and paste zero outside R_out, contradicting nonliftability. Therefore some sequence in R_out tending to Z_R has l not tending to zero. Passing to a subsequence gives l->+1 or l->-1, since its exponential tends to one and l in (-1,1). Noncollapsed X=V cannot occur along this subsequence, since l is zero there.

If l->+1, the formula in section 2 gives u->1 and both tau(V,U),tau(V,W)>u. Thus BOTH H and B lie in the actual short positive parameter arc X->V, whose parameter length tends to zero. If l->-1, the formula gives u->0 and both tau(V,U),tau(V,W)<u, so BOTH H and B lie in the actual short positive parameter arc V->X. In either case a single shrinking genuine boundary arc with endpoints V,X contains the two original other genuine vertices, including the one at distance sqrt(2)s from V. In particular its diameter is at least sqrt(2)s>sqrt(2)|VX|. This is an actual overshoot on the original curve, with a quantitative diameter ratio independent of the shrinking scale. It does not imply an unbounded ratio or contradict uniform continuity.

As in section 3, G restricted to the compact closure of R_out has no relative lift (otherwise paste zero on R_mid), so one may first extract a connected component carrying the obstruction, then apply the same common-cut argument there. At least one of these forced two-vertex excursions occurs within that component. The common cut lift is not asserted to be the only possible lift; if it did extend it would contradict the obstruction, which suffices for the necessary excursion. The converse (a bad sequence alone implies nonliftability) is NOT claimed, since different integer corrections on components may remove the mismatch.

## 5. What this says about the unequal-leg collar escape and what is still missing

On the variable-radius genuine right-angle relation, a cut at the longer genuine leg point Y gives the continuous lift tau(Y,X)-tau(Y,V) wherever Y!=V, even when X=V. Since |VX|<=|VY| in the clamped part, collapse of Y to V forces collapse of X as well. On the unclamped part both legs have equal length. Thus if the relative lift on the whole radius relation is impossible, at least one sequence has both legs collapsing with the longer point Y on the shrinking parameter arc between V and X; otherwise this cut lift extends by zero at full collapse. This is the single-cut analogue of section 4, and specifically excludes attributing the nonliftability to a subchord collapse with a remote Y alone. It does not eliminate every mixed or collar attachment in the earlier fixed-lift bridge construction: those labels also depend on the prescribed smaller exact-triple lift, not just the cut lift.

The two-cut decomposition above is stronger on the straight missing edge because it retains the original actual triple and both cut points with their fixed cyclic order. It directly identifies the actual arcs on which to apply the earlier paired-cap and genuine winding constraints. It does not prove that the overshoot excursions are impossible on a square-free Jordan curve, or that the unequal legs reach equality with essential phase. The bound on |VX| is strict, but the original H,B are not new smaller exact completions. No smaller essential exact triple or fourth square vertex is obtained. No new scale or scalar-only Lean lemma added; topology remains paper-level. C4/ROOT OPEN.
