# Short reverse diagonals distinguish two pure diagonal families

**Conditional paper argument.** The [Lean result](2026-12-19-c4-joint-proof.md)
uses the neutral projection. This note tests a different branch.

Assume two connected increasing exhaustions by genuine positive
exterior parents on the same curve under square exclusion. Each
has witnesses at both ends. Use the unchanged-acute case of [diagonal-filter](2026-12-19-c4-diagonal-filter.md) at
t=p=−1, v=0, with n₁≠n₂. Thus the CD,DB,BC positive parameter
gaps have DB long on the lower sequence and CD long on the upper.
The limits of (U_C,U_D,U_B) are (n,n,n+1) and (n,n+1,n+1),
and n=p−q. The full clopen labels on each family are fixed.
No common tip or genuine connection between the families is used.

For the exterior H readings the unrounded formulas on the short
pair (A,B*) are χ(H,A)−χ(B*,A)+1/8 and χ(H,B*)−χ(A,B*)−1/8.
The exact interior readings are ψ(A,H)−χ(A,B*)+1/8 and
ψ(B*,H)−χ(B*,A)−1/8. At a short actual H the corrections
from the latter pair to the rounded exterior ones are
(−[earlier], [later]). This identity needs no exclusion of
reversed triangles.

Test the short ordered pair (A,B*)=(B,C), writing the original
parameters in the order b−1<c. In [side-jump](2026-12-19-c4-side-jump.md) §5 notation
G=D actual and H=P exterior. On **both** collapsing sequences

    r=x,     s=x+1,     h′=j′=x−n.

Indeed K_C=p−q−x=n−x, K_B=−K_C and the two unrounded exterior
readings in [side-jump](2026-12-19-c4-side-jump.md) §6 are U_C−K_C and U_B−p−K_C−1.
At actual G use h′=K_B, j′=−K_C. All these equations are exact
for the indicated rounded readings sufficiently near each end.
G is later at the lower DB-long end (lift d>c), earlier at the
upper CD-long end (lift d−1<b−1).

If x₁≠x₂, compare lower to lower in the two families, or upper
to upper. Either comparison forces separately an earlier H hit
and a later H hit. Use the binary thresholds on r and s, respectively,
strictly separating their two integer values, using r′,s′ on the
interior. Their endpoint values are unambiguous since H is strictly
exterior. The resulting triangles have reverse order in (A,H,B*).

If x₁=x₂, the lower-to-lower comparison forces an earlier G hit
by a threshold on h versus h′, since h=h′ at both later hits.
Likewise the upper-to-upper comparison forces a later G hit by
a threshold on j versus j′, since j=j′ at both earlier hits.
The resulting triangles have positive order in (B*,G,A).

More precisely every integral step crossed between the specified
readings works. For a first-coordinate threshold [r≥k] or [h≥k]
the exceptional locus is an earlier contact with interior reading
k, and for a second-coordinate threshold [s≥k] or [j≥k] it is
a later contact with interior reading k−1. This is the swap rule
of [side-jump](2026-12-19-c4-side-jump.md) §§5–6 and [jump-record](2026-12-19-c4-jump-record.md). At the two genuine comparison
endpoints only **nonexceptional** contacts are possible even in
the G case. Localized degree of the exceptional locus is a signed
unit by pasting the bit off it. For the core pair with distinct x,
these are r′=0 and s′=0 respectively. For the core pair with
equal x, the lower comparison gives h′=x+1 and the upper gives j′=x.

The short-sector extraction in [separate-transfer](2026-12-19-c4-separate-transfer.md) §1 works without
change using the complement of the exceptional locus for that
single threshold. For the G comparison the parent G hits are
actual. In the short strip earlier and later are relatively clopen
on these hits. Trim within the nonexceptional order and use the
compact cut there. The endpoints on each trimmed compact family
remain nonexceptional, even when they are ordinary contacts of
that prediction. Use a bounded convex short strip containing both
real tips with slack. Apply [side-nested](2026-12-19-c4-side-nested.md) §3 to the scalar jump
on this strip (with the single-coordinate gauge of [both-shell](2026-12-19-c4-both-shell.md)).
This gives a nested connected family of genuine contacts of each
indicated type, with fixed missing sign, having the corresponding
strict retreat witness at every sufficiently small exact full
running radius. At a cutoff in the open strip the contact locus
is clopen among zeros, and each bit difference is a fixed signed
unit there, so exactly the same supported-component proof applies.
For H as well as G the inward-disk argument uses only that the
prediction is at radius |A−B*|/√2 about either endpoint, which
holds for both. If the two compared families approach different
tips the shrinking straight comparisons approach their entire
intervening interval. The conclusion need not be localized at
one point.

This argument alone does not identify the new families with each
other or with either input family, nor require a second long-gap
type. In particular it does not assert a path joining the original
families in an open sector.

## Two readings in the reverse-order case

If x₁≠x₂ the preceding argument gives more. The [signed refinement](2026-12-19-c4-diagonal-bridge.md) keeps both short rules. Use lower-to-lower
comparisons, with the two endpoints in fixed lifted orientations.
For each stage also compare upper to upper, using the lifts from
the same two respective parent stages. Take the horizontal endpoint
limits of the lower comparisons to be a₁,a₂ and of the upper ones
to be h₁,h₂. The entire diagonal projection of either parent
stage lies in H exterior. Thus there are global H exterior paths
joining corresponding lower and upper comparison endpoints,
by connectedness and openness.

Apply the selected-class proof of [separate-transfer](2026-12-19-c4-separate-transfer.md) §2 with
the full restricted contact set now H actual in reversed order,
at the fixed value of r′ (or s′ for the later test). This value
is a global clopen restriction by the exact chord identities
at an actual mark. As there, the scalar degree on a global clopen
on the lower comparison equals the unweighted degree there on
the upper comparison. Weight by the earlier (respectively later)
position on the first lower comparison and use the sector paths
of §1 there to obtain compatible weights. Consequently the nested
supported component meeting the selected lower trigger must also
meet either the other short position on that same comparison
or the upper comparison. The scale rerouting uses this selected
position throughout and is unchanged.

In the first case one obtains different long-gap types in the
same genuine reverse-order family. In the second the other
limiting tip lies in the closed interval between h₁,h₂. If its
position is the same even for two originally different limiting
coordinates, further restrictions follow. Indeed use coordinates
(A,H,B*) in the direct geometric order. At an earlier contact
with horizontal limit z, the CD and DB projected gaps (in the
original notation C=A,D=H,B=B*) tend to one and zero.
At a later contact they tend to zero and one. The relative
closures of either side projection and the same side projection
of an original family are disjoint by uniqueness of the predicted
triple and their different orders. Thus two earlier limiting
positions connected in this way cannot strictly straddle any
translate of h₁ or h₂ by [boundary access](2026-12-19-c4-strip-access.md)'s seam argument applied
to the upper CD boundary. For two later positions the same
statement holds with a₁,a₂ and the lower CD boundary. The
argument works also for coincident original coordinates:
a CD crossing goes from aᵢ at gap zero to hᵢ at gap one
even if these give the same physical tip. There is no strict
separation conclusion when a position equals the boundary value.
