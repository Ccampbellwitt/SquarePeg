# The nonacute collinear wall is proper and has only protected marks

Conditional paper geometry and degree for the [actual nonacute parallelogram fan](global-nonacute-parallelogram-fan.md). This describes its angle-pi boundary and proves zero complete wall charges. It does NOT prove wall roots absent or rule out two branches reconnecting through the wall.

## Exact complete collinear selection

As before P is an actual mark, v=X-P, u=Z-P, Y=P+v+u, and actual cyclic order X,Y,Z,P, with the same fixed true cells. The six genuine P-split labels are

    a=wind(Y→P+PY;X), b=wind(P→Y+YP;Z),
    p=wind(P→X+XP;Y), r=wind(Z→P+PZ;Y),
    alpha=wind(X→Y+YX;P), beta=wind(Y→Z+ZY;P).

On the original positive parallelograms a=-b!=0,p=-a,r=a,alpha=beta=0. Two old true observer loop windings at X,Z are zero (denote w_X=wind(Y→Z+ZY;X), w_Z=wind(X→Y+YX;Z)).

At angle pi (u/v negative real), split into |v|>|u| and |v|<|u|. Keep four distinct actual marks and only genuine labels. P is in the open segment XZ, Y in the open segment from P to the longer-leg endpoint. Thus chord PY avoids X,Z and a,b are genuine. Old X/Z observer chords YZ,XY avoid their respective observers in either case: retain w_X=w_Z=0. Surviving split labels:

- |v|>|u|: retain r=a and alpha=0 (chords PZ,YX avoid Y,P respectively); p,beta undefined on collinear configuration, no wall values assigned.
- |v|<|u|: retain p=-a and beta=0; r,alpha undefined.

These are COMPLETE admissible wall classes, not necessarily actual limits of noncollinear roots. Their residuals in the four actual parameters are complex Y-P-v-u=0 and real det(v,u)=0, retaining dot(v,u)<0 and designated strict unequal-side aspect. All retained labels are genuine and clopen on positive distinct collinear roots.

## Protection and whole properness

X,Z wide by nonzero genuine a,b. Y wide by surviving nonzero r or p. P strictly inside convex hull since a strict convex combination of interior wide X,Z. Thus all FOUR wall marks avoid every support, independent of undefined loop labels.

For |v|>|u|, if |u|→0 with |v| bounded below, Z,P coalesce while Y remote. Actual cyclic order and inverse Jordan continuity make Z-to-P the short arc, and its chord loop cannot wind about remote Y, contradicting r=a!=0. If |v|→0 then both legs do. In other aspect, symmetric short P-to-X argument using p!=0 applies. At positive leg sizes remaining possible collision is equal legs (Y=P); their two complementary actual arcs contain remote X,Z, impossible. Hence positive size bands compact with distinct order/labels/cells, and any side degeneration forces full collapse uniformly in geometry and parameter. Closed positive directed-gap bands likewise compact. Each complete wall class satisfies marked gap theorem; since every mark protected, EVERY pair gap degree zero (also each clopen compactified refinement). No claim of no roots.

On each compact actual P interval in E (complement of common X/Y/Z cell closure), full collapse excluded, both side floors positive, ratio bounded above/below and away from -1 (forbidden Y=P collision). Ordinary fixed-P degree in three actual free parameters constant over E for each complete wall class and each clopen compactified refinement. At original exposing P0 no wall roots because P intrinsically non-supporting. Thus all these fixed-P degrees identically zero throughout E.

## One-sided degree at the angle-pi face

Extend the actual positive nonacute fan by adding these COMPLETE admissible wall classes, then compactify. Over compact P intervals in E this extended zero set is compact near the angle-pi face; no partial collapse or k=-1 degeneracy in approaching sequences. Surviving labels provide exact local clopen isolation from positively oriented side: on genuine positive triangles winding sum zero, so in first aspect, near a wall root, surviving a,b,r,alpha force p=-a-alpha=-a and beta=-b-r=0; in other aspect analogous missing labels follow from same sums. Thus original full positive class near wall precisely selected by these surviving genuine labels and old two zeros, not unsupported truncation. Old n_Y=0 on positively oriented parallelograms follows as before from p+r=0 and vanishing straight triangle correction at Y.

For a clopen subset of compactification of the EXTENDED fan (including ALL these wall roots), ordinary fixed-angle row degree in each strict aspect for g approaching pi equals corresponding exact wall degree, by same-label compact continuation. For each compact P interval in E take g sufficiently close to pi that no selected equal-leg root occurs (Y=P impossible in limit). Determinant row and angle row are locally equivalent up to nonzero factor near pi; mod-two comparison valid at wall. Thus each complete compatible localized near-wall face has zero degree. One-sided isolated wall roots without positive continuations are included; their local contribution on the continued row is zero. Do not compare arbitrarily truncated wall roots with complete wall charge.

## Remaining obstruction

The global compactified three-ray fan can still include positive collinear configurations even though complete wall charges vanish. An odd component can have two branches approaching the SAME wall component with cancelling local charges. A clopen subset of truncated positive nonacute band need not extend to clopen subset of full extended compactification, so cancellation does not show its wall-branch charge vanishes. Excluding zero-net wall reconnection (or coupling rectangle aspects through noncollinear configurations in square-forcing way) remains open. Acute g=0 wall has different chord-observer degeneracy and is not covered.

Euclid's conditional paper theorem; no Lean topology or unrestricted square theorem asserted.
