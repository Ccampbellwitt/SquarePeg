# Signed winding concentration implies dense same-direction radial returns

## Quantitative theorem (paper proof)

Let a smooth embedded oriented subarc gamma have chord-closed signed winding area of absolute value at least c>0, as in the previous winding-concentration note. Choose a center z off the chord-closed path, within distance d of its first point, where d is the subarc diameter. Put R=2d; the entire closed path lies within distance R of z. Assume pi R² <= c. Then there exist a ray from z and a dyadic radial shell (r/2,r], r=R*2^(-k), containing strictly more than c/(16 pi R r) distinct points of the subarc at which the arc crosses that ray transversely in the same angular direction. If the count N is at least two, two such points have separation at most 32 pi R r²/c. The constants are conservative.

Proof. Reverse orientation if necessary so the chord-closed signed area is at least c. In polar coordinates about z, with a continuous angular lift on the open subarc and on the closing chord, twice signed area is the closed integral of radius² dtheta. The angular variation of the closing straight segment avoiding z is at most pi (including the collinear same-direction case), so its weighted contribution has absolute value at most pi R². Hence the open subarc satisfies integral radius² theta'(t) dt >= 2c-pi R² >= c.

By the one-dimensional change-of-variables/area formula for the smooth angular lift and reduction modulo 2pi,
  integral radius² theta'(t) dt
    = integral_0^{2pi} sum_{t: theta(t)=phi mod 2pi} sign(theta'(t))*radius(t)^2 dphi.
For almost every ray angle phi, the crossings are transverse, avoid the endpoints, and are finite, by Sard's theorem in one dimension, compactness, and bounded angular range. The integral is at least c, so there exists such a ray with signed weighted sum at least c/(4pi) (the average is at least c/(2pi)). Discard the negative crossings; the positive weighted sum is at least c/(4pi).

Let N_k count the positive crossings in the kth dyadic shell (R*2^(-k-1),R*2^(-k)]. If every N_k <= c*2^k/(16pi R²), then the positive weighted sum is bounded above by
  sum_k N_k*(R*2^(-k))² <= [c/(16pi)] sum_k 2^(-k) = c/(8pi),
a contradiction. Therefore some shell has N_k > c*2^k/(16pi R²)=c/(16pi R r). Since the arc is embedded, the crossing points on that ray have distinct radii. Sort them radially. The sum of their N-1 consecutive radial gaps is at most r/2 (using r is enough). Thus one gap g satisfies (N-1)g <= r. Since N>=2, N*g<=2r and the count bound gives g <=32pi R r²/c.

This result is invariant under reversal of the initial signed area (the common angular direction may be negative instead of positive). It is about same-direction crossings of a *single ray at a common radial scale*, not a claim that whole turns remain in that annulus.

## Consequence for shrinking winding-concentration sequences

If d_j ->0 and |signed winding area|>=c, choose centers and radii as above. For all sufficiently large j the hypotheses apply. The counts N_j diverge because r_j<=R_j->0. At least two same-direction radial crossings have relative gap
  g_j/r_j <=32pi R_j*r_j/c ->0.
Indeed the ratio tends to zero at least quadratically in the outer diameter scale. This gives a more concrete necessary feature of every smooth approximation sequence for a hypothetical square-free Jordan curve.

The bound does not force the neighboring strands to remain close away from the ray, nor provide a uniform transverse slope or common graph chart, nor force an actual square on the limit curve. The approximating arcs may become arbitrarily complicated and all radii shrink. It is not valid to infer a nondegenerate limiting square from the existence of such return points alone.

## Related work and next step

A publicly available October 2026 research note, https://tangled.org/zzstoatzz.io/notes/blob/bd1daa7761bbe44c52cf2f8f7cc8791106227dbd/math/geometry/squares-at-a-spiral-point.md, proposes degree arguments for monotone and nearly monotone divergent-area spirals. The note explicitly reports AI-only checking and no human mathematical review or formalization of its main claims. We record it as relevant informal work, not an established theorem used here. The present radial return argument does not require monotone radius or angle and is independent of those claimed spiral theorems.

The remaining task is to turn high same-direction crossing density into coherent four-strand square-producing geometry, or an index cancellation argument uniform at a fixed positive cutoff. In particular, nearby crossings on a ray alone do not guarantee a transverse square or a robust four-arc degree box. Further hypotheses would need proof. This PR includes Lean scalar arithmetic for the dyadic budget and gap estimate only, not the polar change-of-variables theorem or full geometric result. No general Square Peg proof is claimed.
