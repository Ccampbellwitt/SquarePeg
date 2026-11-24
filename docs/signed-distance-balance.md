# Phase 31: Collapse localization and signed-distance balance

Status: paper-level derivations, not a proof of the general conjecture. The accompanying Lean module checks elementary algebra only, subject to CI.

## Correction to phase 30
For G=(U,V), cyclic relabeling gives (V-(I+J)U,-JU), not the formula previously printed. Its complex determinant is i and its real determinant is +1. The degree cancellation conclusion is unchanged.

## Collapse and shape
For connected cyclically invariant compact rhombus families, Hausdorff limits preserve connectedness and invariance, but removing total collapse can disconnect the limit. Under absence of squares, both signs of diagonal imbalance accumulate at collapse. The normalized graph of Q=(a²-b²)/(a²+b²) should be formed before taking Hausdorff limits: its connected invariant limit contains Q=0, potentially at zero size. This need not be the graph closure for the limiting curve.

A local Lipschitz graph with constant k<1 excludes perpendicular nonzero chords: |u·v| >= (1-k²)|u_x v_x|>0. More generally define A(p,r) as the infimum of absolute cosines between nonzero chord directions in the radius-r neighborhood. Its monotone limit A*(p) exists; A*>0 excludes local rhombi. The exceptional set A*=0 is closed by neighborhood inclusion. Intrinsic square collapse points are contained in rhombus collapse points, which are contained in the angular exceptional set. A proper exceptional subset of the parameter circle carries no ambient winding. Uniform convergence does not preserve angular regularity.

If corresponding chords differ by at most 2 epsilon and the approximating chords are perpendicular, a local angular bound c>0 implies c|u||v| <= 2 epsilon (|u|+|v|)+4 epsilon². Hence min(|u|,|v|) <= 2 epsilon/(sqrt(1+c)-1).

## Quantitative nondegeneration
For cyclically ordered rhombi on uniform approximants to an injective Jordan parametrization, let a>=b>0 be diagonal lengths, epsilon the uniform error, omega the modulus of continuity and nu the inverse modulus. The shorter parameter arc joining the endpoints of b contains an intervening vertex. Its distance from an endpoint is the side length sqrt(a²+b²)/2. Thus
a²+b² <= 4[omega(nu(b+2 epsilon))+2 epsilon]².
In particular b->0 and epsilon->0 imply total collapse. For bounded turning constant C (smaller subarc diameter <= C times chord), a/b <= sqrt(4C²-1), and |Q| <= 1-1/(2C²). With uniform bounded turning and angular regularity of the limit, both approximant diagonals are O(epsilon).

Small-short-diagonal regions are eventually contained in the four largest-gap collapse neighborhoods. Their cyclic quotient supports only winding divisible by four. An odd-winding loop must leave such a region, but its square may still be inside it.

## Sign transport
For nonzero endpoint imbalances, I(a,b)=(1-sign(Q(a)Q(b)))/2 is additive mod 2 and invariant under simultaneous cyclic relabeling. Fourfold lifted cancellation does not imply quotient cancellation.
Let Z be a compact metric rhombus quotient with nontrivial imbalance line bundle lambda, and B a closed collapse region on which lambda is trivial. If the boundary imbalance is nonzero and its sign extends continuously over B, a zero must exist outside B: otherwise extend the boundary magnitude positively (Tietze extension of its logarithm), multiply by the extended sign, and glue to a globally nonzero section, contradiction. For compact metric B, sign extension is equivalent to no component meeting both compact boundary sign sets, by equality of components and quasi-components and compactness. Thus if all zeros lie in B, some component mixes boundary signs. Shrinking such components have connected Hausdorff limits in a collapsed parameter circle after choosing canonical labels. No universal exclusion is proved. Pure rhombus geometry permits arbitrarily small sign-changing families, but this alone says nothing about realization on a fixed Jordan arc.

## Interior and signed distance
Let f be positive distance to the boundary inside, negative outside, zero on the boundary. It is continuous and 1-Lipschitz. For p_k=m+r J^k u, exact squares correspond to f(p_k)=0 for all k and r>0. Any such square has r>=dist(m,Gamma). Centers in a fixed compact interior set give uniform positive scale even under Hausdorff approximation. First-exit radii from interior centers are lower semicontinuous but need not be continuous; the set of all ray intersection radii has closed graph and compact nonempty fibers over compact interior center sets. Centrally symmetric continuous radial graphs admit centered squares by quarter-turn sign reversal.

A largest inscribed disk has contact directions whose convex hull contains zero: otherwise strict separation permits a small center displacement increasing all nearest distances, with compactness controlling the remaining boundary. Caratheodory gives two antipodal or three surrounding contacts, not four square contacts. Maximizing feasible square radius alone has not been shown to force four contacts.

Write f_k=f(p_k), H=min f_k, h=mean f_k, A=f_0-f_2, B=f_1-f_3, C=f_0+f_2-f_1-f_3. Variance=sum(f_k-h)²=(A²+B²)/2+C²/4. H=0 and variance=0 imply exact boundary square. H=0 and variance<=eta² imply max distance of vertices to boundary <=sqrt(2) eta. With positive radius lower bound this yields a compactness criterion.

## Fixed-radius balance theorem (paper proof)
For every r>0 there is a square with all four signed distances equal. This does NOT assert that the common value is zero.

Quarter-turn sends (A,B,C) to (B,-A,-C); ordinary integer degree cancels. Physical vector V=A u+B Ju is invariant. Over the orientation circle modulo quarter-turn, (V,C) is a section of the trivial rank-two bundle plus the Mobius line.

Enclose Gamma in a disk of radius R. On the rotated center box |m·u|,|m·Ju|<=L with L>R+r, A and B have strict inward signs on corresponding faces. Indeed squared distances to each boundary point differ by 4r(m-p)·u, uniformly positive on the positive face, and both compared vertices are exterior. Poincare-Miranda gives opposite-vertex balance for every orientation.

Use reference g(x,y)=R0²-x²-2y². With M=diag(1,2), A_g=-4r m^T M u, B_g=-4r m^T M Ju. Their common zero is m=0, where C_g=-2r²(1-2)cos(2theta). There is exactly one transverse zero modulo quarter-turn. Reference inward signs follow from u^T M u>=1 and |(Ju)^T M u|<=1/2. The homotopy (1-t)g+t f preserves face signs. Relative mod-2 Euler number of the rank-three bundle over the compact rotated disk bundle is consequently one, forcing a zero. Standard relative Euler theory is invoked, not formalized.

On any compact positive radius interval the same box works. A compact connected zero continuum spanning the interval follows from the standard continuation principle (separation of compact zero sets and excision of the mod-2 index). If r exceeds diam(Gamma)/2, all balanced configurations have h<0 since the closed domain has the same diameter as its boundary. Existence of a positive balanced configuration alone does not guarantee it belongs to an essential spanning family.

## Smooth defining functions and interior index
For smooth f, V/(2r)=grad f+O(r²) uniformly on compact sets for C³ f. C/r²=(f_xx-f_yy)cos(2theta)+2 f_xy sin(2theta)+o(1). A positive nondegenerate maximum gives local degree one for translation balance at small radius, and cup product with the Mobius class forces full balance nearby.

For a smooth defining function of a smooth Jordan domain with nonvanishing boundary gradient, the inward gradient has degree one on the domain. At sufficiently small r the translation degree persists, all its interior zeros are separated from the boundary and the full-balance relative mod-2 index inside is one. To identify this with the positive-h index, use a compact boundary collar with nonvanishing gradient: for small r any center of a positive balanced square is within r of the closed domain, and no translation zeros occur in that collar. Thus all positive balanced zeros are accounted for by the interior index. At large r the positive index is zero. If no exact boundary square occurs over the positive radius interval, the compact positive zero set is separated from negative zeros and its index is conserved by excision and homotopy invariance, contradiction. This recovers a known smooth case at paper level, not a novelty claim.

## Open obligations
- Verify the topology arguments independently and formalize them; the Lean file contains only algebra.
- For arbitrary Jordan curves, a smooth defining function can have vanishing boundary gradient. Regular positive superlevels may have multiple components and holes; their total index requires separate justification.
- Prove a nonzero positive-h index at a fixed positive radius for arbitrary Jordan curves, or another mechanism preventing the essential index from escaping at r=0.
- Alternatively establish persistent odd rhombus monodromy and eliminate sign-mixing collapse.
- No proof of the general Square Peg conjecture is claimed.
