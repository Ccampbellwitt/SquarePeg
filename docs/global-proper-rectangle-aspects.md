# Complete unmarked non-square rectangle classes at both aspect sides

Independent conditional audit. Assume the square-free hypothesis and the **complete** odd fixed-support predicted-side degree obtained by the unmarked P-diagonal recut ([matching-support square](unmarked-matching-support-square.md)), not an arbitrary marker projection or component. At P=P0, the selected full true cells avoid P0 and the selected genuine labels are old n=0, a=-b!=0, p=-a, r=a, alpha=beta=0; actual positive boundary order X,Y,Z,P. P0 is uniquely exposed. Retain those same genuine split-loop labels, actual order and fixed true cells below. In particular p is the loop P->X closed by XP about Y, and r is the loop Z->P closed by PZ about Y. No old marker M, lambda, W or q is retained.

Put A=-i(X-Y), s=|A|. In five real variables x,y,z,rho,sigma the four real rows are the two complex residuals

    P0-X-rho A=0, Z-Y-sigma A=0.

The known odd entry is sigma=1, 0<rho<1. All true triangles and both genuine P-split triangles stay nondegenerate when s,rho,sigma>0. Cell/label classes are relatively clopen in each compact positive root band: the only straight closure chords used in the loops miss their observer by the explicit trapezoid coordinates; boundaries of retained cells cannot meet a protected observer.

## Two rectangle exits

Let D be curve diameter and delta=dist(P0,closed X-cell)>0. On every actual root rho s>=delta, sigma s<=D, s<=D.

1. Low wedge 0<rho<=sigma<=1. Here s>=delta and rho,sigma>=delta/D. Compact, all non-designated walls clear. The face sigma=1 is the given odd degree. The remaining face rho=sigma is an actual rectangle. Its corner rho=sigma=1 would be a positive square, excluded, so rho=sigma<1 has odd degree by compact mod-two boundary balance.

2. High rectangle wedge 1<=rho<=sigma. First use the prior high box 0<rho<=1<=sigma. It is compact by the same estimates, and transfers the entry sigma=1 to the odd face rho=1,sigma>1. This is precisely the entry to the high rectangle wedge. Compactness of the latter needs a new argument: if s_j->0, then X_j,Y_j->C with C!=P0, and k_j=sigma_j/rho_j lies in [1,D/delta]. After taking limits k_j->k>=1,

       Z_j=Y_j+k_j(P0-X_j) -> C+k(P0-C).

   A uniquely exposing linear functional L at P0 satisfies L(P0)>L(C). Therefore k>1 would give L(lim Z_j)>L(P0), impossible. Hence k=1 and Z_j->P0. Inverse Jordan continuity and actual order X,Y,Z,P imply that Z_j->P0 is the *short* positive parameter arc (its complementary arc contains remote X_j,Y_j). The chord P0 Z_j is short too. Its loop winding r about Y_j is zero for all sufficiently large j, contradicting r!=0. Thus s has a uniform positive floor on the high wedge, bounding rho,sigma above by D/s. Boundary balance now gives odd rho=sigma>1 on the only remaining face; the corner square is excluded.

These are degrees of actual complete fixed-support rectangle classes on each aspect side, including nonregular roots. This use of boundary parity does not require any pointwise continuous choice of roots or equality between old marker and new rectangle branches.

## Release P globally, with no inherited marker bits

In four actual parameters x,y,z,p use three real rectangle residuals

    P-X-(Z-Y)=0  (complex),
    dot(X-Y,Z-Y)=0  (real).

Select exactly the positive rectangular orientation Z-Y=sigma A with sigma>0 and sigma<1 (respectively sigma>1), keeping the same actual cyclic order and old genuine n/split labels and true cells. The shape ratio is the continuous readout sigma=dot(Z-Y,A)/|A|^2. At fixed P=P0 the complete selected class agrees with the corresponding face above: eliminate rho=sigma graph variable via a nonzero coefficient, and eliminate p=p0 via the fixed actual parameter. Thus both complete global rectangle classes have odd fixed-P=P0 degree in four real rows.

Properness requires ruling out partial rectangular collapse in *both* directions. If s=|X-Y|=|P-Z| tends to zero but width w=|Z-Y|=|P-X| does not, then X,Y coalesce and P,Z coalesce at a distinct point. The positive arc Z->P is the short one by actual order and inverse continuity, so its chord loop winding r about Y vanishes, contradiction. If w tends to zero but s does not, then P,X coalesce and Y,Z coalesce, and the positive arc P->X is short with chord loop winding p about Y zero, contradiction. Thus any degenerating side forces both lengths to zero and all four points coalesce. For a compact nondegenerate size band, both lengths are bounded below, all four parameter gaps are bounded below, and no limit changes aspect side without a square. Conversely on any compact directed pair-gap band the whole rectangle has both lengths bounded below by this joint collapse result. All retained split labels remain genuine and locally constant throughout.

For the X->P positive directed gap h, h_P0(X) lies uniformly in (0,1) on the retained X-cell because that closed cell avoids P0. The appended scalar h-h_P0(X) gives exactly the fixed-P=P0 row, by graph elimination with the actual parameter lift. Homotope its graph to h-h* in a compact interior gap band containing the graph range and h*: strict signs at both walls hold, and above properness prevents any collapse/other boundary root. Hence each full actual rectangle class sigma<1 and sigma>1 has globally odd mod-two X-P gap degree. Unlike previous near/beyond marker recuts, there is no fifth boundary marker to project out, nor a weight on the four actual rectangle roots.

## Remaining issue

This does not identify their parameter carriers, force a rectangle with aspect one, or guarantee a common support row other than the original P0. Both aspect classes are genuinely disjoint and can in principle return through joint collapse. The exact nonzero split labels impose protected X,Y,Z and an opposite-color P; an additional global metric or degree principle would be needed to contradict this. No claim of the unrestricted conjecture or Lean certification is made.

At every boundary parameter outside the common closure of the three true cells, either aspect class admits an odd fixed-P row: use the four-mark gap colors, then recut an odd P-wide gap from a cell whose closure omits that parameter. Each complete aspect selection can separately be localized by nested odd clopens and compact parameter continuation to one positive-size family over each compact interval of such parameters. This is a global sweep of actual rectangular corners, not just the initial support. The two aspect families need not share a rectangle or connected rectangle-only component. Independent Erdos audit confirmed the clean rectangle boundary degrees, genuine labels, global properness and graph recuts. Lead and Euclid independently derived the upgrades.
