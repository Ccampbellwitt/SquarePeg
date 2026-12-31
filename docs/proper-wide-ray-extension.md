# Proper wide ray extension of the beyond-leg class

**Conditional paper-level degree and compactness, not unrestricted square closure.** Start with the actual globally proper odd beyond-leg selection: normalize \(Y=0,X=i,P=1+i,Z=\sigma\), \(\sigma>1\), with X,Y,P an actual right-isosceles triangle and new prediction R=1. (Normalization is by the nonzero original leg, so physical sizes are rescaled in this display.) The four actual marks have positive cyclic order X,Y,Z,P; X,Y,Z are protected via genuine labels. Retain original rectangular triangle XYZ winding vector n=0, P-split labels \(a=-b\ne0,p=-a,r=a,\alpha=\beta=0\), and the actual fixed true cells. In particular \(b\) is the nonzero winding at Z of the opposite arc \(P\to X\to Y\) closed by YP in the genuine triangle Y,Z,P, and \(r\) is the nonzero winding at Y of \(Z\to P\) closed by PZ. The new actual beyond-leg Z is proper as the new true side shrinks, as proved in [the preceding recut](global-proper-beyond-leg.md). A fixed uniquely exposed support P remote from the true cells has odd original localized degree under that recut, with the new true/split labels retained. We use complete geometric ray fibers at that support row, not a single chosen root.

## Exact complete ray levels

Use the positive ray beyond Z along the straight line YZ. The winding of the actual arc \(P\to X\) closed by XP about Z is exactly b: splitting the loop defining b at X adds the other loop \(X\to Y+YX\), whose winding about Z is old \(n_Z=0\), and the straight triangle PXY correction, which has winding zero about Z (Z lies strictly outside that triangle). The chord XP never meets the ray beyond Z.

Let T+ run along the actual arc P-to-X. Its angular lift about Z starts at \(\phi_P=\arg(P-Z)\in(\pi/2,\pi)\), ends at \(\phi_X+2\pi b\), with \(\phi_X=\arg(X-Z)\in(\pi/2,\pi)\). The endpoint formula follows from the winding b and the short straight closing chord sweep. A positive-ray hit \(T_+>\sigma\) has angular lift \(2\pi l_+\), integer \(l_+\). The complete signed level degree is the difference of the two endpoint indicators at this level. Choose
\[
 l_+=b\quad(b>0),\qquad l_+=b+1\quad(b<0).
\]
In the first case the level lies strictly between start and end in increasing order, and in the second in decreasing order. Thus its exact complete scalar fiber has degree \(+1\) or \(-1\), respectively, in the common lift orientation (mod two always one). This is a genuine farther positive-ray fiber on P-to-X, with no extra winding truncation yet.

Similarly take the negative ray from Y opposite Z on the actual arc Z-to-P. Its angular lift about Y starts at 0 and ends at \(\pi/4+2\pi r\). Chord PZ misses the negative ray. Negative-ray hits \(T_-<0\) on that ray have level \(\pi+2\pi l_-\). Choose
\[
 l_-=0\quad(r>0),\qquad l_-=-1\quad(r<0).
\]
Again the endpoint indicators differ by one with sign, so each complete selected level has odd degree. The signs and intervals are valid also for nontransverse hits by the scalar level-degree formula, compact clopen isolation and endpoint signs. No parity assumption on the nonzero integer a is required, unlike using the complete ray mass summed over all levels.

## Wide labels for the new ray hits

At a fixed supporting P, use the two auxiliary genuine triangles \(Z,P,T_+\) and \(Y,T_-,P\). Each is in reverse geometric order relative to the positive actual boundary order: in the normalized coordinates the oriented cross products for the listed orders are negative. For a positively oriented Jordan curve the three genuine observer windings of such a reverse triangle sum to 1 (the sum of actual opposite-arc open sweeps is pi, and that of the reverse geometric chord sweeps is -pi). This is the positive-boundary winding convention, not an opposite signed lift convention.

For the first auxiliary triangle the winding at Z is \(l_+\): the prefix arc P-to-T+ has the lifted increment \(2\pi l_+-\phi_P\), and its straight closing chord contributes \(+\phi_P\). The winding at the fixed support P is zero. Thus the new observer winding at T+ is exactly
\[
 n_{T_+}=1-l_+ .
\]
It is nonzero except when \(b=+1\), by the chosen levels above.

For the second auxiliary triangle the winding at Y is \(r-l_-\): the tail T-minus-to-P increment is \(\pi/4+2\pi r-(\pi+2\pi l_-)\), and its closing chord contributes \(3\pi/4\). Again the P winding is zero at the actual support. Hence
\[
 n_{T_-}=1-r+l_- ,
\]
nonzero except when \(r=+1\). As \(b=-r\ne0\), at least one of these new ray marks has a nonzero observer winding; if \(|a|\ge2\) both do. Keep exactly the wide one in the exceptional one-unit cases, or both in the latter case. All their triangles are genuinely noncollinear for the strict real-ray locations, with the stated true cyclic orders.

At the fixed support the additional \(n_P=0\) requirement in each retained auxiliary triangle is automatic and the other displayed windings hold for EVERY root in its complete chosen level fiber, because their triangle winding sum is fixed. Consequently the retained level fiber (or the product of the two independent complete fibers on disjoint actual arcs) has mod-two degree one at every original fixed-P root. The actual local fiber product/elimination rule gives odd fixed-P degree of this enlarged marked selection. This is not a scalar derivative assumption or a choice of one representative ray hit.

## Properness after releasing the fixed support

Now release P and retain the exact geometric level labels and auxiliary windings \(n_P=0\), \(n_{T_\pm}\ne0\) for the retained ray marks, in addition to the original complete proper beyond-leg class. These are actual integer labels, clopen where the genuine triangles and strict ray order hold. P is no longer assumed supporting away from the fixed row, so retaining the auxiliary n_P predicate is necessary; it was automatic on that row and hence did not discard any of its complete odd fiber mass.

On compact positive new-square-size bands the original four-mark roots are compact. The retained T parameters are bounded on the curve. None can collide with an original mark: T+ is strictly beyond Z and belongs to the disjoint opposite arc P-to-X (so cannot approach Z on such a band by actual parameter separation); X/P are off its ray; Y is farther back. T− is on the opposite negative ray, and cannot approach Y via the actual arc Z-to-P because that arc is positively separated from Y on compact true bands. Other endpoints are geometrically clear. The two optional markers are on opposite rays, strictly distinct. Hence the retained selection is compact and clopen there, including its genuine labels.

Whole-collapse properness uses the NEW wide labels, not a comparison of the two ray radii. As new square side tends to zero, the original X,Y,Z,P all coalesce by the established beyond-leg properness. Suppose T+ stays remote. Then the actual \(Z\to P\) arc is short in parameter: both endpoints coalesce, while its complementary arc contains the remote T+. Its chord ZP also shrinks. The loop defining the nonzero \(n_{T_+}\) at the remote T+ therefore has winding zero eventually, a contradiction. Likewise if T− stays remote, the actual \(P\to X\to Y\) arc is short because its complement contains T−, and the closing chord YP shrinks. Its winding about T− is exactly the fixed nonzero \(n_{T_-}\), again impossible. Uniform whole collapse of ALL retained marks follows by compact subsequences and injectivity. The paired opposite rays could have equal absolute radii, so an attempted nearer-radius switch would not have been automatically clopen; no such switch is used here.

The resulting five- or six-mark selection has the original actual beyond-leg residuals and one or two genuine scalar marker equations, with all positive-size compactness and parameter-collapse properties required for marked gap colors. The odd fixed-P degree transfers back to the full directed X-to-P gap via the usual scalar shear, since the original protected X cell omits this fixed P; all labels and new ray rows are retained on the same compact band. Every retained T is intrinsically wide via its auxiliary triangle, so all marks other than P are protected. Their marked gap colors agree, and the odd X-to-P degree makes P the opposite color. Thus the full new proper selection again has odd P-to-each-protected-mark degrees and zero protected-to-protected degrees. One may now refine by all retained wide cells using actual clopen additivity, and apply the global support sweep to P on that same refinement.

This is a genuine globally proper wide ray extension, not an asserted odd degree for free triangles with some extra points dropped. It supplies one or two wide outer line marks with their exact auxiliary geometry; it has not yet forced a conflicting support row or a fourth square corner.

**Independent audit and residual continuity.** Erdős independently checked reverse geometry, winding-sum sign, split-loop decomposition, endpoint-level degrees, fixed-P automatic auxiliary labels, new wide label formulas, and whole-collapse proof. For an actual residual near base roots normalize directions by Z−Y. For T+ use the angular lift on P→T+ about Z starting at the continuous local principal argument of (P−Z)/(Z−Y) near quadrant II, minus 2πl+. For T− use the lift on Z→T− about Y starting at zero, minus π+2πl−. Positive base bands separate each observer from its relevant actual arc, so path lifts and endpoint signs are continuous locally in the actual parameters; the selected level is not a principal-argument cut. Ordinary compact scalar fiber product applies successively also to nonisolated roots, mod two. Gauss derived the extension, Lead and Erdős checked level labels and recut; other team roles did not run in limited slots. Integer implications are submitted in [UnmarkedAspect.lean](../SquarePeg/UnmarkedAspect.lean); topology remains conditional paper-level.
