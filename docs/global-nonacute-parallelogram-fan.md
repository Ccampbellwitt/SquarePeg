# Global nonacute parallelogram shape-fan localization

**Conditional paper-level degree**, using the complete odd actual rectangle rows and [proper rhombus angle sectors](proper-rhombus-angle-sectors.md). This upgrades separate actual rectangle-aspect and obtuse-rhombus families to one compactified connected actual parallelogram carrier. The carrier is genuinely positive and noncollinear over regions of strict geometric separation; globally its connecting set can include collinear faces or full collapse. The square conjecture remains open.

## Actual shape chart and proper endpoint bands

Use the same actual cyclic order X,Y,Z,P, the same three retained protected cells and original exact split labels a=-b!=0,p=-a,r=a,alpha=beta=0 and old n=0. In particular p and r refer to the genuine loops P-to-X+XP and Z-to-P+PZ about Y. Put v=X-P, u=Z-P and select every actual parallelogram satisfying
\[
Y=P+v+u,\quad k=u/v\in\{\operatorname{Im}k>0,\ \operatorname{Re}k\le0\}.
\]
Thus g=arg k is in [pi/2,pi), and a square would be k=i, excluded by the working hypothesis. The fixed labels and cell memberships are clopen on actual distinct positively oriented parallelograms, since all genuine observer loops avoid their observers. No arbitrary old marker or projected weight is retained.

Take the compact closure K of this full actual root class in the product of four parameter circles and the closed upper half of the coefficient Riemann sphere (include 0 and infinity in the compactification). Put C=the common intersection of the three wide cell closures, E=the complement in the parameter circle, a connected open arc or punctured circle by the prior cell structure. For every compact parameter interval I in E, both legs have a uniform positive lower bound on the selected roots over I, even without a uniform angle bound. Indeed, if v->0 while u does not, X and P collide but Y,Z are remote; the P-to-X directed arc is the short one and p=0 eventually. If u->0 while v remains positive, the analogous short Z-to-P arc contradicts r!=0. Both legs collapsing would force all parameters to a point C, impossible over I. These arguments also apply to sequences approaching the compactification. Side lengths are bounded above by the curve diameter, so coefficient modulus has uniform positive lower and finite upper bounds over I.

On the ray |k|=1, g->pi would make Y=P while X,Z remain remote (equal side lengths have the positive lower bound). Both complementary Y/P parameter arcs contain remote marks, impossible. Thus this ray's roots over I also have g uniformly away from pi. Similarly g->0 is impossible on the equal-leg ray, though acute angles are not included in K. Every root over I with k in a compact subset of the nondegenerate half-plane is genuinely positive, with distinct actual vertices, exact labels and cells; a closure limit there is an actual selected root. The compactification may have distinct collinear roots at g=pi with unequal legs. We do not discard those from K or assert properness of the full nonacute space at that face.

## Intrinsic ray degrees and path comparison

For any relatively clopen V in K, define three localized mod-two degrees at each fixed P in E:
- R_hi on the rectangle ray k=i t, t>1;
- R_lo on the rectangle ray k=i t, 0<t<1;
- H on the obtuse rhombus ray k=exp(i g), pi/2<g<pi.

All three are ordinary degrees in the actual three independent parameters x,y,z (two complex/parallelogram real rows plus the designated real shape row). They may equivalently be computed along shape paths k(tau), with four real residuals in x,y,z,tau:
\[
Y-P-v-u=0,\qquad u/v-k(\tau)=0.
\]
For the rectangle ray, eliminate the path parameter by the imaginary-coordinate graph, leaving Re k=0, equivalent to dot(v,u)=0 by positive |v|^2. For the rhombus ray, use the angle-coordinate graph in the upper half-plane, leaving |k|=1, equivalent to equal legs. Domain orientation factors do not matter modulo two. The shape-path starts at i (empty by square exclusion); choose finite modulus cutoffs or an angular cutoff strictly below pi to end it beyond all selected roots on the ray. Independence of cutoffs follows by excision in the root-free tails. Compact isolation of V holds on these nondegenerate shape bands: V is clopen among compact actual roots with exact order, label and cell selection, and the other zero classes are locally separated. Localized degrees are thus defined even for nonregular roots.

At the original exposing support P0, remote X,Z cell closures lie strictly inside one open half-plane based at P0, with uniformly positive supporting projection margins. Hence ALL selected nonacute roots there obey g<=pi-epsilon for some epsilon>0. Choose the compact shape rectangle, in coordinates (log|k|,arg k-pi/2):
\[
[-M,M]\times[0,\pi/2-\epsilon/2],
\]
M large enough that the two vertical end edges are root-free at P0. The top edge is also root-free by the angle margin. These far three edges form one connected root-free boundary arc. The square coordinate (0,0) is root-free. Each of the three designated rays is a straight path from the square coordinate to this far arc. In the convex rectangle, any two such paths are homotopic, with initial point fixed at square and final point moving along that root-free arc; for example move the far endpoint along the arc and use its straight radial interpolation to square. The entire homotopy stays in the nondegenerate closed nonacute shape wedge. Apply ordinary degree homotopy to the path residuals, **in EACH clopen selection V**. Compactness and label/cell isolation hold uniformly; no root meets an endpoint or leaves its clopen selection. It follows that
\[
R_{\mathrm{hi}}(V,P_0)=R_{\mathrm{lo}}(V,P_0)=H(V,P_0)\pmod2 .
\]
This is a path comparison on the SAME family of actual parallelograms, not retargeting via a more general kite or a product of independently chosen roots.

For every compact interval I in E, the endpoint clearances for the three rays proved above are uniform. Choose common cutoffs there; compactness gives continuous localized degree as actual P moves along I, for each individual ray and each clopen V. Because E is connected, the above equality extends:
\[
R_{\mathrm{hi}}(V,P)=R_{\mathrm{lo}}(V,P)=H(V,P)
\quad\text{for every }P\in E.
\]
No extension of the *connecting path homotopy* through near-collinear g=pi at free P is claimed. We transport only the actual three separately proper ray degrees and their already proved equality.

## One global shape-fan component

The total R_hi degree is odd from the complete actual rectangle class, and consequently all three total degrees are odd. Enumerate clopen subsets of K (at most countably many since K is compact metric). Starting with K, refine each successive clopen partition retaining an atom with odd R_hi; additivity and the constant-in-P ray degree guarantee this choice. By the preceding equality every retained clopen neighborhood also has odd R_lo and H at every P in E. The nested compact intersection is a connected component (or take the component containing its intersection; compact components equal quasi-components). More explicitly the nested intersection stays on one side of every clopen partition, hence lies in one component and contains that component because each selected neighborhood is clopen.

For any fixed P in E and any of the three rays, its actual root fiber is compact positive with endpoint clearances. Every retained clopen neighborhood has nonzero degree and intersects that fiber. Nested compactness puts an actual root of that fiber in the same intersection component. Therefore ONE connected compactified actual parallelogram component meets both opposite rectangle aspect rays and the obtuse rhombus ray at every P in E. This is stronger than independent product pairing at P. By compactness the component projects over closure(E), but the global connections may pass through collinear or fully collapsed points. It does NOT preserve an arbitrarily prescribed old rectangle component: a larger parallelogram component can contain other tall-rectangle roots whose total degree cancels; our selection uses the complete total tall-ray charge.

## Positive connection in a strict-separation support range

Let I be any compact connected parameter interval in E such that the geometric P points remain outside conv(closure X-cell union closure Z-cell), with positive distance on I. For each P, a strict separating functional ensures angles between v and u are uniformly bounded below pi on ALL selected roots; compactness on I makes the margin uniform (or use finitely many local separating normals). In particular, this situation holds on a small interval about the original remote uniquely exposed P0. Restrict the actual root space to P in I. It is now compact and genuinely positive/noncollinear, by the global leg bound, shape angle upper bound, fixed orientation and square exclusion. Apply the same far-boundary shape comparison at every fixed P in I, not just at P0, to every clopen subset of this compact restriction. The separate ray degrees are constant in P and equal; total oddness is inherited from the complete original rectangle row. Nested clopen extraction therefore produces a compact CONNECTED **actual** parallelogram set meeting all three rays at every P in I. This is a positive-size connected passage between the opposing rectangle aspects allowing obtuse parallelograms, not a rectangle-only passage. The interval statement applies also to a single fixed support point. At no stage is a continuous choice of individual root assumed.

## Limitations

The acute rhombus ray cannot be included by this argument: at the exposing support the angle-zero face may contain collinear limits of unequal-side parallelograms. A fourth root-free far edge at angle zero is unproved, so the necessary homotopy of the acute ray to the other rays cannot be inferred for clopen summands, even though its complete total degree is odd. The actual positive common fan alone does not force a square because it can travel around the excluded square coordinate, as witnessed locally by [actual parallelogram shape linking](local-parallelogram-shape-linking.md). The global nonacute fan compactification may still connect through its collinear angle-pi face or joint collapse at C. The next step is to use the original collapse and exact geometry to exclude those escape/loop mechanisms or to force a contradictory invariant. Euclid's conditional degree argument, paper topology only; no Lean formalization or unrestricted theorem claimed.
