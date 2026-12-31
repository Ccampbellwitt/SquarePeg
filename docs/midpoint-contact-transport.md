# The midpoint-contact threshold stratum and its two smaller triangles

**Conditional paper degree and exact geometry.** Continue the narrow exterior, positive-order actual root class with original true and prediction windings all zero. This treats the excluded midpoint-contact stratum in [the conditional midpoint ladder](conditional-midpoint-ladder.md). It yields a true positive-size contact charge if the midpoint threshold degree changes, but does not establish such a change, force a square, or identify a globally odd unweighted class of either smaller triangle.

## 1. Where the midpoint reading changes

Normalize \(Y=0,X=i,Z=1,W=1+i\), and put \(C=(X+Z)/2\). Let L_0=Z-to-X be the positive opposite arc and N_0=X-to-Y-to-Z the complementary arc, closed by their respective chords. At an actual base with C off the boundary, let K denote the winding of the closed L_0 loop just below the crossing of the chord along the ray Y-to-W (as in the midpoint ladder). The base roots themselves vary continuously; do not define K by winding at C on the chord.

If C hits on N_0, the L_0 boundary arc avoids it. The below-chord winding therefore extends locally constantly across this contact: use a point on the ray a small positive distance below C, avoiding the moving L_0 arc throughout a neighborhood, and the same continuous chord-side winding.

If C hits on L_0, both original leg arcs (X-to-Y, Y-to-Z) and their closing chords avoid C. Define the actual integers
\[
a=\operatorname{wind}(Y\to Z+ZY;C),\qquad
b=\operatorname{wind}(X\to Y+YX;C),\qquad S=a+b
\]
with positive boundary loops. They extend locally constantly about such a contact, evaluated at the moving midpoint, since these two compact loops avoid it. The sum of the leg loops equals the closed N_0 loop minus the positively oriented straight triangle X,Y,Z. The latter has winding one just below C (inside the triangle) and zero just above. Hence near such a base, on actual roots with C off the boundary,
\[
K=\mathbf1_{C\text{ inside}}-1-S .
\]
Indeed use the point just below C arbitrarily close to it, where the missing-point sign agrees with the sign at C, the leg windings have values a,b, and the two complementary closed loop windings sum to that sign indicator.

For an integer j, the threshold B_j=1[K>=j] therefore extends locally constantly across all midpoint hits EXCEPT C on L_0 with S=-j. Near this selected contact class its off-boundary value is exactly 1[C inside]. This holds for tangencies, folds and nonisolated hits, with no transverse-C-crossing hypothesis. The selected contact classes are relatively clopen among actual midpoint-contact roots on each compact positive base band: the two possible arc types are separated (C is distinct from the three true marks), and the legitimate complementary leg windings are continuous integers at L_0 hits. The original prediction remains strictly exterior and all its original labels retain their own clopen selection. In particular an N_0 contact cannot itself change the midpoint K reading.

## 2. An actual joint contact charge

Let h denote one of the original prescribed directed pair gaps, and consider a compact subband h_0<=h<=h_1 strictly inside (0,1). For the following degree comparison assume the original selected actual class has no midpoint hits on the two end rows. Use the common two planar triangle residuals H. The actual selected triangle zero sets are compact, clopen inside all its genuine zeros on this band, and all their true sides have positive minima. Use their fixed original labels rather than a locally chosen contact branch.

At the end rows B_j is a genuine discrete clopen weight. Write d_j(h_i) for the signed localized degree of H at that row weighted by B_j=1 in one consistent oriented chart. At the selected L_0 contact stratum S=-j append the scalar row \(\rho(C)\) (positive inside). Its selected joint degree in the (two original parameters, h) chart is
\[
\boxed{\deg(H,\rho(C);\ C\in L_0,\ S=-j)=d_j(h_1)-d_j(h_0).}
\]
Here the residual order is two triangle rows then the last scalar row; the domain order appends h in increasing orientation. The proof does not differentiate the changing K readings.

For clarity, on the compact actual triangle zero space define a continuous scalar psi, zero on the compact selected contact class and equal to signed distance to that class elsewhere, using sign 2B_j-1 with its locally constant extensions across the rejected contacts. If the selected class is empty, use the locally constant sign itself. Extend psi continuously to an ambient compact isolating neighborhood (only its values on H=0 matter). On a neighborhood of the selected joint roots, psi and rho(C) have identical sign and exactly the same zeros on H=0 by §1 and compact separation of rejected contacts. Linear interpolation of the last row on a joint isolator hence preserves local degree. On the end faces psi is nonzero at every selected triangle root and its positive sign class has degree d_j(h_i).

To compute this joint degree, append short collars at the two h-faces, keeping H constant at the corresponding face and interpolating the last row from psi on that face to -1 on the external collar face. Use compact clopen isolators of the selected H roots; the lateral walls omit them. There are no zeros at the seams since psi is nonzero on the selected end roots. The simple scalar interpolation in the lower collar has signed fiber +1 precisely over psi>0, zero elsewhere, yielding d_j(h_0). The upper collar has the opposite signed fiber, yielding -d_j(h_1). On both external faces the last row is -1 on H roots, so the total extended joint degree is zero by homotoping the last row everywhere to the constant -1 (the lateral walls still have no H zeros). Additivity gives the displayed difference formula. Product/excision works with nonisolated triangle or midpoint roots.

In particular a nonzero threshold-degree change forces an actual positive-size midpoint contact with the indicated S. If no nonzero weighted degree changes, this does not assert there are no midpoint visits: contact masses may cancel. Nor is a change between arbitrary end rows automatic from the original odd degree, since the total over all K classes is conserved.

## 3. Metric recut of the joint contacts

At every selected L_0 midpoint contact the four genuine marks have order X,Y,Z,C. They give two smaller right isosceles triangles of side s/sqrt(2), with common right angle C and common acute endpoint Y. In original coordinates put D=C-Y. Their true acute predictions based on the actual side Y,C are
\[
X=C+iD,qquad Z=C-iD .
\]
The two missing square corners are \(V_2=Y+iD\) and \(V_1=Y-iD\), respectively. Square exclusion makes each V_i off the boundary at these contacts. Their signs may be refined clopen on a compact contact selection.

The joint contact degree can be read modulo two as the degree of
\[
\bigl(\rho(C+i(C-Y)),\rho(C-i(C-Y))\bigr)
\]
in the two parameters of Y,C, with the ACTUAL original contact restrictions and isolator transported. Indeed adjoin the unique true parameter of C to the original midpoint row, using the usual boundary-collar elimination. The resulting two complex equations are \(X-Y-i(Z-Y)=0\) and \(X+Z-2C=0\). An invertible complex linear row change gives \(X-C-i(C-Y)=0\), \(Z-C+i(C-Y)=0\). Eliminate the two unique acute parameters independently by the same collar/product comparison as in the marked Y-to-M recut. All pair distances are uniformly positive on the compact original contact band, so both insertions have clear endpoints and the reconstructed original h/root labels are continuous at the selected contacts. This is a parity comparison of the contact degree, NOT of a fixed-gap degree of either smaller triangle.

If this contact degree is nonzero, it supplies a compact positive-size joint family of one smaller true triangle with the *reflected other acute prediction* on both sides of the boundary, in a suitable neighborhood of the selected contact roots. In the last two-dimensional residual keep the first scalar true and perturb the second scalar target to sufficiently small positive/negative constants, preserving joint degree on its isolator. The ordinary compact degree continuation gives a connected actual first-row-true family meeting both perturbation levels (apply clopen-component separation to the compact selected zeros with second reading in that interval). The first triangle's missing-square sign V_2 remains fixed if the isolator was refined to a nonzero-degree sign class and shrunk using its positive clearance. But the changing scalar is the reflection Z= C-iD, not V_2. Its exact contact only supplies the already described larger triangle, and the smaller true family need not span the whole directed-gap cylinder. No global weighted or unweighted small-triangle gap degree is inferred from this local intersection degree.

## 4. True observer labels at the smaller triangles

The two smaller triangle cyclic lists in geometric roles (acute,right,acute) are respectively \((Z,C,Y)\) and \((Y,C,X)\), both positive order. Their right-angle windings are exactly a,b from §1.

Put \(p=\operatorname{wind}(Z\to C+CZ;Y)\). The other closed subarc C-to-X about Y has winding -p, since its chord and the Z-to-C chord add to the original opposite-arc chord and n_Y=0. Using the true winding sum zero in each positive smaller triangle, their complete true vectors in these respective role lists are
\[
(-a-p,\ a,\ p),\qquad (-p,\ b,\ p-b).
\]
Consequently a charged class with j nonzero (S=-j) has some smaller wide right-angle observer. Even the central threshold j=0 can be wide if a=-b differs from zero, or if p differs from zero (in the case a=b=0). The only all-narrow smaller pair has a=b=p=0. Finite clopen refinement at a compact contact row may retain these labels and an odd local contact charge; that still is not a global smaller-triangle degree. The midpoint contact on the other arc types has no K-jump charge in §2.

## 5. Exact local obstruction in the remaining central class

The pointwise geometry and winding labels do not force a wide observer or either missing-corner sign at a central midpoint hit. Scale to Y=(0,0), X=(0,2), Z=(2,0), C=(1,1), W=(2,2). Use the positive simple triangular polygon Y,Z,C,X (C collinear on ZX). Independently choose either or both of the following replacements:
- Y-to-Z edge replaced by the path Y,(1/2,-2),(5/2,-2),Z.
- X-to-Y edge replaced by the path X,(-2,5/2),(-2,1/2),Y.

All four choices are simple positively oriented Jordan polygons: each added path and its return straight edge bounds a region strictly on the outward side of the corresponding axis edge, with their interiors disjoint from each other and the original triangle. They retain the true triangle and midpoint. The original opposite-leg loop windings about the other true vertex and W are zero (the added regions lie below y=0 or left of x=0), and the opposite acute arc is just the straight chord. Thus original n=q=0, W exterior, and a=b=p=0.

The two smaller missing corners are V_1=(1,-1), V_2=(-1,1). Each is strictly inside its own added region when that replacement is used, and strictly outside the polygon when it is not used; it is never on an edge. The two sign choices are independent. Both smaller triangles have zero true vectors by §4; their prediction winding is right-hot for an inside V_i and all-zero for an outside V_i (its only enclosing opposite arc loop is the corresponding expanded axis edge with its return chord). This realizes all four smaller sign combinations and the same narrow exceptional labels at the central midpoint stratum. These are local exact geometric examples, not hypothetical square-free curves or global contact-degree realizations.

Thus the new contact-degree formula plus the exact metric recut and winding labels supply real obstructions/continuation inputs, but the pointwise branches do not complete the square. A further argument must force a threshold change with an appropriate noncentral label, or promote the true local midpoint-contact charge to an appropriately selected global smaller gap degree, or use additional geometry along one positive-size continuation. The central narrow contact pairs remain possible.

Independent Euclid paper derivation and exact rational polygon obstruction; no Lean topology or unrestricted square theorem claimed.
