# A conditional midpoint ladder for the narrow exterior diagonal marker

**Paper geometry and degree under square exclusion.** This uses the actual narrow exterior class, positive triangle order, true vector n=(0,0,0) and prediction q=(0,0,0). The midpoint-contact stratum is not excluded. The result is a pointwise complete-fiber count at bases avoiding that stratum, and a further constraint on a globally retained class only if its missing midpoint-contact boundary is controlled. It is not a global extension by definition.

## 1. Exact half-marker fiber count

Normalize by a direct similarity to \(Y=0,X=i,Z=1,W=1+i\). Put \(C_0=(X+Z)/2\). Suppose \(C_0\notin\Gamma\). Let L_0 be the positive boundary arc Z-to-X not containing Y, and N_0 the complementary X-to-Y-to-Z arc. Close both by their return chords. Define K as the winding of the closed L_0 loop about a point of the ray \(R(\lambda)=Y+\lambda(W-Y)\) immediately below \(\lambda=1/2\). Since C_0 avoids the curve and the interior of the joining chord has just this one transverse ray crossing, K is well-defined (constant on a sufficiently small one-sided interval below the midpoint). It is locally constant on actual bases avoiding C_0=boundary, including varying squares. On a compact base band avoiding that stratum the side-of-chord choices can be made uniformly locally.

Away from the boundary and chord use the usual loop integers \(k_L,l_N\), \(w=k_L+l_N\in\{0,1\}\) and \(J=2k_L-w\). Crossing the closing chord X-to-Z at C_0 in increasing lambda moves from its right side to its left side. There is no other loop crossing there. Thus the winding k_L increases by one, w stays constant, and J jumps from \(2K-w\) to \(2K+2-w\). The single odd threshold crossed, for either w=0 or 1, is \(j=2K+1\). Its binary indicator b=1[J>=j] is zero just before the chord and one just after.

Near Y the winding k_L is zero (n_Y=0, and L_0 and its chord avoid Y), so off-boundary J lies in {-1,0}. At W it is 0 since W is exterior and q_Y=0. Consequently b at the initial end and at W is 0 for K>=0, 1 for K<=-1; at the initial end use any sufficiently small positive ray parameter, where no L_0 hit occurs. The odd-threshold jump calculation of moving-arc-threshold applies on each half-ray not crossing the chord. It selects the L_0-hit class with complementary N_0 winding \(\ell=(1-j)/2=-K\). At those hits b=w locally off the boundary. At every rejected L_0 or N_0 hit b extends locally constantly, even for tangencies or intervals. Isolate the compact selected class by finitely many clear-ended intervals on each half-ray, using its clopen arc and complementary-winding labels. Telescoping the indicator difference gives the signed scalar ray-parameter mass -1 on exactly this half:
\[
1/2<\lambda<1\quad(K\ge0),
\qquad
0<\lambda<1/2\quad(K\le-1),
\]
and zero on the other half, for the same complementary winding \(\ell=-K\).

In particular the corresponding actual **boundary-parameter marker fiber has odd parity** on the designated half. To justify the change from ray to boundary parameter without transversality, consider the joint planar residual \(g(v)-R(\lambda)\) with v on the L_0 arc and lambda on the selected half-ray. Its actual zeros correspond both to the selected scalar ray hits and to the boundary-parameter line-marker hits, with precisely the same complementary winding. Their compact clopen selection has endpoint clearance (Y and W absent, midpoint off the boundary). Elimination of the unique true boundary parameter in oriented collar coordinates gives the scalar signed-distance ray degree modulo two. In the other direction divide by W-Y, then eliminate the affine increasing lambda row \(\Re((g(v)-Y)/(W-Y))-\lambda\) to obtain the scalar line-marker degree modulo two. Both are ordinary local product/excision comparisons; no isolated-root assumption. We do not identify their signed orientations here.

Therefore on a globally retained fixed K base selection with midpoint clearance, the designated half-marker with \(\ell=-K\) is a proper complete odd fiber. Compact positive base bands preserve the half-ray and winding selection. If the base approaches a midpoint contact, the half-marker can meet its new endpoint and this degree argument is no longer the globally clopen selection theorem.

## 2. Relation to the marker-pair threshold labels

At an actual marker M on the selected L_0 arc, let \(a=n_X^{\rm kite}\) be the winding about X of Y-to-M through Z closed by YM's return chord, and \(b=n_Z^{\rm kite}\) the winding about Z of M-to-Y through X closed by its chord. For the positive marked order X,Y,Z,M these are exactly the two complementary-loop windings of the marked Y-to-M gap test: X on N, Z on L, threshold indices j=2a and k=1-2b. They are not assumed equal to original triangle true windings.

The two noncollinear subtriangles with marks Y,M,X and Y,Z,M both have positive geometric and boundary cyclic orders for any \(\lambda>0\). Their positive-boundary true winding sums are zero by the triangle chord identity. The two opposite subarc winding counts at Y sum to the original n_Y=0: adding their closed loops differs from L_0 only by the straight triangle Z,M,X, which excludes Y. The two remaining subarc winding counts at M, from the original arcs X-to-Y and Y-to-Z closed by their chords, sum to
\[
\ell-\mathbf1_{\lambda<1/2}.
\]
Indeed the two loops add to the closed N_0 loop minus the positively oriented straight triangle X,Y,Z, and M is inside that straight triangle exactly for lambda<1/2. These loops avoid M even though their combined chord would meet it at lambda=1/2 (excluded here). Adding the two true winding sums therefore proves
\[
a+b=-\ell+\mathbf1_{\lambda<1/2}
=K+\mathbf1_{\lambda<1/2},
\qquad
\boxed{k-j=1-2K-2\mathbf1_{\lambda<1/2}.}
\]
For K>=1 or K<=-2 at least one of the acute observers has nonzero winding in its genuine Y,M,X or Y,Z,M subtriangle, and hence is globally protected against supporting points on a fixed label class. Indeed nonzero loop winding shifts the true angle turn of magnitude <pi by a nonzero multiple of 2pi. M itself is protected on the fixed class when K!=0 by its own nonzero complementary winding around the closed N_0 arc (same angle bound for the genuine triangle X,M,Z). In the concave branch lambda<1/2, M is also strictly in the convex hull interior of the original triangle. Thus a refinement by actual j,k on an extreme-K complete marked selection has at least two protected marks, and the three-support theorem kills their directed-pair degree. The two exceptional K=0 and K=-1 allow a=b=0; they are respectively the convex and concave half-marker branches.

These are stronger metric/winding relations on the actual selected marker fiber. They do not establish that extreme K is forced, that a fixed K selection is globally available, or that an odd refined class necessarily has odd degree in its forbidden protected-pair chart. Those further deductions would require the actual projected color/degree comparisons.

## 3. Midpoint contact is a new genuine stratum, not automatically a square

If C_0 belongs to the curve, it yields two smaller genuine right-isosceles triangles, each with right angle at C_0 and physical side s/sqrt(2), with acute pairs X,Y and Y,Z respectively. In the normalization the additional predicted vertices are \((i-1)/2\) and \((1-i)/2\). Neither is forced to be on the curve. Even when the midpoint lies on L_0, so both new triangles keep positive order, their true and prediction winding vectors and their actual continuation degrees remain to be analyzed. No odd wide class or square follows simply from this fourth boundary point.

Independent Euclid audit; paper intersection degree and exact geometry only.
