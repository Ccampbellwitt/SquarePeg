# Actual open-diagonal marker recut at its two marked endpoints

**Conditional paper result, under square exclusion.** This is a metric recut of complete genuine marker fibers, not a parameter-only endpoint comparison. It gives a new exact signed threshold identity and one additional break-color constraint in the surviving narrow right-hot degree pattern. It does not force a square, an odd unweighted wide class, or a common positive-size pair across prediction signs.

## 1. Fixed marker-pair geometry

Use the true triangle equation \(X-Y=i(Z-Y)\), \(W=X+Z-Y\). Let \(M=Y+\lambda(W-Y)\) be a fourth actual boundary mark with \(0<\lambda<1\). Initially allow all cyclic positions of M, both true orders and both prediction signs. These four marks are distinct. For a fixed directed parameter gap \(h\in(0,1)\) of Y to M, write
\[
Y=\gamma(u),\quad M=\gamma(u+h),\quad D=M-Y,\quad t=1/(2\lambda)>1/2.
\]
Here \(\gamma\) has fixed positive traversal order. Exact open-marker kites in this chart are precisely simultaneous genuine contacts of the two predictions
\[
P_t=X_t=Y+t(1+i)D,\qquad R_t=Z_t=Y+t(1-i)D .
\]
Indeed \(X_t-Y=i(Z_t-Y)\), \(W=Y+2tD\), and \(M=Y+\lambda(W-Y)\). Conversely the triangle equation and marker identity give these formulas by addition/subtraction. The side is \(\sqrt2t|D|>0\). Both predictions omit the line YM and endpoints.

On every compact positive h-band, \(|D|\) has a uniform positive lower bound by parameter injectivity. A sufficiently large T makes both predictions lie outside the closed convex hull of the curve for every u and \(t\ge T\). Every positive root in the open-marker chart is then in \(1/2<t<T\), and the lower face \(t=1/2\) cannot have simultaneous hits under square exclusion (those are the two remaining vertices of the square with diagonal YM). Compactness yields uniform separation of the true joint roots from both faces on that band. All four true vertices remain distinct, with positive distance minima. Prediction W is off the boundary and its clearance has a positive minimum on compact selected joint bands. The cyclic positions, actual true/prediction winding vector, and sign labels therefore give clopen refinements, if retained.

For completeness, this scalar prediction chart computes the same **mod-two** degree as the actual triangle/marker residual after fixing the marker-pair gap. In the four-parameter residual formulation fix Y,M gap h and insert the two acute parameters x,z. Put \(A=(\gamma(x)-Y)/D\), \(B=(\gamma(z)-Y)/D\). The three base equations can be written as \(A-iB=0\), \(\Im(A+B)=0\), taking the strict positive open-segment selection; their marker row differs from the actual normalized line residual by a nonzero factor on the relevant neighborhoods (and possibly a sign). Adjoin the scalar graph row \(\Re(A+B)-2t=0\). An invertible real linear row change gives the two complex equations
\[
A-t(1+i)=0,\qquad B-t(1-i)=0.
\]
Indeed the kernel of the corresponding linear difference-row transform is zero: \(a-ib=0\), \(a+b=0\) imply \(a=b=0\). Multiplication by the nonzero D recovers the two actual boundary insertion equations. The graph row is a monotone scalar fiber, so preserves mod-two degree by product/excision, and \(t>1/2\) is precisely \(0<\lambda<1\). At an actual double hit, each acute parameter is uniquely recovered by the inverse boundary parametrization. Using the oriented boundary collar, the two tangential insertion rows eliminate these parameters independently, leaving the two normal signed-distance tests \((\rho(P_t),\rho(R_t))\). This is the same local scalar elimination as symmetric-directed-gap, twice in a product. The two insertions have uniform parameter/endpoint clearance on compact selected roots, so ordinary localization and product/excision apply also to nonisolated roots. Only parity of the original marked residual is compared; the signed formula below uses the scalar (u,t) chart orientation explicitly.

The ENTIRE scalar two-root degree in this chart is zero. Its domain is the cylinder \(u\in S^1,\ 1/2<t<T\). At the lower face the diagonal phase winding is zero, by exchanging the two acute endpoints at h=1/2 and homotopy in h; at the upper face both predictions are exterior, giving winding zero. These are the only boundary components. Ordinary boundary winding computes the total planar degree. This alone does not imply zero on any individual sign/order/marker subset.

## 2. Threshold-resolved marked recut

For the moving arcs L=Y-to-M and N=M-to-Y use their closing chords and positive boundary orientation, as in [moving-arc-threshold](moving-arc-threshold.md). For either prediction P or R, away from its boundary hits let \(k_P,l_P\) be the two loop windings, \(w_P=1\) inside and 0 outside, \(J_P=2k_P-w_P\); similarly for R. For any integer j put \(b_j(J)=\mathbf1_{J\ge j}\), \(s_j=+1\) for odd j and -1 for even j. The selected P_j threshold-root class is:
- odd j: P hit on L, true complementary loop winding \((1-j)/2\);
- even j: P hit on N, true complementary loop winding \(j/2\).

These are true observer loop labels for the prediction at the hit, relative to endpoints Y,M. They need not equal the corresponding true labels of the original unmarked triangle. The complement misses the other arc and the predictions avoid the closing chord. Consequently the selected classes are compact and clopen among all of that target's hits on the whole compact (u,t) cylinder including both faces. Near any selected P_j hit, \(2b_j(J_P)-1\) has the sign of \(s_j\rho(P)\) off the boundary. At every rejected P hit the binary threshold extends locally constantly, even for a tangency or nonisolated hit interval. This is exactly the adjacent-integer threshold argument, requiring no transversality.

Define a continuous real residual f_j on the compact cylinder: zero on the selected P_j hit set, and elsewhere the distance to this set with sign \(2b_j(J_P)-1\) (using the locally constant extension on rejected hits). If the hit set is empty, take the corresponding constant-sign residual. This is continuous and has precisely the selected hit set as zeros. Similarly define g_k for selected R_k hits. At each joint selected root, in a neighborhood containing no rejected hit of either kind, the coordinate signs agree with \(s_j\rho(P),s_k\rho(R)\), respectively. A straight-line homotopy of the two continuous tests on a compact isolator of the joint selection therefore preserves their local degrees (the two signs and zeros agree there). In the standard scalar domain orientation \(du\wedge dt\), put
\[
K(j,k)=\deg\bigl((\rho(P_t),\rho(R_t));\ P_j,R_k,\ 1/2<t<T\bigr).
\]
The joint degree of \((f_j,g_k)\) is \(s_js_kK(j,k)\).

At the far face J_P=J_R=0, so \((f_j,g_k)\) lies in one fixed quadrant and has winding zero. At the lower face denote the diagonal threshold signed count by
\[
D_*(j,k)=\deg(\rho(P_{1/2});\ P_j,\ b_k(J_R)=1),
\]
and the reversed-role count by \(E_*(k,j)\) for R_k weighted by b_j(J_P). These use increasing u on the parameter circle. On that face the zero-free complex test \(f_j+i g_k\) has winding exactly \(s_kE_*(k,j)\): its positive-real-ray crossings are the selected R_k hits with f_j>0, and scalar signed degree there agrees with s_k times the signed-distance degree. This ray interpretation can use the finite lifted phase levels as in common-diagonal-gap, including nonisolated roots.

Telescope the periodic product of the two binary thresholds along the lower-face circle. Its selected P and R hit masses are \(s_jD_*(j,k)\) and \(s_kE_*(k,j)\), respectively; the two hit sets are disjoint by square exclusion. Their sum is zero. Thus the lower-face winding is \(-s_jD_*(j,k)\). For the orientation \(du\wedge dt\), the bottom boundary is in increasing-u order and the top in decreasing-u order. Boundary winding gives
\[
s_js_kK(j,k)=-s_jD_*(j,k),\qquad
\boxed{K(j,k)=-s_kD_*(j,k)} .
\]
In particular the complete marked threshold-pair degree in the Y-to-M gap chart equals the corresponding weighted diagonal scalar degree modulo two. All selections here are actual and compact/clopen; both sides remain constant over compact positive h-bands. No assertion for arbitrary further refined partial marker fibers follows from this identity.

## 3. The lower-face orientation and narrow consequence

At \(t=1/2\), our P=Y+(1+i)D/2 is the **other completion** relative to the standard ordered diagonal pair (Y,M) in common-diagonal-gap. Equivalently it is the right-angle completion for acute roles X'=M,Z'=Y. Hence positive auxiliary triangle order corresponds to P on N, not L. The narrow positive auxiliary true winding at P is zero, threshold j=0. The half-turn reciprocity from [global-role-recut](global-role-recut.md) applies after naming these completions P,R: at h=1/2, half-translation exchanges them and L,N, so
\[
D_*(j,k)\equiv D_*(1-k,1-j)\pmod2,\qquad D_*(j,1-j)=0\quad\text{integrally}.
\]
These windings use positive boundary loops, not signed order-direction labels.

Assume the **strong q-refined no-wide degree hypothesis**: every globally fixed full genuine true-vector, prediction-vector, sign and order class with a wide observer has even *unweighted* diagonal degree. This does not preclude odd globally projected weighted wide classes. At the lower-face auxiliary P_j hits every j other than 0 is wide (odd j is reverse order, hence some observer wide; nonzero even j has nonzero complementary true winding). The threshold prediction condition is specified by q and sign and splits into finitely many such labels on a fixed positive row. Thus D_*(j,k) is even when j differs from zero. For j=0, reciprocity gives D_*(0,k) congruent to D_*(1-k,1), even unless k=1; the exact D_*(0,1)=0 handles that case. Consequently every complete threshold-pair K(j,k) is even.

For positive original triangle order X,Y,Z with M on the opposite acute arc Z-to-X, the cyclic order of the four genuine marks is X,Y,Z,M. In the marker-pair arcs L=Y-to-M,N=M-to-Y, X lies on N (even j) and Z on L (odd k). Conversely this arc placement gives exactly that positive original order and opposite-arc marker. Summing the finitely many selected complete threshold-pair degrees at any fixed positive row, we obtain **even Y-to-M gap degree for the entire positive-order opposite-arc open-diagonal marker selection**, before separating its original true vector, prediction vector or missing sign.

## 4. New break-color constraint in the sole right-hot pattern

Assume additionally the narrow exceptional surviving pattern: in positive order and n=0 the interior right-hot class q_Y=1, q_X=q_Z=0 and exterior all-zero q class each have true-chart parities \((d_X,d_Y,d_Z)=(1,0,1)\), and every other positive-order full n,q,sign class has even true-chart degrees. This last assertion is an assumption of this pattern, not a consequence of K alone. For the complete open-diagonal marker fiber the positive-order scalar parity is \(m_Y=1+n_Y-q_Y\). Thus the **entire** positive-order opposite-arc marked space has true-pair parities (in the base chart role convention) \((1,0,1)\): exterior allzero contributes its degree, interior right-hot contributes zero, and all even base classes contribute even degrees. Use the genuine proper marked gap-color theorem of [three-support-sectors](three-support-sectors.md). Properness holds because M is on the strict segment, with endpoints excluded (opposite arc and square exclusion); all marks approach each other uniformly as true side shrinks, and closed positive side bands have no collisions.

Write c_X,c_Y,c_Z,c_M for its four gap colors. The true-pair degrees give \(c_X=c_Z\ne c_Y\), and §3 gives \(c_Y=c_M\). In marked cyclic order X,Y,Z,M the colors therefore alternate. **All four small-side break sectors have odd total physical-row charge** in this complete marked selection. In particular both splits of the original right-angle-middle long gap are odd, though their combined original right-angle-middle degree is even. This is an additional degree constraint, not a contradiction: the break sectors may use distinct shrinking points or prediction signs.

The conditional parity result for the complete marker set does not prove that E's selected q/sign class has even Y-to-M degree. Other marked classes whose every true-pair degree is even can still have opposite marker color, yielding odd Y-to-M degree and cancellation. No odd unweighted wide degree is established by an odd threshold-weighted or marker-only class. The actual additional challenge is to eliminate these canceling classes or force incompatible geometry on one of the four now odd break sectors.

## 5. Geometric limits of the argument

In normalized coordinates Y=0,X=i,Z=1 and M=\lambda(1+i) the convex kite with boundary order X,Y,Z,M exists for any \(\lambda>1/2\). For \(1/2<\lambda<1\) its missing W is exterior, all true and prediction winding labels are zero, and M is a supporting vertex. For \(\lambda>1\) W is interior, the original right-hot prediction vector occurs with all true windings zero, and M is again supporting. These local polygon examples are not square-free and are not global degree models. They show why neither genuine marker has uniform global support protection merely from its specified narrow labels.

The beyond-W marker fiber for interior right-hot corresponds to \(0<t<1/2\), not the proper open-marker cylinder above. For fixed Y-to-M gap, as t tends to zero the two acute contacts can approach Y while M remains remote; the true triangle then loses size. For example on a right-angled convex ordinary corner, arbitrarily short equal legs on the two straight arms permit a fixed far diagonal boundary mark, with \(\lambda\to\infty\). This is a local metric example, not square exclusion. Thus the same proper global marker-gap color law cannot be invoked for the beyond-W family without an actual upper bound on \(\lambda\) or other noncollapse input. The even threshold recut and all-odd break conclusion concern only the complete open-marker family.

Euclid, independent paper derivation. Scalar/collar degree comparisons remain ordinary geometric degree, not Lean-checked topology. No fourth boundary contact at positive side is established.
