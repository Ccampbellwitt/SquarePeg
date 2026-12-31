# Moving opposite-arc winding counts on actual common-pair-gap continuations

**Paper refinement under square exclusion.** Retain the actual original odd degrees. No Jordan realization of an abstract charge model is assumed.

## 1. Applicable common-pair-gap selection

Use \(X-Y=i(Z-Y)\), \(W=X+Z-Y\), order direction \(g=\gamma(\sigma t)\), \(Y=g(t-a),Z=g(t),X=g(t+r-a)\). Y is the right-angle mark. In a guarded small odd cell at fixed upper \(r_+\), the actual prediction winding vector \(q=(q_X,q_Y,q_Z)\) has finitely many clopen classes by compactness and square exclusion. In the positive-boundary opposite-arc convention of observer-markers, \(\sum q=1\) on I and 0 on E. Select one odd q class for each sign. The original localized degree over every lower guarded positive-r band preserves their odd degrees. If extra markers are retained they must be the original actual clopen selection.

Some observer \(T\in\{X,Y,Z\}\) therefore has odd \(d=q_T^E-q_T^I\). Use its OTHER two true marks as the ordered pair. For T=X use YZ with g-gap \(a\), for T=Y use XZ with complementary g-gap \(\beta=r-a\), and for T=Z use XY with complementary g-gap r. The chosen small gap is positive on genuine roots, bounded by r, and has positive minimum on the compact outer root row. The scalar-collar homotopy of common-diagonal-gap transfers the two odd degrees to one prescribed positive small gap: append the small-gap minus the prescribed value, with negative lower-row and positive upper-row signs. The original labels and cuts remain fixed. Product and compact continuation apply to the actual pair on compact common-gap bands. Its true parameters lie in one short lift in the chosen local neighborhood of original p. T is fixed for this cell and its q refinements, which may change between nested cells.

For \(U=g(u),V=g(u+h)\), let P be the square prediction equaling T on the original roots, and R the remaining prediction equaling W. Explicitly for T=X on YZ, \((P,R)=(U+i(V-U),V+i(V-U))\); for T=Z on XY, \((P,R)=(V+i(V-U),U+i(V-U))\); for T=Y on XZ use the diagonal formulas of common-diagonal-gap. Both predictions avoid the chord UV and endpoints. At each original I/E pair their first parameters differ (identical ordered pair would give identical W prediction and sign). Use the short I-to-E first-parameter interval in the short cell lift, and its complement from E to I in the SAME direction, possibly decreasing u. The scalar residual \(\rho(R(u))\) has clear endpoint signs +/− then −/+.

## 2. Winding thresholds on moving arcs

For each u take the moving arc L between U,V that is the opposite arc missing T in the original cyclic order, and its complementary arc N. Both vary continuously at the fixed pair gap. Close each by its return chord. Orient both loops by **positive boundary** traversal: if \(\sigma=-1\), reverse the g-directed arc and closing chord. Their sum as oriented cycles is the positive Jordan boundary, so signs of the winding counts below have no separate \(\sigma\) factor.

At parameters with R off the boundary, let \(k=q_L(R),l=q_N(R)\) be their integer windings about R; \(w=\mathbf1_{\rho(R)>0}=k+l\). These are locally constant as long as R avoids the corresponding moving loop. Put \(J=2k-w\). At an R-hit on L, R is off the complementary loop (the two arcs meet only at endpoints and R misses the chord); l is locally constant, and nearby off-boundary points satisfy \(J=w-2l\). At an N-hit k is locally constant and \(J=2k-w\). The complementary winding is defined at each actual selected hit even if a scalar root is an interval.

For \(\ell,j\in\mathbb Z\) set \(T_\ell=\mathbf1_{J\ge1-2\ell}\), \(U_j=\mathbf1_{J\ge2j}\). At L-hits with complementary winding \(\ell\), \(T_\ell=w\) off the curve locally. Near any other L-hit the two possible J-values lie on the same side of the chosen threshold; at N-hits the pair \(2k-1,2k\) cannot straddle an odd threshold. Thus \(T_\ell\) extends locally constantly over rejected hits. Similarly \(U_j=1-w\) near N-hits with k=j, and \(U_j\) extends locally constantly over other hits.

Each selected class is clopen in the compact actual R-root set: arc-hit sets are separated because the endpoints are absent, and the complementary winding is continuous integer-valued where its loop misses R. The interval ends are clear. Isolate the selected compact hit class by finitely many disjoint intervals with clear endpoints and avoiding rejected roots (a sufficiently small positive-distance neighborhood with closure separated from rejected roots and ends has finitely many interval components). The relevant complementary winding is constant on each such isolator since its loop misses the entire parameter interval. For L isolators the final minus initial value of \(T_\ell\) is the scalar degree of \(\rho(R)\), and on intervening portions the threshold is locally constant including rejected hits. Summing gives the L-hit scalar mass with complementary winding \(\ell\) as
\[
 T_\ell(\mathrm{end})-T_\ell(\mathrm{start}).
\]
The N-hit mass with complementary-side winding j is \(U_j(\mathrm{start})-U_j(\mathrm{end})\). These signs refer to the scalar residual \(\rho(R)\) in increasing interval coordinate, not a perpendicular component measured along a fixed geometric ray.

At the original I/E ends of the short interval,
\[
 J_I=2q_T^I-1,\qquad J_E=2q_T^E.
\]
The total L-hit mass is \(q_T^E-q_T^I=d\), either by telescoping k directly (w changes by the same amount where l stays constant) or summing odd-threshold differences. Only finitely many winding classes occur on a compact band. The complementary first-parameter interval goes E to I in the same direction, so each threshold mass there is the negative of its short-interval counterpart, by periodicity of the moving loops. This does not assume zero winding of the full pair test or equality of the two selected prediction signs.

## 3. Odd product and the new cyclic roles

The odd integer d ensures some fixed \(\ell\) has odd L-class short-interval mass; its exact threshold mass \(\tau=T_\ell(E)-T_\ell(I)\) is then +1 or -1 on **every actual base pair** of the chosen q classes. Select one genuine R-hit on L with this complementary winding in each of the two first-parameter intervals. Their scalar parameters are independent over the original pair, with respective signed masses \(\tau,-\tau\). Their fiber product thus has mass \(-\tau^2=-1\). The product with the original odd pair degree is odd. One can instead sum all L-hits without refining \(\ell\), obtaining fiber mass \(-d^2\) which is again odd. The two newly missing P predictions need not have the same sign.

This is product degree on the actual moving pair zero spaces. The newly specified labels are locally constant on the scalar root subsets, disjoint from the rejected roots; endpoints are clear. On each compact common-gap band, the original pairs are compact, their lift-difference sign is clopen, and the two interval parameter spaces are compact. The same scalar product/excision and compact-component continuation as common-diagonal-gap apply. At an R-hit the new triangle has the two old base endpoints and R as true vertices; P is its remaining prediction and misses the curve by square exclusion. Their nonzero sizes have positive minima on compact positive-gap bands by injectivity and the square side/diagonal relation. The two new unordered base pairs are distinct from each other and each old base pair: their first parameters are strict interiors of disjoint circular intervals, with a common h different from \(1/2\). They may share individual vertices across triangles; a common square is not asserted. The positive-boundary opposite-arc winding of the newly genuine observer R is \(\ell\), because its opposite arc is precisely N. If \(\ell\ne0\), its true turn in the new order direction differs from its straight residue by \(2\pi\sigma'\ell\), with \(\sigma'\) the new order, hence has modulus at least \(3\pi/2\) and gives wide-observer protection.

The cyclic role consequences use the new geometric triangle equation \(X'-Y'=i(Z'-Y')\):
- T=Y (diagonal): \((X',Y',Z')=(Z,R,X)\). The selected L is the short g-arc Z→X, so R on it gives order \(\sigma'=\sigma\) and middle observer R is the right-angle mark.
- T=X (leg YZ): \((X',Y',Z')=(Y,Z,R)\). The selected L is the short g-arc Y→Z. R on it gives cyclic order \(-\sigma\), with local middle R an acute mark.
- T=Z (leg XY): \((X',Y',Z')=(R,X,Y)\). The selected L is the long g-arc X→Y (opposite original Z). Here cyclic order is \(-\sigma\). The local middle is one of the two old base marks X,Y, not R (which lies off their short complementary arc); which base mark is middle is not fixed.

Thus the odd original q-refined pair forces either two same-order right-angle-middle new triangles or two opposite-order new triangles, with odd joint degree. In the latter case the new order sign for observer R may reverse the signed turn, but its POSITIVE-boundary winding remains exactly \(\ell\), so the wide-turn criterion is invariant.

## 4. The particular reverse-exterior refinement

For T=Y (the A observer in geometric A,B,C notation) in the refined reverse inside/outside classes \(q_Y^I=0,q_Y^E=-1\), one has \(J_I=-1,J_E=-2\). Exactly one odd threshold crosses, namely \(1-2\ell=-1\), \(\ell=1\), with signed mass -1 on the short interval and +1 on the complement. No even threshold crosses. These new triangles both have original reverse order and the right-angle vertex R on the short arc; the positive-boundary true opposite-arc winding at R is 1, giving its g-order increment \(\pi/2+2\pi(-1)=-3\pi/2\). They are genuine wide-observer triangles with odd actual joint fiber product, without any exact spiral profile. They may have either missing-P sign. In other q classes a nonzero \(\ell\) is not guaranteed: for example an odd threshold at \(\ell=0\) alone is consistent with the bookkeeping.

The new short-interval triangle has its true endpoints near original p in small cells; the complementary triangle may or may not stay near p. All sides shrink as the common pair gap tends to its collapsing end, by uniform continuity and the square relation. New q vectors and other true-observer labels can vary, and no fixed new refinement across scales or common positive physical side is proved. The theorem does not preserve the original n vector on the new triangles. It supplies actual same-order right-angle-middle OR opposite-order odd-degree alternatives, not a nonzero all-gap difference or fourth contact.

## 5. Exact exceptional q pattern for absence of a new wide threshold

The transfer of §1 works for every T, not just an odd-difference coordinate. Suppose for all three coordinates every nonzero threshold mass is at the zero complementary winding (\(\ell=0\) for L or j=0 for N). A threshold at an integer n changes between the endpoint J-values exactly when \(\min(J_I,J_E)<n\le\max(J_I,J_E)\). All integers in this interval are among the odd thresholds \(1-2\ell\) and even thresholds \(2j\). If only the two zero-winding thresholds 1 and 0 change, the interval can cross only integers 0,1. Its length is odd since \(J_I=2q_T^I-1\) is odd and \(J_E=2q_T^E\) is even. Thus it crosses exactly one threshold, and the endpoints must be either
\[
 (J_I,J_E)=(-1,0)\ \text{or}\ (1,0).
\]
Equivalently \(q_T^E=0\), \(q_T^I\in\{0,1\}\). Across all coordinates the winding sums give precisely \(q^E=(0,0,0)\) and a one-hot \(q^I\).

Consequently every other q pattern supplies some T with a changed threshold of nonzero complementary winding, whether or not this particular coordinate's total difference d is odd. Transfer the original fixed odd q classes to its common chosen pair gap. Select the actual hit class corresponding to that specific changed threshold (L with \(\ell\ne0\) or N with j nonzero). Its signed mass is +1 or -1 on the first interval, and its negative on the complement. The two selected independent fibers give odd product just as in §3. At an N-hit, the new observer R's positive-boundary winding on its opposite arc L is j, so the same wide-turn conclusion applies. The N-hit cyclic order is opposite to the corresponding L-hit order: T=Y gives order \(-\sigma\) and acute middle, T=X gives order \(\sigma\) and a base mark middle, T=Z gives order \(\sigma\) and acute middle R. The parameter-direction winding integer used by matched-ends for the new observer is \(\sigma'\ell\) or \(\sigma'j\) (where \(\sigma'\) is the new order), while the loop integer in this threshold argument stays positively oriented. No equality of the two new missing-P signs follows from these arc-refined masses.

The exceptional one-hot/zero pattern is a genuine surviving bookkeeping possibility; these threshold arguments do not exclude it. Nor does the wide alternative alone give an all-gap imbalance: the complementary family may return at the original p, and matching its actual base to an opposite-sign family remains open.

## 6. Keeping track of the new prediction sign

Fix the threshold selected in §3 or §5 and denote its R-hit class (L with fixed complementary winding or N with fixed complementary winding) by H. For a fixed pair gap h define \(M_+\), \(M_-\) as the two GLOBAL signed scalar degrees of \(\rho(R)\) on the entire u-circle in H, further restricted to the missing-P sign + and -. These degrees use increasing u, regardless of the eventual direction of either short or complementary interval.

These restrictions are clopen in the actual scalar zero set: the arc type and the complementary winding are locally constant as proved in §2, and square exclusion prevents P from hitting the curve at an R-zero. On compact h-bands all such zeros are compact, the two predictions avoid the base segment, and the base never collapses. The localized scalar degrees therefore persist in h by excision/homotopy invariance. This is the degree of a real map on a relatively open part of the oriented parameter circle. If an entire circle consists of R-zeros, its degree is zero (homotopy to a nonzero constant on a compact oriented manifold without boundary); the clopen labels are then constant. The threshold calculation around one full u-period gives
\[
 M_++M_-=0.
\]
This does NOT separately give \(M_+=M_-=0\).

For each actual old I/E pair select its directed short u-interval from I to E, of direction \(e\in\{+1,-1\}\). Let \(m_+,m_-\) be the short H-hit signed masses split by P sign, and \(n_+,n_-\) the corresponding complementary interval masses in the SAME direction. The fixed threshold has short mass \(\tau\in\{+1,-1\}\). Thus
\[
 m_++m_-=\tau,\qquad n_k=e M_k-m_k.
\]
The independent two-fiber product restricted to SAME missing-P signs has integer weight
\[
 S=m_+n_++m_-n_-
   =eM_+(m_+-m_-)-(m_+^2+m_-^2).
\]
The OPPOSITE-sign product weight is
\[
 O=m_+n_-+m_-n_+
   =-eM_+(m_+-m_-)-2m_+m_-.
\]
Both \(m_+-m_-\) and \(m_+^2+m_-^2\) are odd. In particular
\[
 S\equiv M_+-1,\qquad O\equiv M_+ \pmod2.
\]
The parity is independent of the old root pair and of e. The products use the actual scalar fibers as in §3, not free choices of crossings. Clopen restrictions of the compact products ensure local degrees and continuation with positive side on compact positive-gap bands. Consequently:

- If \(M_+\) is even there is an odd actual joint product of new triangles with SAME missing-P sign, both in H. The threshold by itself did not give this stronger sign agreement.
- If \(M_+\) is odd there is an odd actual joint product of new triangles with OPPOSITE missing-P signs in H. Moreover the new pair chart independently has an odd GLOBAL degree of actual triangles of each missing-P sign, selected by H. Indeed append the unknown true parameter of R with the equation \(g(v)=R\). The boundary-collar elimination in [arms-at-small-scales](arms-at-small-scales.md) applies to these compact clopen scalar roots, including nonisolated roots. The two-dimensional degree modulo two equals the scalar degree modulo two. The resulting selected global triangle degree is independent of the original I/E pair and retains the true-observer complementary winding of H.

In the second case one may extract some odd fine label on each sign at a fixed h, and preserve that label on compact h-bands. One must NOT infer that the fine class is the entire degree of a chosen full true-observer vector before separating prediction winding classes, or that the two signs share a new fine label. For T=Y the independent chart uses the diagonal gap, not the original leg gap; oddness of a selected diagonal-gap degree does not imply oddness of an unrefined leg-gap degree. These alternatives strengthen actual sign matching, but do not force the paired ordered endpoints to coincide.


## 7. Pair-independent transfer by a periodic product identity

There is a complementary global comparison using only the original odd inside degree in the ordered-leg chart, before making any local I/E pair. Its true-observer winding must be distinguished from the prediction winding.

Take T=Z, with \(U=X=g(u), V=Y=g(u+h)\), \(h=1-r\), \(P=V+i(V-U)\), \(R=U+i(V-U)\). As in §2 let L be the directed arc X→Y (closed by its return chord), N the complementary arc Y→X. Orient both loops positively on the original curve. These arc names designate fixed cyclic roles even when parameter lengths exchange. Original P hits with the prescribed order occur on N. At such a hit \(q_L(P)\) is the positive-boundary TRUE-observer winding of original Z. Fix its integer j. It equals \(\sigma n_Z\) for the directed integer \(n_Z\) in [matched-ends](matched-ends.md), not \(n_Z\) itself when \(\sigma=-1\).

The published ordered-leg odd inside-degree input chooses an order with odd total inside degree. At a fixed interior gap this compact inside zero set splits into finitely many true-observer j classes, so some j class is odd. This j-only class remains odd for all \(0<h<1\) by compact-band clopen homotopy invariance. Boundary-collar elimination as in [arms-at-small-scales](arms-at-small-scales.md) shows that the global scalar signed mass
\[
 A=\deg\bigl(\rho(P);\ P\text{ hits }N,\ q_L(P)=j,\ \rho(R)>0\bigr)
\]
in increasing u is odd. The signed degree conventions are needed only modulo two here. No q restriction or local cell is needed in this step; any chosen extra restriction must actually be expressible in the scalar selection for this argument.

Off the P-curve hits write \(p=\mathbf1_{\rho(P)>0}\), \(k_P=q_L(P)\), \(l_P=q_N(P)\), and let
\[
 B=\mathbf1_{J_P\ge2j},\qquad J_P=2k_P-p.
\]
This is the even threshold of §2 for P, so near a selected P-hit with \(q_L(P)=j\) on N, \(B=1-p\) at nearby off-boundary parameters. At all other P hits B extends locally constantly. At every P-hit R is off the curve. At every R-hit P is off the curve, so B is defined and locally constant. Put \(w=\mathbf1_{\rho(R)>0}\) away from R-zeros. The periodic binary product \(B w\) is locally constant away from the selected changes. Isolate the compact, disjoint P-hit and R-hit classes by intervals with clear ends, exactly as in §2; no common P/R zero exists by square exclusion. Telescoping the product changes around one full period gives
\[
 0=-A+\deg\bigl(\rho(R);\ B=1\bigr).
\]
The minus sign is because B equals \(1-p\) at the relevant P-hits: their product-jump mass is the negative of the scalar P mass when \(w=1\), and zero when \(w=0\). At each R-hit the product jump is B times the signed scalar R mass. This comparison is valid for nonisolated hits as well, because the local relations identify the changes at the ends of isolating intervals. In particular the selected actual R scalar class has odd global degree A modulo two at EVERY interior h.

Here B's meaning can be stated in the new triangle chart \((X',Y',Z')=(R,X,Y)\), missing prediction P. At a genuine new R on N, its opposite arc is L, and let \(q'_R=q_L(P)\) be the P-prediction winding of that opposite arc. At R on L, its opposite arc is N, so \(q'_R=q_N(P)\). In either case the loops defining q' use positive-boundary orientation. The exact selection is
\[
 \begin{array}{c|c|c}
 \text{new hit arc} & J_P & B=1\\ \hline
 N & 2q'_R-p & q'_R\ge j+p\\
 L & p-2q'_R & q'_R\le -j .
 \end{array}
\]
The new order is \(\sigma\) for N and \(-\sigma\) for L, and p is its missing-P interior/exterior indicator. In particular if \(j>0\), selected new prediction winding \(q'_R\) is necessarily nonzero. This is a claim about the prediction observer P, NOT the true-observer winding of R. It does not ensure a wide angle at R.

The right-hand scalar class can again be lifted to actual triangle zeros with the same odd degree modulo two by boundary-collar elimination. Here the base is an ordered leg, though the new leg uses the other acute role. Arc type, p, and the q' inequality give a clopen geometric selection on this compact zero set; the selected global class spans every compact positive-gap band by degree continuation. At a fixed h, finite refinements into arc type, p, true-observer vector and prediction winding vector show that at least one fine class has odd degree and retains it over compact h-bands. The new true vertices are distinct, P misses the curve, and nonzero physical side has a positive lower bound on such bands by base injectivity. There is no local-cell attachment or equal-size matching assertion.

This global transfer dispenses with the original actual I/E pair and is stronger in that respect than the M dichotomy of §6. But it does not imply odd UNWEIGHTED full-vector degree in the transported class (the B=0 roots with the same true-vector and sign may cancel its oddness). It also does not give two matched signs, a new all-gap signed mismatch, or convergence at positive physical side. The original total ordered-leg ray winding already gives an odd unrefined inside degree on the other leg using the whole other-positive-ray count; that independent fact does not attribute it to this threshold-selected subset.

For clarity, the gap between refined and unrefined oddness is a genuine algebraic issue. For example, the scalar signed R records on N with one fixed true-observer vector could have missing-sign + masses +1 at \(q'_R=1\) and +1 at \(q'_R=0\), and missing-sign - mass -2 at \(q'_R=0\). For \(j=0\) their selected B=1 mass is -1, while their unrefined + and - masses are both even. The N total is zero. Add an independent L class with missing-sign + mass +1 and - mass -1 at \(q'_R=2\) (so B=0). This supplies odd overall missing-sign + mass outside the selected class. This is an algebraic set of charge records, not a Jordan realization or a counterexample to a stronger geometric constraint.

If the original selected P-hit class is on L instead, the same product proof uses the odd threshold \(T_\ell(P)\), equals p rather than \(1-p\) at its selected hits. The transported R scalar mass is then the negative of the original inside P mass. All signs here refer to increasing u and positive-boundary winding numbers, not smooth transverse crossings.

The identity is reciprocal. For any threshold \(T_\ell(J_R)\) on R, take the product with p. Its total jump yields
\[
 M_{L,\ell,+}=-\deg\bigl(\rho(P);\ T_\ell(J_R)=1\bigr);
\]
for \(U_j(J_R)\) instead it yields \(M_{N,j,+}=\deg(\rho(P);U_j(J_R)=1)\). Adjacent thresholds isolate the J-value and thereby a prediction-winding/sign aggregate on genuine P roots. This does not automatically isolate their other true-observer labels. Multiplying two threshold functions, one for P and one for R, similarly balances the corresponding selected-label jumps, provided the other factor is locally constant at each selected hit; disjoint P/R hits guarantee this. Such a comparison still weights by the prediction-loop winding, not by independent labels of the true third mark.

## 8. Refinement by two periodic ladders

In §7 fix the original N-hit/P class j. Refine its odd inside mass by the original prediction winding \(q_Z=q_L(R)=k\), choosing an odd scalar mass \(A^+_{j,k}\) (finite clopen selection and compact-band invariance). Write \(C_v(Q)=\mathbf1_{J_Q\ge v}\) for either prediction Q off the curve and put \(D=C_{2k-1}(R)-C_{2k}(R)\). At the genuine P hits in the j class, D is 1 exactly for the desired R inside and \(q_L(R)=k\), since \(J_R=2q_L(R)-w\). Keep B from §7. Let \(R_{N,l}(B),R_{L,l}(B)\) denote GLOBAL signed R masses on the indicated actual hit arc, with complementary winding l (TRUE-observer winding of the new triangle), restricted by B=1.

At an R-hit, the two adjacent thresholds comprising D give precisely two possible changes: on L with complementary winding \(1-k\) the odd threshold increases with w, and on N with complementary winding k the even threshold decreases with w but is subtracted. D therefore jumps by \(+\deg\rho(R)\) on each selected class and zero at all other hits. The periodic product B D and disjoint P/R hits give
\[
 A^+_{j,k}=R_{N,k}(B)+R_{L,1-k}(B).
\]
For an original exterior mass \(A^-_{j,k}\), use \(D=C_{2k}(R)-C_{2k+1}(R)\); its two selected classes give negative jumps, hence
\[
 A^-_{j,k}=-R_{N,k}(B)-R_{L,-k}(B).
\]
All signs use increasing u. Compact disjoint isolating intervals justify the telescope even at nonisolated hits.

The odd A-plus class forces at least one odd right-hand term in a fixed new arc type/order and with a fixed TRUE-observer winding of R (k on N or \(1-k\) on L, positive-boundary convention). It retains the precise new prediction-winding/sign restriction B from §7. If \(k\notin\{0,1\}\), both arc choices make this true observer wide. If \(j>0\), both force nonzero new prediction winding as well. Refine the new term further by missing-P sign and remaining exact finite winding labels and carry its odd degree on every compact band by actual root/collar elimination. The B=0 roots and discarded other arc type are not controlled; this is not an unweighted true-vector odd-degree conclusion.

An abstract signed-charge ledger shows this transport need not create a wide true observer. Consider the periodic plaquette
\[
 (J_P,J_R):(-1,-1)\to(0,-1)\to(0,0)\to(-1,0)\to(-1,-1).
\]
Each coordinate has interior indicator 1 at -1 and 0 at 0. Each change crosses only even threshold 0: hit on N with true complementary winding 0. P's inside-of-R scalar mass is -1 at \(J_R=-1\) and exterior mass +1 at \(J_R=0\); reciprocal R masses are opposite. On the other-coordinate hits the prediction winding of the corresponding L loop is always 0. Full vectors can be assigned n=0 in positive order, q one-hot at the right angle for interior predictions and all-zero for exterior predictions. Every product/threshold jump identity on this ledger holds by telescoping. This is an arithmetic limitation, NOT a Jordan realization or a simultaneous model of its three different pair charts.


## 9. Actual projected pair degree as an additional clopen label

Keep T=Z and common h=1-r for original I/E roots. Use the original globally odd fixed full true-observer vector on inside roots. Its exterior degree is odd too: first sum the local full-vector zero-total degree on small-r guarded cut cells, then use global compact-band invariance. At one reference h choose an odd q class on each sign of this same vector and retain these actual classes at every \(0<h<1\). The scalar P root sets \(K_I(h),K_E(h)\) are compact, disjoint and have odd mod-two degrees by boundary-collar elimination.

At their endpoints \(J_R(I)=2q_Z^I-1\) and \(J_R(E)=2q_Z^E\) differ in parity. There is always an integer threshold strictly above the smaller endpoint and at most the larger. Fix it (odd or even), letting \(H(h)\) be its selected actual R-hit class from §2. This works even if the q-coordinates are equal. For each actual old pair \((v_I,v_E)\in K_I(h)\times K_E(h)\), take the **positively directed** open interval v_I→v_E on the u-circle (allow wrap) using increasing g-parameter u. The scalar mass of the selected R hits on that interval is +1 or -1 by the fixed threshold telescope. No short-interval choice or common local cell is necessary.

Define a new bit on the actual R-zero cylinder restricted to H:
\[
 w(h,u)=
 \deg_2\{(v_I,v_E)\in K_I(h)\times K_E(h):
                  u\text{ belongs to the open interval }v_I\to v_E\}.
\]
This is the actual joint scalar pair degree (product equations in the two first parameters, excised to the relatively clopen incidence), not a free count of possible pairs. Square exclusion gives disjoint P- and R-zero parameters at fixed h, and I,E cannot share a first parameter (they would have identical remaining prediction). Circular interval membership is thus relatively clopen on the compact incidence of the three root sets. At every actual (h,u) of H, isolate the admitted old pair roots from rejected ones; on a sufficiently small neighborhood of (h,u), the pair equations, labels and isolating faces retain clearance by compactness. Excision/homotopy gives a constant mod-two pair degree there. Hence w is locally constant on H over the whole open gap interval; it need not have a limit at a collapsing gap end.

Here is a finite-degree proof of the projected oddness. At fixed h partition \(K_I\times K_E\times H\) into finitely many product-clopen blocks subordinate to the membership condition. For this, the clopen incidence and its complement in the compact product have positive mutual distance when both are nonempty. Holding the other two coordinates fixed, changing one coordinate a sufficiently small distance cannot change membership. Partition each coordinate by equality of all its membership sections over the other two factors. Each class is relatively open and closed, and the classes are finite by total boundedness and this uniform distance. Their product partition has the desired property. Degree excision and multiplication give finite additivity and Fubini for the three actual scalar equations. Summing first over the R coordinate gives odd joint degree, because the admitted R fiber degree is one modulo two for EVERY old pair and the old pair product degree is odd. Summing first over old pairs gives the R degree with weight w. Hence
\[
 \deg_2(\rho(R); H,\ w=1)=1
\]
on every interior h. This requires neither continuous point selections nor smooth transversality. Compact-band exclusion and clopen w carry the new odd degree globally. At reference h select an odd new sign/order/full true winding label within this H,w class, preserve it by homotopy, and lift actual new triangle zeros by boundary-collar elimination.

The common pair is the other leg; reflecting the curve and swapping the acute labels converts it to the standard ordered-leg chart without changing lengths, oddness, or the new order sign relative to the now-positive parametrization. Its preferred gap is h or 1-h according to the chosen hit arc. Consequently this odd class may be used with actual fixed-true-vector compact-band recuts and empty-wall all-gap cap comparisons. Extra clopen label w is retained on genuine selected roots; cut clearance follows from actual full-vector protection independently of w. One cannot assume w extends to the deformed non-square target roots used for unmarked local cancellation. No common opposite-sign new refinement, unweighted degree oddness, or all-gap mismatch is implied. This projects an actual old-pair degree rather than retaining its pair variables, but leaves the positive-size fourth-contact problem open.

Gauss derived the moving-arc threshold, two-ladder transport and geometric role comparison; Lead supplied the exceptional q-pattern classification, periodic-product transfer, and projected pair degree idea. Erdős independently checked the scalar threshold signs, positive-loop versus parameter-direction conventions, cyclic roles, compact actual selections, and derived the missing-P-sign dichotomy and reciprocal product interpretation. Gauss checked the dichotomy, projected degree selection, product formulas and precise scope of transported labels. This is paper only; neither the unrestricted theorem nor the genuine new continuation geometry is claimed Lean-verified.
