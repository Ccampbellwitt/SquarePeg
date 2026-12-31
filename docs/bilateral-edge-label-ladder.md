# Bilateral edge-aspect retarget and finite signed label ladder

Conditional paper sequel to the high-face projection (#313). It applies at fixed P=A to the adjacent protected cells J_X=(A,S), J_Z=(S,B), exterior pockets D_X,D_Z, positive boundary orientation. Fix nonzero a=-b. M in J_X and W,Z in J_Z. All labels are ordinary integer winding values. Assume square exclusion and the inherited compact scalar graph/isolated degree calculus. The motivating branch is odd free narrow-right n=q, prediction in int D_Z; the ladder retains all predicted labels in one arithmetic column, not just n=q.

## Full edge-marker state, both orders

For every fixed true narrow-right square triangle P,M,Z, actual order P,M,Z, normalize P=0,M=1,Z=i by the positive complex factor d=M-P. Its true labels in these roles are (0,a,b). Write R=1+i. For E on the vertical open segment MR within closed D_Z define
    l_1(E)=wind(P->M+MP;E),
    l_2(E)=exterior-side wind(Z->P+PZ;E).
Both are continuous integers: the first loop avoids D_Z; for the second, the alternate expression -wind(P->Z+ZP;E) agrees in int D_Z by exterior winding zero, and extends at actual boundary E after Z, where the first loop would meet E. At before-Z boundary use the first expression. Chords miss the ray; endpoints of the mouth handled by whichever loop avoids E. Fix state (b,s), s any integer. Mouth points cannot be selected since l_1 is zero at a supporting observer. M is outside closed D_Z; R misses Gamma by square exclusion.

At actual w=1+iv, 0<v<1, the state is equivalent to the following complete split labels (P support):
* Both orders: P,M,w has positive geometry and n=(0,a,b), by n_w=l_1=b and sum zero.
* w BEFORE Z: P,w,Z positive, n=(0,s,-s), as n_w=l_2=s.
* w AFTER Z: P,Z,w negative geometry, n=(0,1+s,-s), as n_w=-l_2=-s and reverse sum one.
Retain original P,M,Z n too. Conversely these labels reproduce the state. No additional marker truncation.

The full exact scalar crossing fiber, both orders, has signed mass -I_N, where I_N is one iff R is in int D_Z with q_Z=b,q_M=s,q_P=a-s, zero otherwise. This is the clockwise pocket-sheet degree: vertical ray starts outside, ends inside only for the selected endpoint state; selected intervals do not meet mouth. At each interval graph eliminate the line parameter; winding difference of clockwise pocket boundary is -1 on entry. Equivalently mod-two fiber is I_N. On exterior R sum q=0. Arbitrary base R outside H or on mouth contributes zero. Full scalar graph localization with base residual identifies the complete marked entry degree with -N_s, where N_s is the signed degree of the free narrow-right class with exactly those q labels and int D_Z prediction (n fixed as above). The assumed odd n=q is N_a odd. Let B_s and A_s denote signed entry degrees in before/after-Z orders respectively, with domain orientation (m,z,w) and output square residual followed by marker real part. Then
    B_s+A_s=-N_s.

## Bilateral complete aspect box, uniform compactness

Release the leg aspect both upward and downward:
    P=0, M=1, Z=it, W=1+iv,   t>0, v>0.
Keep n(P,M,Z)=n(P,M,W)=(0,a,b), fixed cells and either cyclic order P,M,W,Z or P,M,Z,W. Keep its exact third split labels from the preceding table. At fixed P=A, these labeled zeros across ALL s have compact positive geometry in t,v:
* Let r=|M-P|. If r->0 then Z remains remote (closed J_Z disjoint A). Actual P->M is the short arc (M in J_X, and complement contains Z), so its winding n_Z=b about Z vanishes, contradiction. Thus r floor. Uniform diameter bounds t,v above.
* t floor: |Z-P|=tr>=dist(A,closed J_Z)>0, and r bounded above.
* v->0 would identify W=M in the common cell endpoint S. Old P,M,Z remains genuine by the r,t floors; n_M=a!=0 excludes M at support.
* All other collisions excluded by normalized coordinates. Determinants of P,M,Z and P,M,W and P,W,Z are respectively t,v,t times r^2; P,Z,W is reverse with determinant -t r^2. Hence every used triangle genuine in limits. M protected by a, Z and W by b in original/new triangles, so cell endpoints clear, and order and all split labels clopen. Compactness includes both orders. Therefore split integers take only finitely many values, uniformly over all selected s; this does not require a root count or transverse derivatives.
The corresponding free N_s and new U_c rows below also have compact union: r floors as above, nonzero true windings keep cell endpoints away, and selected predicted winding q_Z or q_W=b excludes hull mouth (square exclusion excludes Gamma). All predicted labels continuous integer on these compact unions, hence finitely supported.

At t=1, v<1 is the complete edge entry. Apply degree conservation to either half t>=1 or 0<t<=1 with v<=1. No far t or lower v face by the uniform compactness. The corner t=v=1 is the actual square forbidden by hypothesis. Thus both v=1 faces (t>1 and t<1) have degrees determined by the SAME complete entry order sector, not just a chosen component. The new actual square triangle P,M,W right M has n=(0,a,b), M and W in DISTINCT adjacent protected cells; its predicted Q=i. Old Z lies strictly beyond Q or strictly inside PQ on the same ray, respectively. The old base n(P,M,Z) and split labels persist.

On global release retain all actual triangles/order/cells and t range. Positive new base size prevents t->infinity and all pair collisions except possible t->0 or v=1 already fixed. At t->0, Z=P, actual Z->P must be short (other arc contains remote M); n_M=a then vanishes, contradiction. t->1 gives full square. If new P,M,W collapse but old Z remains remote, short P->M arc (complement contains Z) contradicts n_Z=b. Thus both marked alternatives proper. Fixed-P recut directly uses remote Z/W cell; use marked gap colors for P-M if needed, not direct recut at endpoint A. No assertion that the two families are one connected carrier.

## Onward projection and exact arithmetic state

At v=1 fix the new true square triangle P=0,M=1,W=1+i, actual order P,M,W, n=(0,a,b) in these roles, M in J_X, W in J_Z. Q=i predicted. On either ray interval 0<t<1 or t>1, E=it in closed D_Z, define
    e_1(E)=wind(P->M+MP;E),
    e_2(E)=exterior-side wind(M->W+WM;E).
The second extends using -wind(W->M+MW;E) on actual boundary E before W, as above; on actual E after W use the first. At mouth endpoints choose the avoiding loop. The ray misses corresponding closing chords (apart from P, outside closed D_Z). Select (e_1,e_2)=(b,c), c any integer. Mouth excluded by e_1=b!=0.

At actual Z, old P,M,Z true labels (0,a,b) are equivalent to e_1=b (P support, positive sum zero). For Z AFTER W, the triangle P,W,Z is positive. Splitting loop P->W at M, the geometric correction triangle P M W misses Z (Z=it on x=0, t>0), hence n_Z=b+c, n_W=-b-c. For Z BEFORE W, triangle P,Z,W has reverse geometry; exterior sum of the three original P,M,W loops at Z gives n_Z=-b-c, hence n_W=1+b+c. These are complete state identifications for both orders.

Comparing to the entry split labels:
    B_s: at v=1 Z AFTER W, c=a-s;
    A_s: at v=1 Z BEFORE W, c=a-1-s.
This is valid on both t halves. At Q in int D_Z, e_1=q_W, e_2=q_P, and exterior total q=0. Thus state at Q iff (q_P,q_M,q_W)=(c,a-c,b) on the new base. Let U_c be its signed free degree, exact n=(0,a,b), Q in int D_Z, fixed cells/order. Both open ray intervals give complete two-order fiber parity indicator I_U of this state at Q; inner signed mass -I_U, outer +I_U (P outside D_Z, far ray point outside H, selected mouth absent). This holds even when Q outside H/pocket, giving zero.

## Sign accounting and finite ladder

Orient all actual parameters in boundary direction; keep domain order (m,z,w) for entry and (m,w,z) for new marked face. Complex division by d rotates/scales with positive determinant. In extended variable order (m,z,w,t,v), rows
    F=(Z-P)/d-it, H=(W-M)/d-iv
ordered (Re F,Im F,Re H,Im H). At fixed t eliminate v in last row derivative -1, yielding minus entry degree. At fixed v=1 reorder domain m,z,w,t to m,w,z,t (one transposition), reorder output complex blocks to H,F (even), eliminate t in Im F derivative -1, giving PLUS new marked degree. Boundary orientation at lower t=1 and upper v=1 is positive in these face variable orders, hence upper t-half gives new degree E_entry. At upper t=1 (lower t-half) boundary orientation reverses, so lower t-half gives -E_entry. The ray scalar on both ends is real normalized coordinate; signed pocket crossing is winding(endpoint)-winding(start), not an unsigned count. These sign computations are graph-elimination/degree orientations, so extend to nontransverse continuous zeros by localization, with no differentiability of Gamma required.

The outer complete projection therefore gives
    U_c=B_(a-c)+A_(a-1-c).
The inner projection has minus both sides and gives same formula. Together with entry,
    N_s+U_(a-s)=A_(s-1)-A_s.             (finite signed ladder)
All arrays finitely supported by the uniform compactness proved above. Consequently
    sum_s N_s + sum_c U_c = 0,
    A_k = -sum_(s<=k) (N_s+U_(a-s)),
    sum_s s*(N_s+U_(a-s)) = sum_s A_s.
In particular the mod-two cumulative relations hold. For initial s=a, a before-Z odd sector yields either odd free U_0 (q=n) or an odd different-order marked class with c=0; after-Z odd sector yields either odd free U_-1 (q-n=(-1,1,0) in roles P,M,W) or an odd different-order marked class with c=-1. The latter alternate classes retain genuine n_Z=b in old P,M,Z for proper release, and all exact split windings above. Reversing the aspect transport on a wrong-order class changes s by -1 for B->A and +1 for A->B; iterating wrong-order switches alone returns s, not a strictly decreasing label. Finiteness and the signed sum do NOT give a contradiction. We do not know that all N or U have one sign, or that only a single q class is nonzero.

## Same-base paired markers, only with an actual odd free class

For an odd free U_c row, over each SAME base, full inner/outer Z marker fibers have signed sums -I_U and +I_U. Their actual fiber product thus has mass -I_U^2=-I_U and odd total degree. This yields a genuine paired class with one Z^- in open PQ, one Z^+ beyond Q, both J_Z, same sheet state (b,c), and full old triangle n(P,M,Z^±)=(0,a,b); order sectors retained as finite clopen refinements. At positive scale t_-<1<t_+ implies distinct marks, separated on compact bands by square exclusion; t_->0 and remote t_+ collapse excluded by old labels as above. Every mark protected except P. This pairing follows from complete SAME-base fiber product, not from independent global odds of chosen order subrows.

Similarly an odd free N_s row has complete W^- and W^+ marker fibers on the inside/beyond intervals of MR, sign -I_N/+I_N, hence an odd same-base paired class. Global properness: W^- approaching M at positive size would hit S, impossible old M wide; W^+ remote under base collapse contradicts n_W=b of positive P,M,W^+ (short P->M). But transporting both W markers simultaneously through the aspect box MAY lose them to W^-=W^+=R on v=1 when t!=1; same-order marker collision is not prohibited by square exclusion, unlike distinct inside/beyond markers on the original free square-triangle base. Do not claim an extra separated mark on the new high face from that paired transport.

Conditional ordinary-degree paper argument. Independent reviewer audit_retarget passed the complete bilateral aspect, both endpoint state comparisons, signed face orientations, finite support, global release, and same-base paired fibers. The Lead separately checked the determinant signs and graph orientations. The signed relation is compatible, for example, with N_a=1, B_a=−1, U_0=−1 and all other entries zero, so it cannot itself contradict both matching-label classes being nonzero. No Lean certification, no positive fourth contact, and no unrestricted proof.