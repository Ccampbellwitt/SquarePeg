# Full diagonal marker in the old exterior pocket

Conditional paper addendum to the free acute-narrow projection. Assume its favorable-cell odd free row, all stated compactness/degree hypotheses and square exclusion. Thus P,Z,Y form a square triangle right at Z, actual positive cyclic order P,Y,Z, prediction R=P+Y-Z in exterior pocket D_X of J_X=(A,S); Y,Z in adjacent J_Z=(S,B), retained linear order Y<Z. True n and predicted q agree in roles (Y,Z,P) with (a,b,0), a=-b!=0. Fixed P=A row odd.

## Complete marker insertion, with both loop values retained

For fixed base at P=A, on open ray segment ZR write
    ell_1(m)=wind(Y->Z + ZY; m),
    ell_2(m)=wind(Z->P + PZ; m).
The loops use actual positively oriented boundary arcs and indicated straight chords. On closed D_X intersected with ZR, these integers are continuous: the actual arcs are contained in the closure of J_Z and its continuation Z->A through B and A (for Z->P), disjoint from int D_X. Potential common endpoints A,S cannot belong to the open ray inside Int H; moreover both straight chords avoid open ZR. The same holds at R. Here ell_1(R)=q_P=0, ell_2(R)=q_Y=a. Z is outside closed D_X and R is in its interior. The pocket-sheet parity argument, using intervals around the clopen selected state (ell_1,ell_2)=(0,a), shows that the full actual intersection/marker fiber on J_X, m in open ZR, has odd mod-two scalar crossing degree. Mouth AS misses open ZR, which lies in Int H since R in Int H and Z in H. All selected interval endpoints other than R can be taken outside closed D_X; scalar comparison follows from graph elimination of the actual line parameter, with winding difference at the endpoints. This is a full geometric marker fiber, not a nearest-hit choice.

## Exact split labels without an extra marker formula

Actual order is P,M,Y,Z at P=A. Write M=Z+lambda(R-Z), 0<lambda<1. Both subtriangles P,M,Z and M,Y,Z have positive order and orientation. Let i_1=wind(P->M+MP;Z), i_2=wind(M->Y+YM;Z). Adding their loops, the straight triangle correction P M Y is disjoint from Z and has zero index there; so i_1+i_2=b. In subtriangle P,M,Z, the winding at M is ell_2=a, at P is zero by support, hence i_1=b by the positive-triangle sum rule. Thus i_2=0, and in subtriangle M,Y,Z the winding at M is ell_1=0, at Z is i_2=0, forcing the winding at Y to vanish. Retain all these integer labels upon release:
    (n_P,n_M,n_Z) in P,M,Z = (0,a,b);
    (n_M,n_Y,n_Z) in M,Y,Z = (0,0,0).
In particular M is genuinely wide in the first subtriangle, rather than merely inside H. This also verifies the acute-split sum directly.

## Global proper odd marked class

Iterated compact-row scalar graph degree gives the odd full fixed-P=A marked row from the odd free base row and odd complete fiber. Release P retaining base n=q and R in int D_X, M in J_X on open ZR, split labels and actual order P,M,Y,Z. Positive-size limits cannot lose M at R (would complete a square) or at Z (M/Z protected in distinct adjacent cells; common endpoint S is supporting, with nonzero Z winding at positive size). No other collision or label wall occurs. At zero base side the true points and R collapse at S by the free-class pocket condition, and M follows by convex combination. Thus the old fixed-P=A row recuts to odd directed P-Y and P-Z gap degrees, on compact positive gap bands, because those cells are remote from A. The marked gap-color identity and additivity give odd P-M as well; a direct recut at A using M would not be justified because A is in its cell closure. This is the specified marked class, not the unmarked union. All three non-P marks have genuine nonzero winding in at least one actual triangle or subtriangle and avoid supports.

The linear order M<S<Y<Z and cyclic order P,M,Y,Z imply P lies on the complementary cyclic arc Z->M, excluding S. As P approaches S from incoming side, local order is P,M,S,Y,Z; from outgoing side it is M,S,Y,Z,P. Both ends collapse at S. This strengthens the two-cell geometry, but does not contradict the oddness or force a positive square. In the normalized frame P=0,Z=i,Y=1+i,R=1, M=lambda+i(1-lambda), both subtriangles have angle 45 degrees at Z and become square triangles right at M only when lambda=1/2. The marker degree alone gives no such midpoint equality. A future shape transport would have to isolate that wall while preserving the other labels.

Independently audited by audit_retarget. Conditional ordinary degree paper argument only. No Lean verification and no unrestricted proof.