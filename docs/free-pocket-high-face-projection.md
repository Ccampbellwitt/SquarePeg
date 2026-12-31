# Projection dichotomy for the upward retarget

Conditional ordinary-degree paper continuation of the upward leg-aspect box. Its odd high-face marked row at fixed P=A consists of actual square triangles P,M,Z right at P, actual order P,M,Z with old extra y BEFORE Z (cyclic P,M,y,Z), M in J_X=(A,S), y,Z in J_Z=(S,B), and normalized frame P=0,M=1,Z=i, y=t+i, t>1. Retain n(P,M,Z)=(0,a,b), a=-b!=0, n(M,y,Z)=(0,0,0), original true n(P,y,Z)=(0,a,b). The missing corner of the new square is R'=1+i. All signs here are positive boundary orientation.

## Closed-pocket state for the entire ray

Over every fixed genuine narrow-right base P,M,Z in these cells and n labels, take the ray E=t+i, t>1. On its intersection with closed D_Z define
    e_1(E)=wind(path E->Z inside D_Z + ZE; M),
    e_2(E)=exterior-side wind(Z->P->M + MZ; E).
Path independence of e_1 follows since M is outside closed D_Z. The straight chord ZE misses M. For e_2 in int D_Z, the loop is genuine and winding of the whole boundary is zero, so e_2 also equals -wind(M->Z + ZM; E). The ray misses chord MZ. At boundary E before Z use the first loop, which avoids E; at boundary E after Z use the negative of the second, which avoids E. At support mouth/endpoints choose whichever loop avoids E. These definitions extend continuously and agree on interior because the two loops sum Gamma. Thus the pair integer state is continuous on the closed pocket-ray set.

At actual BEFORE-Z y, state (0,0) is exactly the three zero split windings of the genuine positive M,y,Z. Its n_y is e_2, n_M is e_1, n_Z their negative. The old true n_y(P,y,Z)=a is automatic from split chord correction with P support, as in the upward box.

At actual AFTER-Z y, the actual triangle M,Z,y is reverse-oriented geometrically. Its n_M=-e_1, n_y=-e_2, so the state (0,0) gives exactly n(M,Z,y)=(0,1,0). These are distinct actual order classes.

## No selected mouth crossings, by disjoint identity

Use the previously derived open sweep identity B_E-A_E=pi+theta_E-theta_M, for alpha=actual P->M in J_X and beta_E=P->S hull mouth followed by a disk path S->E in D_Z. The paths are disjoint except P. Choose beta along the actual S->Z arc when E=Z and along the mouth S->E when E is a hull-mouth point. The normalized directions from P have theta_M=0; orientation is that of the square frame, with directions in the same support semicircle at P (the initial mouth direction can be rotated independently in the identity proof).

At E=Z, A_Z=pi/4+2pi b, hence B_Z=7pi/4+2pi b. For E=t+i on mouth SB, E is supporting, so index of alpha+MP about E is zero; A_E=psi-theta_E, where psi=arg(E-M) in (0,pi/2) and theta_E=arg E. Hence B_E=pi+psi. A disk path E->Z via S has sweep B_Z-B_E=3pi/4-psi+2pi b about M, closure ZE has principal sweep psi-3pi/4. Thus e_1(E)=b!=0, including mouth endpoints distinct from Z and M. No selected mouth points. This proof uses no simultaneous straightening of infinitely many pockets.

## State at the prediction

If R' is in int D_Z, it is exterior to Gamma. Let q_Z=wind(P->M+MP;R'), q_M=wind(Z->P+PZ;R'), q_P=wind(M->Z+ZM;R'). The disjoint identity for a simple disk path from S to R' gives A_R'=pi/4+2pi q_Z, B_R'=3pi/2+2pi q_Z. Taking E=R' in the path definition of e_1 and closing by ZR' gives
    e_1(R') = b-q_Z.
The straight triangle correction in e_2 is zero outside triangle P M Z, hence
    e_2(R') = q_M+q_Z.
Since R' exterior, total q=0; state0 iff q_Z=b,q_M=a,q_P=0, i.e. q=n for the retained true labels.

Square exclusion keeps R' off Gamma. On the ray beyond R', select the complete (0,0) state, use finite compact intervals around it with endpoints outside closed D_Z except possible R', and compare signed boundary crossing by the pocket-sheet residual/winding lemma. The ray has bounded actual hits, can end at a fixed remote point outside H. No selected mouth contribution, so mod-two total of both actual order fibers equals the endpoint indicator of R' in int D_Z and q=n. This also covers arbitrary R' outside H or on the mouth (no selected endpoint then). Local graph elimination gives the corresponding identity of full fixed-support degrees, retaining all exact true labels. No arbitrary component projection or pointwise root counts used.

## After-order proper alternative

For actual y after Z with state0, write psi=arg(y-M), theta_y=arg y. From e_1(y)=0, B_y=B_Z+psi-3pi/4=pi+psi+2pi b. Disjoint identity gives A_y=psi-theta_y+2pi b; its principal chord increment is psi-theta_y. Therefore wind(P->M+MP;y)=b. In actual reverse triangle P,Z,y, n_y equals the sum of this index and wind(M->Z+ZM;y) (the straight triangle P M Z misses y), hence n_y=b. At fixed support P, n_P=0. Reverse sum is one, so
    n(P,Z,y)=(0,1-b,b).
Retain these exact labels on global release along with n(M,Z,y)=(0,1,0), base n(P,M,Z)=(0,a,b), shape t>1, order P,M,Z,y and cells. If base P M Z collapses but y remains remote, actual P->Z is the short parameter arc (complement contains y), giving n_y=0 and contradicting b. Positive bands are isolated by same shape/cell/label arguments as the upward box. Thus proper marked class, all non-P marks protected, fixed-P recut to remote P-Z and P-y gaps valid; the marked gap-color identity transfers parity to P-M.

## Conclusion and limits

Writing degrees modulo two, the complete BEFORE-Z high-face odd row equals the sum of:
* the FREE genuine narrow-right n=q=(0,a,b) class, M and Z in the two adjacent protected cells and R' in int D_Z (exterior);
* the AFTER-Z marked reverse-order class just described.

At least one is odd (exactly one modulo two). Both alternatives allow global release with collapse only through whole configuration, and the free one collapses only at S by the fixed adjacent cells and pocket. This is a new unweighted free projection or a genuine different-order marked class. No claim that a reverse-order square triangle has been produced: its reverse actual triangles may have aspect t>1. Nor does either branch force t=1. The argument is conditional on the favorable earlier degree class and square exclusion. Independently audited by audit_retarget, including the cleaner mouth identity and continuous exterior-side extension. No Lean verification and no unrestricted proof.