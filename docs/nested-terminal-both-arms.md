# Late terminal-record relocation and one curve with BOTH record arms

Extends [exact local early template](local-terminal-record-shallow-angle.md) and [nested single-curve proof](nested-terminal-shallow-angle.md). This is a pointwise obstruction example, not a square-free curve or actual odd degree continuation.

## Exact late-template change

Keep all coordinates, h/e/U family, A,S,B,D, original marks, ret, inner, miter, p1 of the early certificate. Make only two alterations:
1. Replace the first vertex P=(0,0) of E by P0=(0,-1/1000), changing the true C prefix A->P->(1000,-300) to A->P0->(1000,-300). Compute DX from this modified E.
2. Replace p2=[E2,(100,1/200),M[1],M[0],M[-1],M[-2],B] by p2=[E2,P,M[1],M[0],M[-1],M[-2],B]. IMPORTANT compute O and its miter M exactly as in the early certificate, with old P=(0,0), not P0.

P is now an actual point of D, after Z and before B. The marked cyclic order P, both Xs, W,T,Y,Z is unchanged (with Xo before Xi). True geometry is unchanged. All S-incident tips, depth bounds and support vertices stay the same. To reproduce exact checks, use early certificate build(N) with this patch:
```python
# immediately after constructing E:
E[0]=(0,F(-1,1000))
DX=[A]+E+ret  # or keep its original construction after this patch
# O=[A,P,Xi]+ret+[B,D] remains UNCHANGED
# replace p2 definition:
p2=[E2,P,M[1],M[0],M[-1],M[-2],B]
# replace early-tail record assertion by:
assert G.index(S)<G.index(P)<G.index(B)
for Q in G[G.index(S):G.index(P)]:
    assert sum((Q[j]-S[j])**2 for j in (0,1))<100000000
assert wind(DX,P)==0
```
Keep other checks, including both Xs' full labels and winding at R. Exact homogeneous BigInt checks performed independently for N=20,100,1000000 all pass: 69-vertex simple polygon, support vertices [0,28,67,68], unique farthest P from S on S->P prefix (34 preceding vertices strict), both exact old label dictionaries k=1,a=-1,b=1,p=1,r=-1,alpha=beta=u=v=nY=0, qP=0,qY=-1,qZ=1,wU=1. DX wind at [R,T,Y,Z,U,P] is [-1,0,0,0,0,0], entire curve wind at R is zero. Exact circle relation U retained. The modified local curve remains positive by its outer hull edges.

## Continuum and virtual state

The two changed C edges A-P0 and P0-(1000,-300) are fixed. The changed final D path E2->P->M[1] is fixed. Subsequent variations are exactly the original moving notch, in rectangle [500,1400] x [-50,0], and the lower bypass in y=-2e, x from 400 to 2000. The new fixed C edges miss this notch rectangle; P0-(1000,-300) has y<=-120 for x>=400. The new D portion E2->P->M[1] has x<=100, remote from the changing lower bypass (M[1].x=-.240625). The other fixed pieces are unchanged, and the lower horizontal portion stays strictly below the notch bottom -e and above the lower E boundary, disjoint from fixed later return below -115 at x>=400. Thus simplicity and hull inclusion persist for all 0<h<=1/20, using the exact sample and the same geometric strip argument as the early certificate. Each varying actual S->P prefix vertex has x in [400,2000], y>=-100, y<=0; the explicit strict record inequality 12000 x+16000 y>x^2+y^2 holds there. Fixed prefix vertices checked at the sample are unchanged. All true chord/observer windings are constant by continuity; both Xs and all other old marks remain distinct. In particular U's horizontal position strictly between x400 and x1000, y<0, prevents degeneracy even as h tends to zero.

Virtual alpha remains actual P->Xi followed by Xi->R through the old pocket. The pocket segment Xi->R is unchanged and avoids all D observers. Compare the new actual P->Xi with the old one at W and T (same endpoints). Their difference loop splits as
    P->M[1]->M[0]->M[-1]->M[-2]->B->D->A->P0->P,
    P0->(1000,-300)->P->P0.
The first lies in x<=0, the second below y=0, and neither winds about W or T, which are strictly on the positive x-axis away from their intersections with it. Thus open sweeps about W,T are unchanged, F(W)=pi and F(T)=2pi. The same collinear closure comparison gives virtual m_U=w_i(U)=1; both exact actual old-X winds equal 1. W occurs before T, U lies on the actual W->T arc. All desired SAME-BASE bilateral lower-half pointwise data hold at this genuine LATE terminal-record P.

## Alternating modules

Use the nested single-curve depth-splice proof verbatim with even i early templates and odd i late templates, h_i=1/(20+i). All templates have the same S,A,B and identical terminal rays and fixed miter, so eta=1/1000, lambda=1/100000000 remain valid. The two modifications on the late template are far from S, and all marked observers still lie in the same depth slab [4000,6000]. The inner and outer winding comparison halfplanes and global incoming pocket winding proof are unchanged. In an early module, P_i unique early record follows as before from strict own truncated C tail and all deeper C portions in tiny radius. In a late module, the full outgoing prefix S->P_i consists of all smaller modules followed by its own truncated D prefix to P_i; the latter has strict radial-record inequalities, all smaller pieces lie in radius lambda^{i+1}L<|P_i-S|. Thus P_i is a genuine unique late record on that prefix. All protected-cell assignments, exact virtual/actual paired windings, nonactual exterior predicted R_i, and positive geometry persist on every module of the single Jordan curve.

Consequently BOTH actual terminal record arms admit shrinking exact same-base paired configurations, all with k=1 and lower angle theta_i=2 arctan(h_i) tending to zero, in one fixed Jordan curve. The configurations are pointwise examples, not a continuous family or a verified odd carrier. The example does not impose global square exclusion and is not a counterexample to Toeplitz. Its sole conclusion is that these local bilateral terminal-record constraints, even with same-curve arbitrary-scale realizations and exact integer state, cannot suffice by themselves for a quantitative positive lower-angle bound or a forced local predicted contact.


Independent Euclid continuum audit PASS: homogeneous rational checks at N=20,21,100,10^6; 69 distinct vertices, no nonadjacent or adjacent overlap, all 34 preceding record vertices strict. Exact critical-orientation and y-order root/midpoint checks throughout e in (0,50] on simplified G/E/DX/O had 4510/144/824/420 checks, no intersections. All marker windings, virtual alpha and F(W) checked; outer path substitution for late P-to-X wraps stays in the observer-free half-plane. Finite alternating splice regression added (CI pending). The audit does not establish original odd connected selection.
