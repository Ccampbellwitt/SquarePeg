# Two actual obstructions in the primed fixed-support kite chart

Conditional countergerms to LOCAL elimination steps, not square-free global curves. The chart has fixed uniquely exposed support Y=P, a retained marked M remote from P, positive order X,Y,Z,M, and
    X=P+t(1+i kappa)(M-P), Z=P+t(1-i kappa)(M-P).
The genuine primed target labels are n=(-a,0,a), a'=-a,b'=a,p'=r'=0, alpha'=a,beta'=-a for a nonzero integer a. No prediction labels are carried through shape change. These examples preserve all these labels. They do not contradict any global all-square-exclusion assumption by themselves.

## 1. A nonzero local partial-cluster boundary charge

Take P=(-1,0), initial convex diamond in positive order P,(-1/2,-k/2),(0,0),(-1/2,k/2), where k>0 (e.g. k=1/2). The local cap near M0=(0,0) is parametrized M(m)=(-|m|,km), m increasing. With M=M0, for every sufficiently small kappa>0 choose t=k/(k+kappa). Then
    X=(-s,ks), Z=(-s,-ks), s=kappa/(k+kappa).
These are exact genuine local contacts, and X,Z,M coalesce with t->1,kappa->0 while P stays remote.

To obtain the exact nonzero primed labels, apply an integral annular Dehn twist supported in a fixed small annulus around M0, identity inside its inner disk and outside its outer disk. Both disks are strictly in x>-1; take outer radius <1/2. P remains uniquely exposed. Every sufficiently small local cap mark and both acute marks are fixed. The two positive leg arcs P->Z and X->P traverse the annulus once in opposite radial directions. The twist shifts their chord-closed loop windings at any query inside the inner disk by opposite integers (-a,+a), choosing its sign accordingly. This follows by comparing the twisted and original arcs: their difference is one full signed a-turn around the inner disk, with closing chord unchanged; the query lies inside that disk. Thus n_X=beta'=-a, n_Z=alpha'=a. n_Y=0 since P is supporting; p'=r'=0 since the small arcs Z->M,M->X and their chords lie in the inner disk away P. Genuine subtriangle winding-sum identities give a'=-a,b'=a. These labels hold uniformly for all small actual roots.

This is also a transverse partial-cluster charge, not just a sequence of contacts. For fixed sufficiently small positive kappa<1/k, put d=1-|m|, D=(d,km). Use the signed line residuals for the local upper and lower arms:
    f_X=y_X+k x_X = -k+t[(kappa+k)d+km(1-k kappa)],
    f_Z=y_Z-k x_Z =  k+t[-(kappa+k)d+km(1-k kappa)].
Then
    f_X+f_Z = 2t k m(1-k kappa),
    f_X-f_Z = -2k+2t(kappa+k)d.
For positive t their unique simultaneous root is m=0,t=k/(k+kappa), on the strict local arms. In a small isolating rectangle the transformed rows (sum,difference) have degree +1 in (m,t): the first row is positive factor times m and the second strictly increasing in t, and local excision or triangular homotopy gives the product degree. The fixed row transform has determinant -2, so the original pair degree is -1. If both residuals are outward-oriented use f_X,-f_Z, giving +1. The twist does not change these local equations. This gives a nonzero genuine local low-kappa boundary charge of the exact target class. Its charge need not vanish individually.

The beyond-M0 ray from P points along positive horizontal direction, x>0 past M0. Both leg arcs have nonzero positive-ray winding about M0 and therefore ray hits on the remote annular portions. All such hits are outside a fixed inner disk, because the local arms lie x<0. Consequently the nearer of the two companion ray marks also stays remote from the collapsing cluster. The proper-nearer argument at TOTAL collapse does not control this PARTIAL collapse with P remote.

## 2. Compact genuine kite loop winding around square coefficient target

Here P=0. Use polar strip coordinates (theta,h) with |theta|<pi/2, physical point exp(h+i theta). The strict halfplane makes this a smooth bijective coordinate map, so a simple proper arc in the strip with both ends h->-infinity closes to a Jordan curve through P. Choose R=1/100, h0=0, H=log(sqrt(2)), and
    A(h)=h^2, B(h)=pi/4+h.
Take the three local arcs
    Z(h)=(A(h)-B(h),h),   -3R<=h<=3R,
    X(h)=(A(h)+B(h),h),   -3R<=h<=3R,
    M(m)=(R^2-m^2,H+m),   -2R<=m<=2R.
Make a simple proper polar arc as follows, in positive physical orientation:
- Enter from P along constant theta_Z(-3R), increasing h to Z's lower endpoint; traverse Z in increasing h.
- Connect Z's upper endpoint by a straight strip segment to M(-2R); traverse M in increasing m.
- Connect M(2R) by a straight strip segment to X's upper endpoint; traverse X in decreasing h.
- Leave X's lower endpoint toward P along constant theta_X(-3R), decreasing h.

The three local graphs are in disjoint boxes. The first connector has h below M's lower endpoint and theta left of the middle graph; the second connector, at h in M's height range, has theta strictly greater than the M graph except at its upper endpoint (its angular slope magnitude exceeds 2, while M's derivative magnitude is <=4R). Where their heights overlap below the middle graph, the connectors are angularly separated. Each connector has h>=3R, so meets the Z/X graphs only at the respective upper endpoint. The radial ends have h<=-3R. These inequalities give a simple arc; its orientation in (theta,h) is clockwise, which becomes positive under exp(h+i theta), whose Jacobian reverses the (theta,h) order. Every physical point other than P has x>0; P uniquely exposes along the negative horizontal normal.

For these fixed local arcs, an actual symmetric kite about PM requires equal endpoint log radii h_X=h_Z=h and angular midpoint theta_M=A(h). Both local conditions are exact; hence the complete local actual root locus is
    m^2+h^2=R^2,
    phi=B(h), delta=h-H-m,
where phi=arctan kappa is the coefficient argument and delta=log |t(1+i kappa)|. Conversely each point of this circle gives a genuine positive kite with all four distinct marks in order X,P,Z,M. In coefficient polar coordinates (phi,delta) the locus is an invertible affine image of the circle surrounding (pi/4,-H) with winding +/-1. The diffeomorphism (phi,delta)->(t,v)=(exp(delta)cos(phi),exp(delta)sin(phi)) maps it to a loop of winding magnitude 1 about (.5,.5), the square coefficient point (t,kappa)=(.5,1). In a small isolator, simultaneous hit equations reduce to the circle equation and the phi graph, so this is a compact isolated actual regular loop (the circle gradient is nonzero). It is not a collection of disconnected pointwise labels.

There is NO square with P and M in this local M arc. Such a square would predict acute log radii h=m and angular offsets +/-pi/4; these predicted points have |h|<=2R, hence only the local X/Z graphs can contain them (all connectors have h>=3R and radial ends h<=-3R). Both hits would force B(h)=pi/4, hence h=0,m=0, but theta_M(0)=R^2 differs from A(0)=0.

The base leg loops have zero winding at the other acute mark and at M: each prefix P->Z and tail X->P stays in its separated angular sector, and their return radial chords also stay there. The loops at P avoid that support in its strict halfplane, giving n_Y=p'=r'=0. The genuine sublabels are therefore initially all zero.

To give exactly the nonzero primed labels, choose nested closed convex topological disks D0 inside D1, both strictly in physical x>0, containing all three local arcs, all connectors, and the entire local predicted-square neighborhoods in the interior of D0. These exist by the positive x floor of this compact set. The radial prefix and tail then traverse the annulus once in opposite directions, since each disk is convex and contains their inner endpoint but not P. Perform an a-turn annular Dehn twist as in section 1, identity on D0 and outside D1. All actual local kites and predicted-corner exclusions are unchanged, since the entire annulus is outside D0. The changed leg windings at queries inside D0 are beta'=n_X=-a and alpha'=n_Z=+a with suitable twist sign. Local middle arcs fixed give p'=r'=0; a'=-a,b'=a follow. P remains uniquely exposed. Thus the compact loop with nonzero coefficient winding exists in a single genuine Jordan curve with the exact desired true labels, no square at the chosen support for any M in its loop's entire parameter neighborhood.

## 3. Scope

The first example disproves a purely local exclusion of the primed partial cluster, including an assertion that its local degree vanishes or that the nearer negative-ray companion must collapse there. The second disproves purely local/separable-coefficient loop-winding exclusion using the exact true labels and unique exposure, even if the chosen support has no target square for every M in the local continuation. These curves may have squares elsewhere; neither is a square-free global counterexample. A proof would still need global square-exclusion restrictions on the sum/linking of the actual admitted charge components, not pointwise labels or separability of the two residual rows alone. All results are paper geometry; no Lean verification asserted.
