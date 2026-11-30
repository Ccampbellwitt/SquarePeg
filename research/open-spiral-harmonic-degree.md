# Open-spiral harmonic sign-change certificate

## Paper theorem

Let 0<delta<=1/32. Let rho be a continuous positive radial function on the real angular interval [a-1/4,b+3pi/2+1/4], a<b, with |rho-1|<=delta. Write gamma(theta)=rho(theta)(cos theta,sin theta); no periodic extension is assumed. Let omega(u) be its modulus of continuity on that interval, and define the alternating sample
 B(theta)=(rho(theta)-rho(theta+pi/2)+rho(theta+pi)-rho(theta+3pi/2))/4.
Suppose B(a)>3delta²+omega(3delta) and B(b)<-3delta²-omega(3delta), or the reverse pair of inequalities. Then the actual open arc contains a square of diameter at least 7/4 in these normalized units. No artificial radial closing segment is used.

## Proof

As in the annular degree theorem, set h=1/8 and use the cube of parameters (s,x,y) in [-h,h]^3. For theta in [a,b], put t=1+s, C=x*u(theta)+y*J*u(theta), and P_j=C+t*u(theta+j*pi/2), j=0,1,2,3. The radial projection p_j of P_j in its corresponding reference direction is at least 1-2h=3/4, and its perpendicular projection q_j has absolute value at most h. Thus its true angular lift alpha_j=theta+j*pi/2+atan(q_j/p_j) is continuous and differs from theta+j*pi/2 by at most 1/6<1/4. In particular all four lifts belong to the actual angular domain of rho. Set F_j=|P_j|-rho(alpha_j). Its zero is exactly membership of P_j in the specified open radial arc.

Write m=max(|s|,|x|,|y|). Then the radial linearization error is nonnegative and at most m²/[2(1-2m)]. On the full cube this is at most 1/96. Form the three harmonics G=(mean F,(F0-F2)/2,(F1-F3)/2) and the alternating harmonic H=(F0-F1+F2-F3)/4. The four equations G=0,H=0 are equivalent to all F_j=0. As in the annular proof, G differs from (s,x,y) in infinity norm by at most delta+1/96<=1/24<h. In particular G has mod-2 degree one on the cube interior at every theta, and no boundary zeros.

At any zero of G, the same estimate with the actual m gives
 m <= delta + m²/[2(1-2m)].
Since m<=1/8, the second term is <=m/12, hence m<=12delta/11<=2delta. Consequently the angular lift errors are at most m/(1-2m)<=3delta, and the radial linearization errors at most m²/[2(1-2m)]<=3delta². In the alternating sum the linear terms s+C dot u_j cancel identically. It follows that at every zero of G,
 |H+B(theta)| <= 3delta²+omega(3delta).
Therefore all zeros of G at a have one strict sign of H, and all at b have the opposite sign.

Assume for contradiction that G,H never vanish simultaneously. The partial mod-2 degree of G on the strict-positive-H region is then locally constant in theta: choose relatively compact neighborhoods of the positive and negative zero sets at a fixed theta; compactness, continuity and absence of boundary zeros keep the zero sets inside those neighborhoods for nearby theta, and ordinary homotopy invariance applies. This is the same varying-domain excision argument as in the preceding annular theorem. But the positive partial degree must be zero at one endpoint and one at the other, contradiction. Thus some square parameter satisfies all four equations. Its diameter is 2(1+s)>=7/4, and the four angular lifts certify membership on the actual open arc.

## Explicit nonperiodic spiral example

Take delta=1/64, a=0, b=pi/2, and on [-1/4,2pi+1/4] define
 rho(theta)=1+(delta/2) cos(2 theta)+(delta/(8pi))(theta-pi).
The affine drift is nonzero, so points whose angles differ by a nonzero multiple of 2pi have distinct radii; the arc is embedded. On this interval |rho-1|<delta. Its Lipschitz constant is at most delta+delta/(8pi)<2delta, hence omega(3delta)<=6delta². Direct evaluation gives B(theta)=(delta/2)cos(2theta)-delta/32. Therefore B(0)=15delta/32 and B(pi/2)=-17delta/32. Both magnitudes exceed 9delta² since delta=1/64. The theorem produces a square on this open spiral of diameter at least 7/4 without closing it. The example is illustrative; ordinary square existence on an open arc need not follow from a theorem about closed Jordan curves.

## Limitations and next step

This is a genuine sufficient condition for an open arc, not a universal high-winding theorem. A nearly circular monotone radial spiral with approximately affine radial drift can have alternating sample of constant sign. Thin corridors need not provide any radial graph, much less the sign-changing harmonic margin. A sign test on selected angles is stronger than small radial spread. Moreover, if the certificate is applied only on shrinking approximants rather than on the original arc, its relative diameter bound still allows absolute collapse. The next task is to obtain a sign-changing balance or an alternative seam-transport degree mechanism directly from winding concentration without assuming a radial graph.

The Lean additions to ArcDistortion.lean formalize the bootstrap, angular/radial numerical bounds, and strict sign inequalities. Polar geometry, the partial-degree argument, and the explicit spiral application remain paper-level. No claim of novelty relative to the full literature or solution of the general Square Peg Conjecture is made.
