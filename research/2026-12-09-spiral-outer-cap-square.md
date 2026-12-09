# Two-arm spiral obstruction and exact outer-cap square

Status: paper-level proofs for an explicit model, with supporting Lean arithmetic certificates. The unrestricted Jordan square peg conjecture remains open.

## 1. Local two-arm model and scope

Fix N>=1, c=pi/3, and p>0. Let alpha(t)=exp((p+i)t), beta(t)=exp(pc)alpha(t), 0<=t<=2pi N. These finite arcs are injective and disjoint, since equality forces equal arguments modulo 2pi and then c to be an integer multiple of 2pi. They make N complete turns and may be traversed with opposite orientation. For fixed N and sufficiently small p, their union contains no square, as follows.

For a local lift of argument, F(z)=log|z|-p arg(z) lies in p(2pi Z+{0,c}). Thus its alternating sum T around four square vertices satisfies T/p in 2pi Z+{-2c,-c,0,c,2c}; this set has positive distance from pi.

Suppose p tends to zero along a sequence with squares z_j=m+i^j w, w nonzero. The radii of the spiral points are 1+O_N(p). The four squared radius equations imply |m||w|=O_N(p) and |m|^2+|w|^2=1+O_N(p). After subselection either |m|=O_N(p), |w| tends to 1, or |w|=O_N(p), |m| tends to 1.

In the large-square case, choose lifted arguments near arg(w)+j*pi/2. The alternating log-radius sum is O_N(p^2) by expansion around i^j w; the alternating angle sum is -pi+O_N(p). Hence T/p=pi+O_N(p), contradiction.

In the small-square case use a common local logarithm near m, and u=w/m. The alternating sum equals Re[(1+ip) log((1-u^2)/(1+u^2))]=O_N(p^2); the lattice forces T=0 exactly. Expansion implies |Re(u^2)|=O(p|u|^2+|u|^4). Writing u=x+iy gives min(|x-y|,|x+y|)=O(p|u|+|u|^3), since the product is |Re(u^2)| and the larger factor is at least |u|. At least one adjacent phase difference is consequently O(p|u|+|u|^2)=O_N(p^2). Every adjacent phase difference is an integer multiple of p*c; thus that difference vanishes. T=0 then forces the opposite adjacent phase difference to vanish as well.

After cyclic relabeling, the two equal-phase pairs can be represented by m(1 +/- h +/- ih), where h is complex, nonzero and tends to zero. Define L_+(h)=log((1+h+ih)/(1+h-ih)), L_-(h)=log((1-h+ih)/(1-h-ih)), using the local analytic logarithm. Put U=(L_++L_-)/(4i), V=(L_--L_+)/(4i). The equal-phase conditions imply (1+ip)U and (1+ip)V are real. Their convergent expansions give U=h+O(h^3), V=h^2+O(h^4). The ratio V/U extends analytically at zero, equals h+O(h^3), has real Taylor coefficients (both U,V are real for real h), and is locally one-to-one by the complex inverse function theorem. Since V/U is real, conjugation and local injectivity force h real. But then U is real nonzero and Im[(1+ip)U]=pU is nonzero, contradiction.

This proves the square-free two-arm assertion for each fixed N and all sufficiently small positive p. It is not a uniform-in-N threshold. Scaling by N^(-1/2), and choosing p_N<=N^(-3) within the threshold for that N, gives a collapse scale O(N^(-1/2)) and radial separation O(N^(-7/2)) for adjacent offset arms at the same angle. Closing one spiral by the radial segment between its endpoints gives a signed area tending to pi, since (1/(2N)) integral_0^(2pi N) exp(2p_N t) dt tends to pi. These are local model facts, not a proof of spectral realizability.

## 2. New result: closing the outer ends with a radial connector forces a square

More generally take 0<c<2pi, N>=1, and the same two arms. At the outer end rotate and scale so that the inner-arm endpoint is (1,0) and the outer-arm endpoint is (b,0), b=exp(cp). Include the genuine radial connector [1,b] x {0}. It does not meet the arms except at its endpoints, because earlier visits to the ray have radii at most b exp(-2pi p)<1. The inner radial connector is also disjoint from the arms except at its endpoints; including both connectors makes a simple closed curve.

**Theorem (explicit radial outer cap).** For each c in (0,2pi) and N>=1 and all sufficiently small p>0, the two arms together with the outer radial connector contain a nondegenerate exact square. The inner connector is not needed for the theorem.

Use coordinates (x,y) with y pointing in the backward angular direction near the outer endpoints. The arcs have local analytic graph forms x=f_a(y;p) for a=1,b, obtained from x=a exp(-p t) cos t, y=a exp(-p t) sin t, t near zero. The analytic inverse function theorem applies since dy/dt=a at zero. Uniformly near (p,y)=(0,0), for a near 1,
 f_a(y;p)=a-p y-y^2/(2a)+O(p^2 y^2+|p| |y|^3+y^4).
Indeed f_a(0;p)=a, f'_a(0;p)=-p, f''_a(0;p)=-(1+p^2)/a; at p=0 the graph is a circle so the third derivative vanishes. Taylor expansion with analytic coefficients yields the stated error.

Seek two vertices on the outer arm at heights y and y+d, one on the inner arm at height d, and one on the connector at height zero. Solve
 y = f_b(y;p)-f_b(y+d;p),
 d = f_b(y+d;p)-f_1(d;p).
At p=0, y=d=0 solves the equations. The Jacobian of the residuals (left minus right) with respect to (y,d) is the identity because f'_1(0;0)=0. The analytic implicit function theorem supplies exact functions y(p),d(p). Differentiating at zero gives y'(0)=0, d'(0)=c, hence d=cp+O(p^2) and y=O(p^2). Substitution yields
 y=p d+(2yd+d^2)/(2b)+O(p^4)
  =(c+c^2/2)p^2+O(p^3).
Thus both y,d are positive for sufficiently small positive p, and all the chosen graph contacts occur on the given finite arms, not their analytic extensions.

Let x=f_b(y;p). The four candidate vertices in cyclic square order are
 (x,y), (x-y,y+d), (x-y-d,d), (x-d,0).
The first two are genuine outer-arm contacts by the first graph equation. The third is the genuine inner-arm contact by the second equation. The two consecutive side vectors (-y,d), (-d,-y) are perpendicular and have the same positive length sqrt(y^2+d^2).

The crucial issue is the fourth vertex. Its radial coordinate k=x-d=f_1(d;p)+y must lie in [1,b]. The upper bound k<b holds for small p>0: f_b is decreasing locally for positive y (as is clear from the parametrization), and d>0. For the lower bound, expand:
 k-1 = -p d-d^2/2+y+O(p^4)
      = yd/b+(1/b-1)d^2/2+O(p^4)
      = [c(c+c^2/2)-c^3/2]p^3+O(p^4)
      = c^2 p^3+O(p^4)>0.
Hence the fourth vertex is strictly inside the actual connector. This completes the exact square construction. In the original physical scale, multiply all positions and the square side length by the outer inner-arm radius. The unscaled side length is cp+O(p^2); no macroscopic lower bound follows as p tends to zero.

The positive cubic margin matters: a first-order approximation would put the vertex on the endpoint and would not prove existence of an actual square on the connector.

## 3. Robust continuous connector theorem

In the normalized coordinates of Section 2, put kappa=c^2/(4(1+c)). Replace the radial segment by ANY continuous connector from (1,0) to (b,0) contained in the strip |y|<=kappa p^2. It need not be a graph, smooth, or close to a radial segment in the radial direction. Then for all sufficiently small positive p a nondegenerate square exists on the two arms and connector.

Proof: for outer-arm points at heights y and y+d, define
 L(p,y,d)=y+f_b(y+d;p)-f_b(y;p).
The fourth point has coordinates (f_b(y;p)-d,L), and the third has coordinates (f_b(y+d;p)-d,d+L). To ensure that the third lies on the inner arm, solve the exact equation
 d=f_b(y+d;p)-f_1(d+L(p,y,d);p)
 for d=D(p,y). The derivative of the residual in d at the origin is 1, so the analytic implicit function theorem applies. This shifted inner-arm height is essential when L is not zero. Put y=p^2 z for z in a compact interval around c+c^2/2. Uniformly there, D(p,p^2 z)=cp+O(p^2). Set L(p,y)=L(p,y,D(p,y)) and K(p,y)=f_b(y;p)-D(p,y). The candidate fourth point is (K,L); the third is exactly on the inner arm by the defining equation. The square side length is at least D>0.

Taylor expansion gives
 L(p,p^2 z)=p^2(z-c-c^2/2)+O(p^3),
 K-1= yD/b+(1/b-1)D^2/2-(p+D)L+O(p^4).
The second equation follows from K=f_1(D+L)+f_b(y)-f_b(y+D) and cancellation of pD. The derivative of L in y tends uniformly to 1 near (p,y)=(0,0). Therefore for every eta in [-kappa p^2,kappa p^2] there is a unique nearby y>0, continuously dependent on eta, such that L(p,y)=eta. Indeed take z in [c+c^2/2-c/2,c+c^2/2+c/2]; the endpoint L values strictly bracket the desired eta interval (kappa<c/4), and L is strictly increasing for small p. Substitution gives z=c+c^2/2+eta/p^2+O(p), hence
 K(p,y(eta))-1=p^3(c^2-eta/p^2)+O(p^4).
The coefficient lies between 3c^2/4 and 5c^2/4 because kappa<c^2/4. Consequently 1<K(p,y(eta))<b uniformly in the strip for small p, since b-1=cp+O(p^2). The outer-arm contacts have positive heights y and y+D, and the inner-arm height D+eta is positive; all are O(p) and lie within the actual finite arms.

Write the connector continuously as (X(t),Y(t)), t in [0,1]. The function X(t)-K(p,y(Y(t))) is negative at the first endpoint and positive at the second. The intermediate value theorem yields an exact fourth contact. This proves the robust continuous connector theorem without any graph condition on the connector itself.

This extension still requires the specified strip confinement and exact analytic arm charts. The width of the strip is quadratic in pitch in normalized coordinates; the radial crossing margin is cubic. There is no demonstrated mechanism to extract these hypotheses on an arbitrary fixed Jordan curve from high winding alone.

## 4. What this does and does not establish

This resolves the connecting-arc question for the precise radial-cap model above, with no assumption of approximate contacts being exact. It does not resolve arbitrary winding reversals. A general connecting arc need not coincide with a radial segment or even admit an appropriate graph chart; the implicit function theorem used here relies on analytic spiral models and the actual radial cap. Section 3 does allow arbitrary continuous caps confined to a quadratic-width strip. Replacing the cap or the arms by a uniformly close curve at arbitrary error scales is not justified. Nor does a square on one smooth approximant give a nondegenerate square on the limiting curve without a separate size bound. The preceding high-winding and spectral selection discussion is conditional and is not formalized here.

The next legitimate target is a fixed-curve theorem forcing a genuine connector/contact configuration (or a topological degree analogue) with adequate scale and error control. This has not been established. The Lean module verifies the phase-lattice separation, square-coordinate equations, and cubic coefficient/margin arithmetic. It does not verify the analytic inverse/implicit-function arguments or the general Jordan topology.
