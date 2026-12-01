# Conformal semicircle energy localizes signed action to near-returns

## 1. Scope and notation

Use the centered boundary conjugate formula of PR117 and the canonical action decomposition of PR114. Let F be either the interior disk Riemann map or the exterior meromorphic disk chart, continuous and injective on a closed collar near the unit circle. Put f(t)=F(exp(it)). For 0<u<delta<pi/4 define
 d_t(u)=max(|f(t-u)-f(t)|, |f(t+u)-f(t)|),
 q_t(u)=|f(t-u)-f(t+u)|,
 D_t(u)=|f(t-u)-f(t)|²-|f(t+u)-f(t)|².
The reverse triangle inequality gives |D_t(u)|<=2*d_t(u)*q_t(u).

The following estimates are paper-level and hold without assumptions on the conformal welding. The application to square existence is conditional on the earlier paper-level reductions and Asano–Ike's Liouville regularity theorem. No literature priority is claimed.

## 2. A uniform connecting-chord energy estimate

For each boundary angle t use the Cayley chart
 phi_t(z)=exp(it)*(1+i*z)/(1-i*z).
It maps the upper half plane to the disk, with phi_t(0)=exp(it), and phi_t(±x)=exp(i*(t±2 atan x)) for real x>=0. Put G_t=F composed with phi_t, and let X=tan(delta/2). For sufficiently small fixed delta the image of the closed upper half disk |z|<=X lies in the physical collar where F is continuous; for the exterior chart it avoids the pole. G_t is holomorphic and injective in the open half disk, continuous on its closure.

For almost every x in (0,X), integrate along the upper semicircle from x to -x. Cauchy–Schwarz gives
 |G_t(-x)-G_t(x)|² <= pi*x²*integral_0^pi |G_t'(x exp(i v))|² dv.
To justify the endpoints, first take a truncated angular interval in (0,pi), then let its endpoints tend to 0 and pi using continuity and the finite angular energy for almost every x (Fubini). Divide by x and integrate in x. Injectivity and the planar area change of variables give
 integral_0^X |G_t(-x)-G_t(x)|² dx/x
     <= pi*Area(G_t({Im z>0, |z|<X})).
Under u=2 atan x, one has du/u<=dx/x since atan x>=x/(1+x²). Hence
 integral_0^delta q_t(u)² du/u <= pi*E_t(delta),                (1)
where E_t(delta) is the area of that physical conformal half-disk image.

This area tends to zero uniformly in t. Indeed |phi_t(z)-exp(it)|<=2|z| for Im z>=0, since |1-i*z|>=1 there. All points of the half-disk image lie within the closed-collar modulus of continuity omega(2X) of f(t), so E_t(delta)<=pi*omega(2X)². Equivalently, their energy is bounded by the energy in the global conformal collar of depth 2X, which also tends to zero. Define E(delta)=sup_t E_t(delta)>0 for delta>0 small. It is finite and tends to zero. No smoothness of the boundary is assumed.

## 3. Concentration must be supported on relative near-returns

Use the conjugate Poisson kernel Q_r(u) of PR117, positive on (0,pi) and bounded by 2/u. For any k>0 let
 N_t(delta,k)={0<u<delta : q_t(u)<k*d_t(u)}.
On its complement the elementary product estimate gives
 |D_t(u)|<=2*q_t(u)²/k.
Consequently (1) yields the uniform bound
 (1/(2pi))*integral_((0,delta) minus N_t) Q_r(u)*|D_t(u)| du
     <= 2*E_t(delta)/k <= 2*E(delta)/k.                         (2)
The bound holds for every 0<r<1, independently of radial depth.

Suppose signed concentration of magnitude c>0 occurs along a shrinking canonical level arc sequence. PR117 extracts a sequence of evaluation angles t_n and shrinking angular localization radii delta_n for which
 |(1/(2pi))*integral_0^delta_n Q_(r_n)(u)*D_(t_n)(u) du| >= c,
after reducing the fixed c if necessary. Take k_n=sqrt(E(delta_n)), so k_n->0 and the complementary contribution in (2) tends to zero. For all sufficiently large n the absolute value of the signed integral over N_(t_n)(delta_n,k_n) is >=c/2. Thus the concentration cannot be supported solely by scales with two opposite boundary endpoints separated by a fixed positive fraction of their distance to the pivot. It must come from relative near-returns, and in fact the signed near-return contribution is nonvanishing after the complementary absolute contribution has vanished.

In particular for each sufficiently large n there exists u_n in (0,delta_n) with
 |f(t_n-u_n)-f(t_n+u_n)| < k_n*max(|f(t_n-u_n)-f(t_n)|,|f(t_n+u_n)-f(t_n)|).
The denominator is positive by injectivity, and the ratio tends to zero. Both endpoints and their intervening pivot converge to the same physical boundary point along the original concentration subsequence. The smaller-diameter subarc joining the two endpoints is eventually the local arc through the pivot: its diameter tends to zero by uniform continuity, whereas the complementary arc contains two fixed distinct parameter points away from the limiting angle for all large n. The ratio of its diameter to its endpoint chord therefore tends to infinity. This is a geometric necessary condition at the concentration point, not merely a statement about angular depths. It does not say the near-return region contains a square.

One local sufficient criterion follows directly: if on an angular neighborhood of t0 there exist k,delta0>0 such that q_t(u)>=k*d_t(u) for every t there and 0<u<delta0, then the absolute weighted imbalance tail integral is bounded by 2*pi*E(delta)/k. It tends uniformly to zero, so PR117 gives action-goodness. Bounded turning of a fixed local arc is one way to supply the relative chord inequality, but the stated criterion only tests opposite offsets in the conformal parameter. We do not claim novelty relative to existing bounded-turning square results.

## 4. A strengthened angular-depth lower bound

Put d_n=max_(0<u<=delta_n) d_(t_n)(u), using the compact interval [0,delta_n] with d_t(0)=0, so d_n>0 and d_n->0. Let E_n=E_(t_n)(delta_n), the actual local half-disk image area; it is positive and tends to zero. Apply Cauchy–Schwarz with positive weight Q_(r_n):
 c <= (1/(2pi))*integral Q |D|
   <= d_n/pi * sqrt((integral Q*q²)*(integral Q))
   <= d_n/pi * sqrt(2*pi*E_n*log(1+delta_n²/h_n²)),
where h_n=1-r_n, the first integral bound follows from (1), and the second is the exact kernel integral estimate of PR117. Thus
 log(1+delta_n²/h_n²) >= pi*c²/(2*d_n²*E_n).                   (3)
Together with PR117 this gives a stronger necessary logarithmic span for large n since E_n->0. For all sufficiently large n,
 h_n/delta_n <= sqrt(2)*exp(-pi*c²/(4*d_n²*E_n)).
This compares conformal angular depth to a chosen localization scale and actual conformal image area, not Euclidean collar thickness. It is not a contradiction with finite total energy: no universal lower bound on h_n/delta_n has been established. Nor does the estimate furnish a uniform physical noncollapse bound.

## 5. Two-sided consequences and remaining gap

By PR111, for any prescribed pair of canonical depths of a hypothetical square-free Jordan curve there is a synchronized subsequence of concentration near one physical boundary point. Apply Sections 2–4 independently in each conformal coordinate. Then on both sides there are triples of actual boundary points converging to that common point, with endpoint separation negligible compared to the intervening excursion, and the energy-weighted angular-depth constraint holds on both sides. The triples need not coincide, overlap in a useful order, or have comparable physical scales. There is no established transfer of this relative near-return geometry to four exact square contacts.

The useful new localization is that the signed action at small scale comes predominantly from relative near-return offsets, not general large arc length or arbitrary opposite chord imbalance. A possible next goal is to exploit the fact that the two complementary domains approach the same near-return configuration, or to establish a square from a sufficiently rich nested family of such triples. Mere failure of bounded turning is not enough; many Jordan curves have near-returns and already contain squares. No general Square Peg proof is claimed.

Lean additions in LocalCutoff.lean formalize the squared-chord product estimate, the nonreturn inequality, and the energy-weighted logarithmic-span rearrangement. The semicircle energy estimate, conformal area identity, weighted integrals, limiting extraction and applications of previous results remain paper-level and require independent review.
