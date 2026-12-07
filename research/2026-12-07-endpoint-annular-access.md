# Endpoint-charge scale selection and annular access audit

Status: conditional paper-level topology and analysis, with scalar Lean
certificates only. Builds on PR165 (integrated winding criterion), PR171
(endpoint charges) and PR174 (genuine radial wall). No general proof.

## 1. Audit and conventions

Assume the earlier PR165 integrated-winding transfer and PR171 pocket
decomposition and endpoint localization. A positive-area Jordan boundary
already inscribes a square by L1 translation continuity. Work with a
planar-null boundary. For shrinking genuine parameter intervals I from a
to b, let C=[a,b], ell=|C|, D the maximum (supremal) diameter of rooted
crosscut pockets. Both ell,D tend to zero. Use a distant basepoint and
the two fixed domain references as in PR171.

Write s_k=D/2^(k+1) and group pocket diameters into half-open dyadic
bands [s_k,2s_k], assigning each boundary scale just once. Let W_k
be the signed winding contribution and E_k the union of maximal scale
pockets. PR171 gives |E_k|<=4s_k ell+4pi s_k^2 and |W_k|<=5 off the
two disks B(a,2s_k), B(b,2s_k). With M_k=ess sup (|W_k|-5)_+,
  integral |W_k| <= 5|E_k|+8pi s_k^2 M_k.
If Gamma is square-free, PR165 gives shrinking I with
integral |wind(I-C)|>=c>0. Summing yields for sufficiently small I
  sum_k s_k^2 M_k >= c/(16pi).
Since sum_k s_k=D, some k has M_k>=c/(32pi D s_k).
This does NOT assert s_k is comparable to D. An infinite essential
supremum is handled by choosing any sufficiently large finite
multiplicity; at each q off C and Gamma only finitely many rooted
crosscuts separate it from the reference.

## 2. Signed endpoint-charge telescoping

Fix a finite nested chain of one scale, containing a point z, with
signed contributions sigma_j in {+1,-1}, W=sum sigma_j.
Use the chord orientation a->b, so the closing edge is b->a.
A positive winding jump enters the pocket across the chord from its
north side to its south side in coordinates a=0,b=ell. Between
consecutive separating crosscuts a connector avoiding C starts on
side sigma_j and ends on side -sigma_(j+1). This uses the
crosscut simplification from PR171. The argument of (x-a)/(x-b)
approaches sigma_j*pi at the start and -sigma_(j+1)*pi at the end.
Consequently the individual integer turns about a,b satisfy
  m_(a,j)-m_(b,j)=-(sigma_j+sigma_(j+1))/2.
Sum over j:
  sum (m_(a,j)-m_(b,j))=-W+(sigma_1+sigma_h)/2.
Exclude the at most four strips meeting a or b in PR171. Each
omitted sign-pair summand has magnitude <=1. The remaining at most
five consecutive runs have combined signed difference of magnitude
>=|W|-5. One run has difference magnitude >=(|W|-5)/5.
Adjacent caps sharing an endpoint away from a,b have equal lifts
at the shared point, hence both turns zero; such degeneracies
can remain in the run.

On each retained strip avoiding a,b, the continuous argument lifts
on its closed Jordan disk (including the degenerate one-sided
case) identify connector increments with increments of both genuine
difference arcs when oriented from outer to inner cap. Thus on the
selected run the two side arcs are genuinely distinct, disjoint
parameter intervals (except possible zero-length pieces), and
oriented along Gamma have opposite angular advances of magnitude
at least pi(|W|-5)/5 about at least one endpoint q in {a,b}.
A charged descendant strip has q in the convex hull of its outer
pocket (PR171); the outermost pocket of the run contains it and
has diameter <=2s. Both entire side arcs lie in B(q,2s).
This produces actual disjoint strands rather than merely
Hausdorff-close nested boundaries, which can share a long inner arc.

## 3. Positive inner radius for one entire side

Let [ao,bo] contain [ai,bi] be the outer and inner genuine
parameter intervals of the run, using the parameter circle cut at
the distant basepoint. Side arcs U=[ao,ai], V=[bi,bo] avoid q.
The inner genuine arc has diameter >=s because its closing chord
lies in its convex hull. If q precedes [ao,bo], select V; if it
follows [ao,bo], select U. For each point x of the selected side,
one of the two connecting boundary arcs q-to-x contains the
entire inner arc, and the other contains the distant basepoint.
Both have diameter >=s for sufficiently small pockets.

If q is on [ai,bi], at least one piece split at q has diameter
>=s/2 (diameter of the union is at most the sum of the diameters).
Select the adjoining side arc. One connecting arc contains that
piece and the other the distant basepoint. The excluded strips
ensure q is not on U or V. Hence in all cases one entire genuine
side S has
  delta_Gamma(s/2) <= |x-q| <= 2s,
  |Delta arg S| >= pi(|W|-5)/5.
No uniform bound on the ratio 2s/delta(s/2) is asserted.

## 4. Annular access and translated walls

For q on Gamma, 0<rho<R, define A_Gamma(q;rho,R) as the infimum
of angular oscillations of continuous paths avoiding Gamma and
properly crossing the closed annulus from rho to R, in either
complementary domain. A path can be extracted from an accessible
Jordan-domain approach to q extended outside B(q,R) when R is
sufficiently small; take first outer and last inner hits. It
has finite lifted oscillation on the compact positive-radius
crossing. No bound for an entire approach to q is needed.

Lift to the strip R x [rho,R]. A wall with angular oscillation K
has all its translates by 2pi times integers. If an angular
strand starts and ends at angles differing by more than K+4pi,
some wall translate has its full angular range strictly between
those endpoint angles. The rectangle crossing theorem then
forces intersection; it suffices to truncate the wall at the
strand's radial bounds if necessary, or use the entire strip.
This is impossible for complementary access versus Gamma.
Therefore
  |Delta arg S| <= A_Gamma(q;rho,R)+4pi
for the above strand, rho=delta_Gamma(s/2), R=3s. Infimum need
not be attained. If rho=R or rho>R there is no such nontrivial
strand; for the selected run rho<=2s.

For a genuine subarc W of a single confined injective strand,
crossing from A to B in [L,U], with angular oscillation K,
extend radially at its endpoints to L,U. The translated genuine
wall cannot intersect the strand on a nonzero deck translate
by injectivity. All required meetings occur on the two straight
extensions. Counting distinct lifted levels gives
  Theta <= K+2pi(2+C_-(alpha,A)+C_+(beta,B)),
where C_-,C_+ count distinct levels with at least one hit on the
specified side of the radial cutoff. Here Theta is the difference
between extreme angular levels of the confined strand and alpha,
beta are wall endpoint angles; choose the strand between its
angular extrema, reversing orientation if needed. The integer
count uses strict bracketing and excludes the zero translate.
The endpoints of a zero-length extension are genuine and cannot
be hit by a nonzero translate. For a sufficiently small confined
arc with distant complementary basepoint, projected hits on each
extension from distinct translates have both connecting boundary
arcs of diameter >=L, by an opposite-ray visit and the distant
basepoint. Linear packing gives
  Theta <= K+2pi(4+((A-L)+(U-B))/delta_Gamma(L)).
This does not require narrow angular walls. It gives radial
concentration under near saturation, not a proof of saturation.

## 5. NEW: dyadic annular-access criterion

The scale-by-scale inequality is stronger than the one selected
scale argument. For any chain at scale s with |W|>5, Sections 2-4
give
  |W|-5 <= (5/pi)(A_Gamma(q;delta_Gamma(s/2),3s)+4pi)
for one of the chord endpoints. Define the uniform bound
  F(s)=sup_(q in Gamma) A_Gamma(q;delta_Gamma(s/2),3s)
when delta(s/2)<3s, and 0 otherwise. A scale with delta(s/2)>=3s
cannot contain a run as above. Hence
  integral |W_s| <= 5|E_s|+C s^2 (1+F(s)).
This yields uniform vanishing integrated winding if
  sup_(0<D<=d) sum_(k>=0) (D/2^(k+1))^2 F(D/2^(k+1)) ->0
as d->0, with the supremum over real starting scales (or use a
fixed dyadic scale partition anchored at unit scale). By PR165
this suffices for an exact square. For example F(s)<=C s^(-p)
with p<2 suffices. The critical logarithmic improvement
F(s)<=C/[s^2 log(1/s)^(1+epsilon)] also suffices, by comparison
of the geometric-scale sum with a convergent p-series tail.

In particular assume uniform logarithmic annular access control
  A_Gamma(q;rho,R) <= C(1+log(R/rho))
and delta_Gamma(r)>=c exp(-C'/r^p) for some 0<p<2.
Then F(s)<=C''(1+s^(-p)) at small scales, proving the sufficient
criterion. At p=2 a logarithmic Dini gain in log(1/delta) suffices.
No universal estimate of this kind follows from Jordan topology:
rapid double spirals can force large access winding, and the
global bottleneck minimum can be very small for unrelated reasons.

## 6. Limitations

The original Poisson transfer and endpoint-charge topology are
paper-level prerequisites, not machine-formalized here. The new
Lean file certifies only elementary algebraic implications.
The scale selection, signed charge extraction and annular wall
arguments do not show that arbitrary access costs are small, nor
that large costs force a rank-stable exact square. Dense or
Hausdorff-close nested boundaries cannot be treated as independent
contacts, and angular occupancy records are not automatically
genuine confined subarcs. No unrestricted proof is claimed.
