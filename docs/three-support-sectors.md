# Three supporting points, inherited cut sectors, and marked gap colors

**Conditional paper-level degree consequences under square exclusion.**
The statements below use the actual positive configuration root sets,
ordinary localized mod-two degree, and the compact clopen continuation
hypotheses of [arbitrary-all-gap](arbitrary-all-gap.md) and
[actual-gap-chart](actual-gap-chart.md). They do not assert the original
odd input is geometrically forced, nor give a square or its unrestricted
Lean verification.

## 1. Three-support obstruction for any directed pair

Let Gamma be a Jordan curve, with closed interior K. There are three
distinct supporting boundary points p0,p1,p2 (points admitting a closed
half-plane containing K with the point on its bounding line). Indeed,
diameter endpoints p0,p1 are supports: for x in Gamma,
|x-p1| <= |p0-p1| gives (x-p0) dot (p0-p1) <= 0, and similarly at
p1. The same half-planes contain K. A normal to their joining line has
some nonzero signed projection on Gamma, since Gamma is not collinear;
one of its extrema is a third support.

Any true observer with opposite-arc turn of absolute value > pi avoids
every support. At a support p, all nonzero directions from p along
Gamma remain in a closed semicircle. A continuous real argument on an
arc missing p then has range of width <= pi. Call any mark *protected*
if it avoids the same three fixed support parameters throughout the
selected root set. Protection can be geometric or imposed by an
already proved clopen inheritance; a merely local numerical turn
bound is not global protection.

Let U,V be two distinct marks of an actual selected configuration
space, and let h=(t_V-t_U mod 1), in (0,1), be their directed gap in
the chosen orientation g. Suppose the selected root set is relatively
clopen in the actual residual zero set and compact on every closed
positive h band. Include any additional roots/weights only when these
hypotheses hold for the resulting degree problem. In particular,
unproved root-order inequalities or a non-clopen marker truncation
cannot be imposed as weights. If both U,V are protected, partition by
their two open support cells (the three components of the parameter
circle minus the support parameters).

* In the same cell J of length L<1, their real lifts in J have one
  of two strict orders, itself clopen. If U<V then h<L; if V<U then
  h>1-L.
* In distinct cells J_U,J_V, small h can be approached only if J_V is
  the immediate successor of J_U. Large h can be approached only if
  J_U is the immediate successor of J_V. These cannot both occur
  with three nonempty cells. More explicitly, a nonadjacent
  forward path contains the entire intervening third cell's
  positive length, and a nonadjacent backward path gives a positive
  lower bound on 1-h.

Each sector thus misses a positive h row. The localized degree in
that sector is constant across every compact positive h band by
the clopen compactness and homotopy hypotheses. Hence it is zero on
every row. Sum the finitely many sectors. This conclusion holds for
signed degree in consistent oriented charts and for mod-two degree;
it does not require an angular deformation or cancellation of
different weights. A connected family with both marks protected
likewise cannot project over all of (0,1), since its sector is fixed.

For the directed triangle chart write its g-order as (U,T,V). In
matched-ends notation, each true turn has residue in {pi/4,pi/2}
plus 2*pi times its fixed n, and sum n=(sigma-1)/2. Thus n != 0
is a sufficient condition for wide, i.e. protected. In any odd
directed class at most one of U,V can be wide. In positive order
sigma=+1, if n_T=0, the restriction forces all n=0, since otherwise
the two endpoints have opposite nonzero entries. If n is nonzero
in positive order, precisely two marks are wide, one of them T.
Reverse order need not have two wide marks.

These are full-gap constraints, not impossibilities of local roots.

## 2. Selecting an original support cell before refinement

This step uses an angular deformation only for the UNWEIGHTED
original fixed full n class. It is separate from Section 1.

The directed ratio chart F=(T-U)/(V-U) has turn functions
G_U=1/F, G_T=F/(F-1), G_V=1-F at the prescribed square triangle
target c. The same argument works with the equivalent rational
functions of the matched-ends chart. On a fixed positive h row all
targets in a compact subset of C minus {0,1} exclude the two
missing-mark endpoints. The lifted turns are bounded on the
resulting compact parameter set.

If U is wide, deform G_U at constant argument to a radius different
from 1 if necessary, then rotate it sufficiently many turns in the
direction taking its lifted turn farther from zero. Its inverse
F-target stays in a compact subset of C minus {0,1}. Transport all
three target lifts as in matched-ends. The selected U lift remains
of absolute value > pi, so on every moving root U avoids the three
support parameters, as does its fixed support-cell selection. After
enough turns there is no root with the chosen lifts. Excision and
degree invariance therefore give zero total unweighted fixed-n
degree separately in every U cell. The same applies using the
fractional-linear function G_V when the protected old endpoint
is V. Without a protected initial endpoint one still has global
unweighted fixed-n cancellation, but no such support-cellwise
conclusion.

If the original inside degree is odd, choose a U cell J with odd
inside degree. Its outside degree is odd by total cancellation in
that same cell. At the actual target, refine each sign into a
fixed q-vector with odd mod-two degree. These refinements are
subsequent to the angular deformation; q and prediction sign need
not survive that deformation. With square exclusion and full
compact actual gap bands, the selected inside and outside classes
retain odd degree for every positive h.

## 3. Two complementary bits in the diagonal incidence construction

Use the moving opposite-arc scalar transfer on a common directed
gap h of the two remaining true marks. For this paragraph assume
the global directed scalar construction, including the verified
threshold and geometric arc choice, has signed total R-degree zero
on the circle and odd signed degree on the positive oriented
I-to-E arc for each selected original I/E pair. All roots
retain positive side, prediction clearance, and the stated
geometric arc membership on compact positive h bands. The fixed
original I,E classes each have odd mod-two degree.

A selected R foot u is distinct from every original I or E foot
because their square completions would otherwise coincide with
boundary fourth contact. Define w(u) modulo two as the joint
original I/E degree of those pairs whose positive oriented
I-to-E arc contains u. This is locally constant on the actual
R-root set, by compact clopen order isolation (or finite
disjoint interval isolators on a row). Product and projection
give odd R-degree on w=1; global zero total R degree gives
odd R-degree on w=0 as well.

Refine w=1 to an odd new full true n vector, in the fixed new
order. The threshold must here be EXACTLY the retained full n
condition on R's own observer coordinate, with the fixed arc/order
choice; an extra arbitrary threshold truncation not determined by
that coordinate invalidates the following cancellation. The
unweighted global degree of this full new order/vector is zero
by its own rational-function rotation. Thus w=0 is odd for the
SAME full new order/vector. Refine each bit's prediction sign
independently if desired. These conclusions do not permit
transporting w during angular deformation.

If the two original classes both lie in a single protected U
cell J from Section 2, choose their unique real lifts in J.
Let kappa be the mod-two joint degree of original pairs with
I-lift > E-lift, in the chosen orientation. It is constant
across all positive h bands since I,E cannot coincide. For an
R foot outside J (including the boundary of J), the positively
oriented I-to-E arc contains the foot exactly when their order
wraps, i.e. I>E. Consequently w=kappa there. The odd inner bit
w=1-kappa is confined to J for every positive h, with
compact clearance of that wall on compact bands. The new U
foot thereby inherits a protected cell even if its new true
observer lift is not intrinsically wide.

If the other new directed-pair endpoint V were wide in the
chosen common full n vector, Section 1 would kill the odd inner
bit. Hence V is nonwide. For positive new order, if the missing
true observer is nonwide then the full n vector is zero; if that
observer is wide then U is wide and V is nonwide. There is no
analogous forced pair of wides for reverse order. This does not
force another intrinsically wide endpoint.

For completeness, if new U *is* intrinsically wide, the
UNWEIGHTED new full n degree cancels separately per U support
cell by Section 2. In every other cell J' all roots have the
outer bit w=kappa, so the outer bit's total signed degree
(both prediction signs) is zero there. In J, inner total odd
forces outer total odd there too. An odd individual prediction
sign of the outer bit in some J' != J would indeed imply an
odd unweighted new sign class there, but this is not forced:
all outer parity may be carried in J. Inside J the two bits
each have odd total, and their odd sign choices may be the
same, in which case both unweighted sign parities are even.
If new U is nonwide, no new U-cellwise cancellation is implied.

The two opposite bits also yield a reverse incidence statement.
For R feet u0,u1 with different bits, let a,b be mod-two original
I/E masses on the oriented open u0-to-u1 interval. They are
well-defined since all R and original feet are disjoint. The
symmetric difference of the two I-to-E membership indicators
is exactly the condition that I and E lie on different
complementary intervals. Thus
    1 = w(u0)+w(u1) = a(1-b)+(1-a)b = a+b  (mod 2).
The actual alternating four-foot joint selection has odd degree
by product/fiber degree. Compact band continuation applies
with its own original/new roots and signs, not a replacement
unweighted class. Cyclic alternation does not imply a common
physical side or prevent simultaneous collapse at h=0 or1.

## 4. Gap colors for actual marked configurations

The no-two-protected-row obstruction admits a useful purely
mod-two extension. Let N >= 3 ordered distinct boundary marks
M_1,...,M_N occur in fixed cyclic g-order. Let Z be an
actual selected configuration zero set of N-1 continuous
residual equations in the N real parameters (circle translation
and N-1 independent positive cyclic gaps). Assume:

1. There is a continuous physical size s>0 on Z, bounded above.
   The selected zero set is relatively clopen, and proper
   compact on closed positive s bands. The degrees are the
   localized ordinary mod-two degrees for those residuals
   with a last scalar row equal to size minus a positive number,
   or a directed gap minus a number in (0,1). Ambient extensions
   of s, and isolating domains for these rows, are understood.
2. As s->0 all marks approach each other uniformly in parameter,
   so for sufficiently small s there is one strict largest
   cyclic gap (>3/4, for instance). The label of this gap
   is locally constant there.
3. On any closed positive directed-gap band, s is bounded below
   on selected roots. Consequently that selected band is
   compact. Also h->0 or1 forces s->0 uniformly on selected
   roots; this latter fact follows from item 1, bounded s, and
   distinctness of all marks on positive-size selected roots.

These assumptions are substantial for an abstract collection
of residuals. They are automatic for the proper actual marked
triangle selection described below, not for an arbitrary
algebraic surrogate with degenerate zeros.

Let e_i be the mod-two physical-size row degree on the small-size
break sector where the largest cyclic gap occurs after M_i.
The e_i stabilize on the sufficiently small positive size range,
by homotopy and compact clopen break selection. For each distinct
pair i,j let d_ij be the mod-two degree on its directed gap row
h=(t_j-t_i mod 1). It is constant across (0,1), by compact
continuation. Let A(i,j) be the gap indices traversed in moving
forward cyclically from i to j, starting with i and excluding j.

**Two collar identities.**
    d_ij = sum_{k not in A(i,j)} e_k
          = sum_{k in A(i,j)} e_k       (mod 2).

Here is the complete scalar size-to-gap transfer. Choose
h_plus close to zero so every selected root with 0<h<=h_plus
has small size (below the unique-largest-gap cutoff). Choose
lambda>0 sufficiently small below the positive minimum of s
on the h_plus row (an empty row imposes no restriction), and
so that every selected s=lambda root has gap either
h<h_plus or h>1-h_plus. This is uniform by parameter
collapse; we may take h_plus<1/4. Choose h_minus in
(0,h_plus) with s<lambda on every selected root of
0<h<=h_minus. On the compact h strip [h_minus,h_plus],
replace the last scalar row s-lambda by h-h_mid, with
h_mid in the open strip. Their signs agree on the two
faces at every selected residual root, and the straight-line
homotopy creates no root on the faces or the isolating
lateral wall. This computes d_ij as the degree of precisely
the s=lambda small-gap roots. Their largest gap is NOT
on the traversed arc A(i,j), since all marks are in a short
local parameter interval. The other break sectors have
h>1-h_plus. Repeat at the upper end (with the scalar sign
reversed if needed; mod two removes it). This gives the
second identity, with break on A(i,j). Clopen isolators
are chosen for the actual residual roots on the compact
strip, so no global arbitrary ambient extension of
the selected root indicator is assumed.

It follows that sum_i e_i=0 modulo two. Define c_1=0,
c_{i+1}=c_i+e_i. The total relation makes c cyclically
consistent. Then
    d_ij = c_i+c_j  (mod 2).
Any two protected marks have equal color by Section 1.
These colors are simply gap-degree parities, not new
geometric or winding labels.

## 5. Applying gap colors to the real open-segment marker

For the triangle A,B,C with square prediction Q=B+C-A, use
the genuine extra mark R in (T,Q) on the fixed opposite arc
missing T, as in [observer-markers](observer-markers.md).
Fix triangle order, the marker type, and the cyclic order
of all four marks. Use the two true triangle residuals
and the scalar collinearity residual for R, selecting the
strict open segment rather than the whole line. Alternatively
use the actual normalized half-integer argument equations
and sum the level degrees. The residual coordinate
elimination of the scalar marker is justified on compact
base bands by the product/endpoint argument in that note.

On any positive size band every true mark remains distinct;
the other two true vertices are off the line TQ. The
marker cannot escape to T (the opposite arc is separated
from T on that band) or to Q (square exclusion). Thus the
actual retained marker roots are compact, distinct, and
clopen on the appropriate positive residual root space,
including any retained discrete winding/sign labels.
For a compact marker band this also gives a positive
minimum of every pair distance. In particular when a
directed gap involving R approaches 0 or1, the size
must approach zero: otherwise a positive-size compact
subsequence would collide. No spurious quantitative
estimate that |R-T| is comparable to s is needed.

Conversely all four marks have distances <= C*s from one
another because R is a convex combination of T and Q.
A gap bounded away from 0 and1 has pair distance bounded
below by injectivity and compactness of the Jordan
parametrization, hence imposes a positive size floor.
All four parameters collapse uniformly as s->0 by inverse
continuity. The hypotheses of Section 4 therefore hold
on a globally clopen actual marker selection. If a
level/cyclic-order/prediction class is further refined,
it must remain clopen with these same properness properties.

When Q is strictly inside, R is protected at EVERY
support. For any supporting affine functional L with
L(x)<=L(p) on K, strict interior gives L(Q)<L(p).
Writing R=(1-lambda)T+lambda Q, 0<lambda<1, then yields
L(R)<L(p). This does not assert R is interior to K
(it is on Gamma); it lies strictly off every supporting
line. The argument fails for exterior Q.

If the complete retained marker fiber has constant
signed mass m_T (or constant parity), each TRUE-pair
degree of the marked selection equals its triangle
base degree times this mass, modulo two. For the full
opposite arc and fixed winding class the masses are the
m_T from observer-markers, with its orientation
conventions. A split by half-integer level or arbitrary
extra marker selection needs its OWN constant fiber
degree proof. In particular an odd total marker mass
does not force each individual split to be odd, or a
particular true observer to be the marked one.

Suppose the base class has two wide true marks and an
odd true-pair degree, Q inside, and an odd actual complete
marker fiber. (The marker may be associated with either
wide observer, when that fiber is odd.) In the resulting
four-mark color system the two wide observers and R
all have the same color. The remaining true mark is
nonwide, and has opposite color because the marked
true-pair degree is odd. Thus exactly the two cyclic
gaps adjacent to this remaining nonwide mark have odd
break charge, and the other two have even break
charge. If R is inserted between a wide and the nonwide
mark, it only moves the adjacent odd gap to the R/nonwide
gap; if inserted between the two wides, both new
adjacent gaps are even.

This constrains the parity of the small-size local-order
sectors (in an odd break sector the unique nonwide mark
is a local end). It does not forbid even sectors from
having roots or components. Neither the break-color law
nor the supporting-point obstruction forces lambda=1,
a common pair, or positive-size fourth contact. The
missing step is a geometric or degree argument forcing
a conflicting odd gap/sector in an actual globally
retained class. In particular no conclusion follows
merely from local marker visits or from replacing a
complete fiber with a chosen single marker.

Lead/Erdos independent paper review; further ordinary
degree assembly and Lean verification remain open.
