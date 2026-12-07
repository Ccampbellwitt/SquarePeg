# Two-center contact rank, annular walls, and extraction audit

Status: paper-level geometry and topology with supporting scalar Lean certificates.
No proof of the unrestricted Square Peg Conjecture. This note builds on PR170
(exact radius reconstruction), PR171 (endpoint charge), PR172 (contact rank),
and PR173 (genuine-pocket transport). It records selected audited results, not
all exploratory claims since PR173.

## 1. Local square and rank

Let J be counterclockwise quarter rotation. Fix 0<e<=1/20 and r>0.
The reference square has first vertex r(1,0) and side r(-e,e/2).
Write D=(r+h,y), u=(r+h)(-e,e/2)+z. The other vertices in order
are D+u, D+(I+J)u, D+Ju. The normalized vertices are P1=(1-e,e/2),
P2=(1-3e/2,-e/2), P3=(1-e/2,-e). Side length s0=sqrt(5)e r/2.
Three radial contact normals JP1,JP3,JP2 give the exact linear residuals
M(zx,zy,y), with rows
 (-e/2,1-e,1-e);
 (1-e/2,-e,1-e/2);
 (1-e,1-2e,1-3e/2).
Expansion gives det M=1-3e/2>9/10. The remaining kernel is the
scale h. The adjugate entries are bounded by 2 in absolute value
for this range, so the inverse infinity norm is less than 7.

Take a second center q, and let n=(alpha,beta) be a unit normal to
the line through q and r(1,0), assuming these points are distinct.
The fourth residual is alpha h+beta y. In particular alpha has
absolute value |q_y|/|r(1,0)-q|. The determinant of the full
matrix, up to row/column ordering sign, is alpha det M. It is
nonzero exactly when alpha is nonzero.

## 2. Quantitative genuine-corridor transfer

Suppose each of the four lines above is accompanied by a genuine
continuous path with transverse error <=w (Euclidean distance to
the line), whose longitudinal coordinate at its endpoints brackets
the reference vertex coordinate by at least ell>0. Restrict the
path to its padded crossing interval if needed; graph structure is
not assumed. The four raw contact normals have norm <=1 for
0<e<=1/20. Prescribe their residuals independently in [-eta,eta].
The first three imply |zx|,|zy|,|y|<=7eta. The last implies
|h|<=8eta/|alpha|. Hence each candidate vertex is displaced by
less than 50eta/|alpha| in Euclidean norm (use the triangle
inequality and |alpha|<=1). Use eta=|alpha| min(ell,s0/4)/100.
If w<eta, the four transverse differences between candidate and
actual points have strict opposite signs on the residual faces.
The four longitudinal differences have strict opposite signs on
the actual path parameter faces, since every candidate displacement
is less than ell/2. Eight-dimensional Poincare-Miranda supplies an
exact square. Each side remains >s0/2 by the same displacement
bound. All four contacts are genuine.

If the centers have separation d small compared to r, and their
joining line is separated from the fourth reference direction by a
fixed angle, |alpha| is comparable to d/r. With e and ell/r bounded
below, w=o(d) suffices. This is a sufficient condition for FOUR
localized corridor contacts, not a consequence of endpoint charge.

One-sided angular alternative: use D=r(cos theta,sin theta) with
r in [A+d,B], 0<A<B, d>0. The same three-contact inverse applied
to z/r and sin theta leaves an O(theta^2) error (the reference
cosine displacement). Choose 0<e<=1/20 with 2eB<d/2. The other
reference radii lie in [r(1-2e),r(1-e/3)] and thus in
[A+d/2,B-eB/3]. Choose a fixed sufficiently small angular window
so candidate displacements fit this padding, and then choose
corridor error sufficiently small relative to that window. Six
contact equations give a square even if r(theta) has unbounded
variation. The outward construction uses negative e with
sufficiently small absolute value and r in [A,B-d]; its determinant
is also nonzero. This does not prove that such a padded passage is
always present.

## 3. Audit of nearby-band propagation (selected algebra)

In the exact diagonal reconstruction of PR170 with D=(0,-sqrt(p)),
the adjacent squared radii m,n give X=(m-n)/(2sqrt(p)),
Y=sqrt(m+n-p-X^2). The opposite squared radius is m+n-p.
If |m-b|,|n-b|<=E+e and |p-a|<=2e, it is within 2E+4e
of 2b-a. A genuine target passage of half-width 2E+5e brackets
this strictly. The angular equations require actual confined
reference paths and padded lifts; merely retained angular records
are not reference paths.

The fixed-inner recurrence b_j=a+2^j d, E_j=(6*2^j-5)e,
starting at b_0=a+d,E_0=e, follows by induction. Thus
E_j/(b_j-a)<=6e/d. This only controls the algebraic growth;
the target passages, discriminant and angular coverage must be
checked at every iteration. Delayed-band propagation, adaptive
concentration and weighted-variation arguments are not certified
in full by this PR.

## 4. NEW: genuine radial wall obstruction

Work in an annular sector about q, using coordinates (theta,r) with
|theta-theta0|<=omega<pi/4. Let a genuine simple subarc W be a
proper radial crossing of [A,B] inside the *interior* of this sector
in the angular direction, joining r=A to r=B. Let another genuine
subarc H traverse the sector from one angular edge to the other
with its interior between the edges. If H stays in [A,B], then
the rectangle crossing theorem gives H intersect W.

There is a stronger restriction if W and H belong to the same
injectively parametrized Jordan curve: H must contain the entire
parameter subarc W. Indeed each endpoint of H is outside W, and
intersecting parameter intervals on a circle, with both endpoints
of H outside W, force W to be contained in H, except for the
case where their union is the whole parameter circle. The latter
case also has W subset H when both endpoints of H are outside W:
remove either endpoint of H to identify W with an interval.
Consequently at most one of any collection of pairwise disjoint
genuine angular traversals in this sector can be confined to
[A,B]. Every other traversal must bypass the radial wall through
r<A or r>B. This is a topological statement independent of
square-freeness. It is not valid for arbitrary noninjective limits
without tracking the genuine parameter subarcs.

In particular a full-height radial wall cannot coexist with two
disjoint angular traversals confined to its very same annulus.
Dense radial walls around two different centers through a common
open region are likewise impossible when the walls have genuine
padding and cross transversely: each of two transverse thin
proper crossings would have both endpoints outside the other,
so intersection would force containment in both directions,
contrary to their endpoint locations. This does not rule out
four separate localized contacts of section 2.

## 5. NEW: quantitative bypass packing

Suppose N disjoint angular traversals through this sector are
contained in the slightly larger annulus [A-t,B+t], 0<t<A/2.
Choose them from a single confined high-winding arc so that the
intervening parameter arc between witnesses from distinct traversals
makes an opposite-ray visit (for example retain every other
full-turn traversal selected by successive first-hit angular
levels). At most one traversal intersects W. Each other traversal
has a genuine witness inside either the lower layer [A-t,A) or
the upper layer (B,B+t], at an angle in the sector. At least
ceil((N-1)/2) witnesses belong to one layer. If the full confined
arc lies in a disk of sufficiently small radius relative to the
diameter of the fixed Jordan curve, both connecting boundary arcs
between distinct witnesses have diameter >=A/2: one meets the
opposite ray at radius >=A-t, the other contains the distant
complement of the confined arc. Thus the witnesses are pairwise
separated by delta_Gamma(A/2), denoted D0.

For R=B+t each layer sector has diameter <=t+2R omega by the
triangle inequality along radial and circular segments. Place
pairwise disjoint disks of radius D0/2 about M witnesses. All lie
within a disk of radius t+2R omega+D0/2 about one witness.
Comparing areas gives
 M <= (1+2(t+2R omega)/D0)^2.
Therefore if M>=2,
 delta_Gamma(A/2) <= 2(t+2R omega)/(sqrt(M)-1).
This is a new bottleneck bound obtained from genuine radial walls
and many angular traversals, without radial BV or smoothness.
The proof needs actual confined traversals with parameter
separation as above, not just high winding around a point.
When t=o(R), omega=o(1), and M grows, the bound becomes stronger.
For t=0 there are no bypass witnesses at all, and the pure
topological contradiction of section 4 applies.

## 6. Why changing the center does not automatically improve accuracy

One cannot simply reinterpret the same first-center radial
passage as a much thinner second-center radial passage.
If a path fits two line corridors of half-width w and its
endpoint displacement along the first line is at least ell,
write that displacement in the first line's orthonormal frame
as (X,Y), |X|>=ell, |Y|<=2w. The normal component relative to
the second line of angle phi has absolute value <=2w, so
ell |sin phi|<=2w+2w|cos phi|<=4w.
With ell comparable to R and |sin phi| comparable to d/R,
this forces w>=c d. The desired o(d) accuracy needs genuinely
different passages, not just relabeling of the center.

PR171 charges establish integer argument increments and a
weighted strip estimate about chord endpoints. They do not
establish dense proper radial crossings about either endpoint,
nor the four compatible localized windows in section 2. In fact
large winding about two nearby centers can occur in thin
concentric spirals whose entire radial excursions are tiny.
The global extraction remains open. The radial-wall theorem
is an alternative to forcing the second-center contact when
genuine transverse crossings would otherwise be incompatible.
