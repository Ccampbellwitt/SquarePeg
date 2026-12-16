# C4 · From centered rhombi to a fixed extreme and one support gap

**Main conclusion.** Under square exclusion there is one fixed extreme
vertex Q and one open arc cut out by the opposite supporting line.
On a single connected family of strictly convex kites, exactly one
transverse vertex stays on that arc. The family reaches a right
angle at Q, equal perpendicular diagonals, and a right angle at M
with the other completion in the strict exterior. The two right
angles can occur on different diagonals CB. See [§8](#8-opposite-support-motions-and-a-right-triangle-crossing-a-pocket)
for the selection, and [§9](#9-exact-test-of-the-remaining-implication-at-one-extreme)
for the precise limitation of the fixed-vertex method.

The degree arguments here are on paper. [SupportKite](../SquarePeg/SupportKite.lean)
checks the geometric estimates on the full closed set of ordered
kites at a support, including ties. The [rational tests](../tests/test_support_kite.py)
check one polygon. C4 and ROOT remain open.

**Conditional paper result.** Assume a positively parametrized Jordan
curve has no square. Use only the ordinary positive cyclic order
Q,C,M,B on the curve. No simplicity of the straight four-edge polygon
is required. Let g₀,g₁,g₂,g₃ denote the successive positive parameter
gaps, in turns. Fix g₀=g in (0,1). Alternatively impose a continuous
separator f(Q,C)=0 on the lifted directed chord cylinder, with f
negative on gap zero and positive on gap one. This includes a
separator for an exact exchange carrier on the **side QC**.

There is a compact connected family of genuine ordered quadruples
with perpendicular diagonals on this one cut. It starts on centered
rhombi with QM longer, passes through a right triangle whose
hypotenuse is CB or QM as specified below, includes an equal-diagonal
kite, and reaches centered rhombi with CB longer. Here and below
“passes through” denotes coverage by a connected set, without a
continuous choice of points. All four gaps and all six physical
pair distances have positive lower bounds. There are many such
families obtained by prescribing whole compact connected ranges of
directions on a sphere. This still does not make equality of the
diagonals and coincidence of the midpoints hold together.

## 1. Parameters and the protected region

Write e=(M−Q)/|M−Q|, b=|M−Q|/2, a=|B−C|/2, and take the second
diagonal in direction ie. In the frame with origin at (C+B)/2 and
unit vector e the coordinates are

    Q=Y+iZ−b,    C=−ia,    M=Y+iZ+b,    B=ia.

Write X=b−a. The triple (X,Y,Z) is nonzero by square exclusion.
Let n=(x,y,z) be its normalization on the unit sphere. Throughout
we require both a,b>0. For every n in the following region the
degree on the stated cut is the same nonzero odd integer. Put

    E = { x=|y|−|z| } on the sphere.

Retain all directions off E, and on E retain the **closed** arc
y≥0, z≤0. Denote the resulting region by U₀. This is the full
region protected just by the equations, cyclic order, and the
lower and upper gap bounds for the marked edge. On any compact
connected parameter subset of U₀ one compact connected family
covers every parameter in the subset, with all the stated
uniform bounds. The same holds jointly if g varies in a closed
subinterval of (0,1), or if the separators vary jointly continuously
over a compact connected parameter space with the stated end signs.

Here is the collision check. For positive limiting a,b the table
lists all possibilities for adjacent collisions. Each row lies
in the indicated open arc of E.

    pair         Y       Z       sign(y,z)
    Q,C          b      −a         +,−
    C,M         −b      −a         −,−
    M,B         −b       a         −,+
    B,Q          b       a         +,+

Only the first collision is ruled out by the cut. If a drops to
zero and b remains positive then C=B. Either the arc C to B
through M shrinks or the arc B to C through Q shrinks. Hence
M or Q must join them. The second possibility is protected by
the cut. The first gives n proportional to (1,−1,0). Likewise
if b drops to zero with a positive, Q=M and either C or B must
join them. Only the latter is possible under the cut, giving n
proportional to (−1,0,1). If both drop to zero, order forces
all four points to coincide, again excluded by the cut. These
arguments apply to limits by compactness of the closed cyclic
parameter simplex and injectivity. If the unnormalized triple
tends to zero, the only remaining possibility is a square of
positive length, forbidden by hypothesis. In particular no
ambiguity in n remains at any allowed limit, even if an individual
chord direction would be undefined at a merger. Use a converging
subsequence of e when discussing a possible merger.

The two triple-collision directions excluded above are the two
endpoints of E lying outside U₀. In contrast (1,1,0) and (−1,0,−1)
after normalization are allowed, as they would require Q=C.
The excluded arcs and endpoints describe possible escapes by
the elementary configuration rules. This is no claim of escape
on the hypothetical square-free embedding itself.

## 2. Signed degree and simultaneous coverage

Orient the four parameters of the points in their positive order
Q,C,M,B. In a neighborhood of a perpendicular pair put

    e′=(B−C)/|B−C|,       H=e·e′,        det(e,e′)>0.

Define Y+iZ by projecting the actual center difference on e,
whether or not H=0. Use the four real tests in the order H,
the two coordinates of n in an oriented sphere chart, then the
cut g₀−g or f. Take the outward-normal-first orientation of the
sphere. The previous compactness argument is uniform on compact
parameter ranges in U₀. These tests thus have a locally constant
integer degree at the selected targets. Chart changes have
positive sign. The region U₀ is path connected. Indeed E is a
simple closed curve parametrized by the angle of (y,z), separating
the two open disks containing the two poles (±1,0,0). Its retained
arc joins those disks. Thus all degrees agree with the one at
(1,0,0).

At this pole the equations are the positive rhombi with QM
longer than CB, equivalently acute angle at Q. Their gap-cut degree
is odd, as proved just below. Count all such cyclic configurations,
without an additional isotopy label. In normalized
coordinates Q=0,C=1 the rhombus equations are M=1+B and
|B|=1 with 0<arg B<π/2. Once the two midpoint equations
are imposed, the dot product of the directed diagonals is
|B|²−1. The change to unit directions and the sphere coordinates
at the positive pole contributes only positive scalar factors
and a planar rotation on these equations. Elimination of the
angle in the half-sweep is regular. For the separator version
interpolate the cut with g₀−g. The homotopy has strict opposite
signs at the gap ends, giving the same compact protection.

Here is the half-sweep proof of the initial odd degree. Move the
cut to a constant c with 1/2<c<1. On a fixed cut all four
parameters remain separated at the positive pole, including
during a sufficiently close embedding approximation. A pair of
opposite marks meeting in a noncollapsed limiting rhombus would
have to be the midpoint of the other diagonal. This contradicts
the cyclic order, which forces at least one of those other
endpoints to join them. Total collapse is excluded by the cut.
The square end is excluded by compactness and square exclusion.
Transfer the degree to one close generic smooth embedding by
the [embedding homotopy and cyclic quotient count](2026-12-15-c4-marked-diagonal-arcs.md#3-a-square-count-on-a-single-long-gap).

On this smooth embedding allow g₀≥c and 0≤arg B≤π/2 in
the normalized equations B=exp(iu), M=1+B. A shrinking
configuration is impossible. A short regular graph of slope
less than 1/2 contains three successive chords along the
complementary arc only if their projections have the same
sign. Here each has length L=|QC| and projected length at
least 2L/√5, so their sum would exceed L. The angle-zero
face forces B=C at positive scale, excluded by order.
The only remaining boundary besides the cut is the square
at u=π/2. All squares of sufficiently close approximants
cluster in arcs of parameter length below min(c,1−c).
Otherwise compactness and injectivity would give a genuine
square of the original curve. Thus each positive square orbit
has exactly one labeling with the long gap in position zero.
The smooth count of these orbits is odd by transverse
cobordism on the free cyclic quotient to a noncircular ellipse.
The mod-two boundary formula gives precisely the claimed
odd cut count. This argument uses the approximation only on
the rhombus test and never requires the limiting embedding
to be smooth at a collapse.

The usual clopen argument gives simultaneous coverage. The marked
root set over a compact connected parameter range is compact.
If no connected component covers the whole range, each component
has a clopen neighborhood missing some fiber, by compact
quasicomponent separation. Take a finite cover and disjointize.
Each clopen piece has a locally constant degree on the base by
compact isolation and excision and hence degree zero, contrary
to the odd total. The uniform lower bounds follow by compactness.
In fact one may also prescribe n as a continuous function of
the configuration if its image has a homotopy to a constant
through a fixed compact subset of U₀. Use the same continuation
along that homotopy, with targets varying at the input. One
can compute the local degree of coincidence by a single oriented
sphere chart missing any chosen point in the excluded open arcs.

## 3. Complex displacements and passage through infinity

For X>0 write w=(Y+iZ)/X. The exact protected domain is the
whole complex plane except the following three sets,

    Re w=−1−|Im w|,                 Im w arbitrary,
    Re w= 1+Im w,                   Im w>0.

The first displayed set consists of two rays with common vertex
−1. Thus the full closed unit disk except −1 is protected.
The second ray excludes its vertex from the forbidden set.
In particular w=1 produces Q=−a while C=−ia,B=ia and M=2b−a.
Thus Q is an exact completion for CB, and the other completion
lies strictly between the center of CB and M. At w=−1 the roles
would reverse, but C=B=M can escape with Q still separated.
At w=i the point C is the lower exact completion of QM. At
w=−i the point B is the upper exact completion of QM. The
remaining marked point in each of these last two cases lies
strictly between the two completions of QM.

The coordinate at infinity is an **angle**, with

    n=(0,cos θ,sin θ).

Exactly the three diagonal rays of angles π/4,3π/4,5π/4 are
excluded. In particular θ=−π/4 is allowed. Across infinity
one keeps the same physical direction of Y+iZ and changes
the sign of X. If w is still defined by division by X, this
enters the other chart from the **opposite** complex ray.
For X<0 the excluded set in that chart is

    |Im w|=1+|Re w|

except where Re w≤0 and Im w≥0. Equivalently use U₀ directly
to avoid chart conventions.

For example take the closed semicircle

    n=(cos t,sin t,0),        0≤t≤π.

It passes through w=1 at t=π/4 and the equal-length configuration
at t=π/2. At t=π/2 write b=a. Then C,B are at ±ia and Q,M at
Y±a with Y>0. The two pairs of side lengths agree separately
at Q and M. The centers differ by Y, so this kite is not a
square. The final pole is the centered rhombus with CB longer.
One may augment this same semicircle by arcs to include both
w=i and w=−i, retaining all these marks on one compact connected
solution family.

## 4. Recharting and signs

Let Dⱼ(n) be the stated signed degree with the marked gap gⱼ
instead, on its corresponding safe region Uⱼ. The cyclic step
(Q,C,M,B)↦(C,M,B,Q) acts on the sphere at H=0 by

    T(x,y,z)=(−x,−z,y).

Indeed the frame turns by i and the center difference is negated.
It also negates H. To compute the orientation sign, one may replace
the new projection on e′ by projection on ie near H=0 by continuous
interpolation, since the first equation is unchanged and the two
agree there. The sphere transformation reverses orientation,
as does H↦−H, so their product preserves orientation. The variable
permutation is a four-cycle of sign −1. The cut is simply relabelled.
Consequently

    D_{j−1}(T n) = −Dⱼ(n).

This holds with the same gap threshold in both cuts. In particular
all four signed degrees are constant on their own regions and
alternate in j. At the two poles their signed values for the same
gap index agree under the sphere orientation. In the coordinates
(Y,Z) alone the negative pole has the opposite chart sign, so the
two ordinary rhombus counts at a fixed gap have opposite signs.
The parity and signed identities are consistent and do not on
their own force the missing square.

## 5. A separate family inside the strictly convex chamber

There is a useful change of variables that preserves strict
convexity along the deformation. Write

    u=Y/b,      v=−Z/a.

Restrict to |u|,|v|<1. This says exactly that the two open
diagonals intersect, and hence the ordered polygon is strictly
convex. The new unit direction is the normalization of

    (log(b/a), atanh u, atanh v).

Use every direction (x,y,z) on the unit sphere with y,z>0,
and also both poles (±1,0,0). At such a direction one has
u,v≥0. The sign of the third coordinate is changed from §1.
The squared first side length is

    |QC|²=b²(1−u)²+a²(1−v)².

On the cut of §1 this is uniformly positive. In particular
one cannot have both u and v tending to one.

The new degree is odd, and every compact connected range of
these directions and cuts has one compact connected family
covering it. At a pole this follows from the same half-sweep,
with a change of target orientation that does not affect parity.
For continuation take a limiting direction in the prescribed
range. The scale ρ of the new triple cannot tend to infinity.
If the limiting first coordinate x is nonzero, one diagonal
vanishes by the length ratio exp(ρx) and the diameter bound.
In the possible case a→0, b bounded away from zero, order
forces C=B to join Q or M. The latter would require u→−1.
The former contradicts the side cut. Similarly b→0 with a
bounded away from zero forces Q=M to join C or B, and the
latter would require v→−1. When both lengths vanish, so
does QC by its formula. In the remaining case x=0, y,z>0
force u,v→1, again impossible. This proves the upper bound
on ρ. Both lengths are then bounded below and both imbalances
stay strictly inside (−1,1). A limit ρ→0 gives a square.
All compactness and clopen degree arguments thus apply.

At x=0 we have **equal length, strict convexity and any prescribed
positive value** of atanh u / atanh v on this same cut. For
every such value we may include both poles and this point on
one compact meridian. A single connected family of strictly
convex equal-diagonal pairs covers all positive ratios. To see
the last assertion take nested closed ratio ranges [1/j,j],
and compact connected families covering those ranges. For a
larger range, trim its family to a connected compact subset
covering the next smaller range by the usual closed crossing
lemma on the ratio. Continue trimming, then use diagonal
Hausdorff subsequences on each compact restriction and take
the nested union. This gives a connected set without any
assertion of a continuous choice of solution.

Its closure has equal lengths bounded below and u,v∈[0,1].
Here u=v=1 is still excluded by the side cut. From ratios
tending to zero we obtain u=0 **or** v=1. From ratios tending
to infinity we obtain v=0 **or** u=1. At u=0 or v=0 the
polygon is a weakly convex kite. At v=1 the point C lies
strictly between Q and M. At u=1 the point Q lies strictly
between C and B. The latter alternatives need not be midpoint
incidences. In particular divergence of one hyperbolic arctangent
does not force the other imbalance to vanish.

## 6. Localization to a fixed vertex in an arbitrarily short arc

Use the mixed parameters and protected pivots of the
[record argument](2026-12-16-c4-record-pivots.md). In any sufficiently short parameter
interval J around a mixed parameter one may fix Q and vary C
on a closed interval strictly earlier in J. Its two endpoint
choices C are farthest from Q on their own positive subarcs
from C to Q and have opposite colours. Throughout require
C<M<B<Q on the lifted arc. All four vertices now belong
to J. The side QC is uniformly separated. There is odd
degree for the tall-rectangle test on this path.

For this version of §5 keep only x≥0, so b≥a. Use the
positive pole and the region y,z>0, including the equator.
Replace the fixed gap by the fixed Q. All of §5 in this
hemisphere applies. Indeed the formula for the side gives

    |QM|=2b > √2 |QC|,

with strictness by square exclusion. This excludes the two
C endpoints. For the positive pole use the angular homotopy
of the vertical-leg calculation to compare to the tall test.
In explicit coordinates Q=0,C=1 its shapes are

    B=(1+r f(t)) exp(it),     M=1+(1+r(1−f(t))) exp(it),
    0≤t≤π/2,      r≥0,        f(0)=0, f(π/2)=1/2,

with f in [0,1]. At r=0 one obtains the acute-first rhombi,
including the forbidden square end. At t=π/2 one obtains
the tall test. The endpoint C cuts are protected since
|M|≥√2, and t=0 would give C=B with M still distinct.
This is impossible even in the limit, since M is between
C and B and the other arc contains Q distinct from C.
The diameter and side bounds give a common upper bound for
r. The boundary degree formula proves the required parity.
At a fixed Q the local four variables in §2 can equivalently
be reduced to three by eliminating that parameter. Thus the
equal-length convex family and its weak endpoint alternatives
apply on this same local star.

In particular after scaling about Q=0 so M=2, the actual
three earlier marks, listed in reverse parameter order from
Q, satisfy

    B=(1−u)+i(1+v),       M=2,       C=(1−u)−i(1−v).

For the equatorial family this gives two opposite-signed
directions relative to the ray QM. The endpoints have the
same alternatives as in §5. If Q is strictly exposed relative
to the tested subarc, u=1 is impossible since then Q lies
inside the segment CB. Thus this extra hypothesis forces the
v=0 weakly convex kite or, more precisely, a strictly convex
one since u<1 and 0≤v<1. Similarly one may fix C instead,
using the reflected order, interchanging Q,C and M,B,
and using the hemisphere where CB is the longer diagonal.
The existence of an exposed fixed vertex with opposite
record colours is not assumed in the local star conclusion.

## 7. A global extreme vertex and a strictly convex equal-diagonal kite

A different, global selection gives the required extreme vertex.
Continue to assume square exclusion. There exists a supporting
line meeting the curve in at least two points, and a point Q
extreme in the convex hull on the opposite support, with the
following property, up to reflection and interchange of Q,C and
of M,B. One can vary C along the subarc between the extreme
ends of the first support that avoids the opposite support, with
Q fixed. The whole convex argument of §5 applies on this single
star. In particular some genuine positively ordered configuration
has, after a direct similarity,

    Q=0,       C=(1−u)−i,       M=2,       B=(1−u)+i,
    0<u<1.

The four points are strictly convex. Their two diagonals are
equal and perpendicular. The fixed extreme Q is the obtuse vertex
of the kite. The reflected version has the same geometric meaning,
with C the extreme vertex in the original naming. The extrapolation
from this kite to a square is open.

### Endpoint exclusion

For a unit vector N let Q maximize projection on N and C minimize
it. Within each of the two support faces call the contact of least
projection on iN the low end, and that of greatest projection the
high end. A face may be a singleton. Every end is an actual curve
point, and is extreme in the convex hull even if it cannot be
strictly exposed by a single line.

**Every such pair with at least one low end excludes all the
configurations of §5.** In the physical frame e with Q translated
to zero the equations are

    C=(H,−K),      M=(2b,0),       B=(H,2a−K),
    H=b(1−u),      K=a(1−v),       0≤u,v<1.

Write N=(−p,r) in this frame. Comparing Q with M and C with B
gives p,r≥0. The projection width W is strictly positive and

    max(2bp,2ar) ≤ W = pH+rK ≤ bp+ar ≤ max(2bp,2ar).

Thus bp=ar>0 and u=v=0. Now B−Q=M−C=(b,a) is a positive
multiple of −iN=(r,p). It stays on each respective support and
decreases the tangent coordinate, impossible at the low end.
This also proves exclusion at the two rhombus poles.

### A colour for paths between support pairs

Use the open parameter strip c<q<c+1 in turns, with Q=γ(q),
C=γ(c), and the other parameters satisfying c<m<b₀<q, giving
M=γ(m), B=γ(b₀). The variable b₀ here denotes the parameter,
not the preceding half-length. At a pivot (c,q) missing the
positive acute-first rhombus, assign the mod-two degree of this
rhombus test from a fixed missing pivot to it. The variables
are path time and the two parameters of M,B on the indicated
open arc. The equations are the three rhombus equations of §2
on the positive pole. As in the record argument this is
well defined. Indeed the strip is convex and every compact
homotopy in it has a uniform positive separation of Q,C.
Ordered rhombi with the angle at Q acute can have no limiting
collision except total collapse, and the angle becoming right
would give a square. Endpoint pivots miss the test. Thus the
degree is invariant under such homotopies with fixed ends,
additive for paths between pivots, and the colour is locally
constant at missing pivots.

Translation of both parameters by one flips the colour.
The path from a missing pivot to its next lift can be taken
at fixed forward gap from Q to C. Eliminating the first
parameter as the translating coordinate leaves exactly the
positive acute-first gap-cut degree of §2, which is odd.

Write N=exp(iθ) for θ real. Choose a lift T(c,q) of the
argument of Q−C on the strip. The directed chord calculation
gives T(c+1,q+1)=T(c,q)+2π for a positive parametrization.
Accordingly there is a unique simultaneous translate of each
support pair with

    |T(c,q)−θ|<π/2.

The same choice works continuously whenever (Q−C)·N>0.
In particular the pair with **both ends low** has a well-defined
colour at each real θ, and the colour flips after 2π.

At any fixed θ the left and right limits of this chosen pivot
are respectively

    (C high, Q low),       (C low, Q high).

For example at θ+h, h>0 small, maximization compares the N
coordinate plus tan(h) times the iN coordinate. Comparison
with the high maximizer for N forces the maximizing tangent
coordinate to be at least that high. Every limit is therefore
the high maximizer. The other three assertions follow by
changing signs. The strip lifts converge as well since the
inequality for T is strict at the limiting pairs. Both limits
are missing pivots by the endpoint exclusion. Thus the colour
on each one-sided neighborhood equals that of the corresponding
limit. If both limiting colours always agreed with the both-low
colour, the latter would be locally constant on the real line,
contrary to its flip. At some θ a limiting pivot and the
both-low pivot have different colours.

### The actual bridge and its consequences

The two pivots differ in just one endpoint, moving from the
low to the high end of one face. Join those ends along the
curve subarc avoiding the opposite face. Such an arc exists.
In a planar convex hull, distinct contacts of the boundary
of an embedded circle with the hull boundary occur in hull
order up to reversal. For the needed four-point statement,
two disjoint subarcs cannot link alternating boundary points
of a closed disk. This follows by the disk crossing theorem,
or by moving their interiors slightly inside the disk while
keeping their endpoints and disjointness, then applying
crosscut separation. Hence the two extreme ends of one face
cannot alternate on the curve with two points of the opposite
face. The convex hull is a closed disk topologically since
the curve is not collinear. All opposite-face contacts are
therefore on a single complementary arc. On the chosen
arc the projection (Q−C)·N remains positive, so the lifted
endpoint choices above are connected by this very path,
without a deck shift.

Along it the fixed vertex is extreme and the moving mark
remains uniformly separated from it. The odd acute-first
degree on this path continues by §5 to all the prescribed
directions, with no restriction to a hemisphere. The two
path ends are excluded by the width inequalities. In the case
of fixed Q the equator at ratios tending to infinity gives
v=0 or u=1. The latter would put the fixed extreme vertex
strictly inside segment CB, impossible. Thus v=0 and u<1.
Also u>0 by square exclusion. The normalized coordinates of
the claim follow. For fixed C use the endpoint u=0 or v=1
and exclude v=1 by extremality of C. Reflecting and reversing
the labels as in §6 gives exactly the stated version.

### One gap in the support contacts, and one compact family of kites

Work in the fixed Q version. On the bridge of moving C the
entire closed set of contacts with the minimum support is excluded
by the same width argument, since Q is low. The compact set of
positive-pole contacts projects into its open complement and hence
meets only finitely many components of that complement. By excision
one open component has odd cut degree. Use its closed interval
as the new range for C. Both ends are protected throughout §5.
Its interior has no convex-hull boundary points. Indeed any such
point off the minimum face would alternate with the opposite
support and the two interval ends, contradicting the disk order.
The subarc together with the straight segment between its ends
therefore bounds a pocket. No other curve point lies on the
open segment, by the same hull order for contacts of the face.
The opposite support lies outside this pocket. So does the
rest of the curve, since the complementary open arc is connected,
contains Q and misses the pocket boundary. From the pocket
interior one can exit across the open segment and continue
outward off the hull without touching the curve. The pocket is
therefore exterior to Γ.

The strict convex argument extends over the **whole semicircle**

    (x,y,z)=(cos t,sin t,0),      0≤t≤π.

For interior t, escape of the normalized scale would give u→1,
v=0. If both lengths stay positive this would put Q strictly
between C and B. If either diagonal vanishes the collision
exclusions of §5 still apply. At either limiting pole the original
ratio argument applies. Thus the same compact degree and connected
projection hold on the closed semicircle. In particular there is
one compact connected family of strictly convex symmetric kites
on this single open pocket, with Q fixed, whose coordinates are

    Q=0,      C=h−ia,       M=2b,       B=h+ia,
    h=b(1−u),      0<h≤b.

Its end faces are genuine rhombi with b>a and b<a respectively.
The condition b=a somewhere yields the equal-diagonal kite of §7.
The sign of h−a also changes between the two faces, since h=b
there. Thus on this same family one has h=a somewhere, giving

    B=i C,       M=k(1+i)C,        k=b/a>1.

Equality k=1 would be a square. The angle CQB there is right
and it takes both acute and obtuse values on the family.
At this occurrence M lies strictly beyond the missing fourth
vertex, whereas at the equal-diagonal occurrence the angle CQB
is obtuse.

### Penetration of the opposite support gap

Measure depth from the minimum support toward Q by projection
on N, so the total width is W. For the strict equal-diagonal
kite put L(T)=N·(Q−T), so that depth is W−L(T).
In its normalized frame write N=(−p,r). The supports at Q give
|r|≤(1−u)p by testing B and C, hence p>0. Thus

    max(L(B),L(C)) ≤ 2(1−u)p = (1−u)L(M) ≤ (1−u)W.

Both B,C lie strictly closer to the support line at Q than M,
and the pocket reaches depth at least uW at C. The ratio is
unchanged by the normalization.

In the other equatorial limit
of §5, the exceptional alternative v=1 forces

    C = ((1+u)Q+(1−u)M)/2.

Thus C lies at depth at least W/2. Equality requires u=0 and
M on the minimum support. In particular if the entire pocket
arc has depth strictly below W/2 then the other limit also
gives a strictly convex equal-diagonal kite, now with u=0
and 0<v<1. The proof uses extremality of Q to exclude u=1,
without imposing strict exposure for the supporting direction.

## 8. Opposite support motions and a right triangle crossing a pocket

The following second selection also has one fixed global extreme.
It does not require that the fixed point be the low end. This
distinction matters for the rhombus poles of §7. Use the following
shapes, with Z=C−Q,

    B=Q+(i+s(−1+i)) Z,       M=C+(i+t(1+i)) Z,
    s,t≥0,       s+t>0.

The degree of these four scalar equations is taken along a path
of marked pairs with the other two points on C to Q, fixing
s/(s+t) and using s+t as a variable. All directions give the
same degree whenever the end pivots exclude this whole family.
For comparison on a closed path we will also use

    B=Q+(i+r c)Z,     M=C+(i+r d)Z,
    D₀ = {(c,d) : Re c≤0≤Re d, Im c,Im d≥0, |c|+|d|=1}.

Our shapes are in D₀ after a common rescaling of the radial
variable. This compact set is connected by linear interpolation
and renormalization. Both heights in the normalized frame are
at least one, and the real separation from B to M is at least
one. On a closed path the four positions are therefore distinct.
The radial variable is bounded by the diameter and the lower
bound on the base, and its zero is excluded by square avoidance.

**Every antipodal support pair excludes the displayed s,t shapes**,
including both high ends together. Write Y for the iN component
of C−Q, whose N component is −W. The support restrictions on
B−Q and M−C give respectively

    −Y+s(W−Y)≤0,        −Y+t(−W−Y)≥0.

The first forces Y≥0, the second Y≤0. Equality in both signs
would require s=t=0.

Use the path colour of §7 for this new degree. Its deck change
is again one. On a closed constant-gap loop the shapes can be
deformed inside D₀ to the tall rectangle, without needing
any endpoint exclusions. The acute-first angular homotopy
of §6 on this closed loop then identifies parity with the
positive-pole count. All compactness checks apply on the
loop, which has a positive minimum base length.

### A paired change of colour

For real θ choose the **right limit** of the support pair,
so C is low and Q high for N=exp(iθ), using the canonical
strip lift of §7. Denote its new colour by j(θ). It is
locally constant on a sufficiently small right interval
including θ, and constant on a sufficiently small open
left interval, with value the colour of the left limiting
pivot. This follows from the one-sided limits and the
strict endpoint exclusion. Consider the mod-two sum

    j(θ)+j(θ+π).

After increasing θ by π the sum flips by the deck calculation.
Thus at some θ it differs from its left limit. At θ+π the
physical support pair is the exchange of that at θ, and
the same holds for their left limits.

Join the two limiting pivots at θ by moving first one
endpoint, then the other, through the both-low pair.
Use the **exchanged** path at θ+π, which goes through the
both-high pair there, now allowed. The lift convention works
on both by the projection inequalities as in §7. The
colour change just proved implies that one of the two
single-endpoint motions has odd sum of its degree with
the degree of its exchanged motion. If necessary exchange
the paths so the first motion fixes Q. The endpoint Q is
extreme. As in §7 we can restrict both motions simultaneously
to one open gap in the support contacts of the other endpoint
for which the mod-two sum is odd.

### The two positions of the moving mark

Compute the first degree at s=0, and the exchanged degree
at t=0. The first is the count of

    B−Q=i(C−Q),       M−Q=k(1+i)(C−Q),        k>1,

in the positive order Q,C,M,B, with C in the chosen gap.
The exchanged count is precisely the count of the same
equations and order with **B** in that gap. Indeed put the
new labels (Q′,C′,M′,B′)=(B,Q,C,M). Then the t=0 equation
M′=C′+i(C′−Q′) is C−Q=−i(B−Q), and the other is
M−Q=(1+s)(1−i)(B−Q). This is an invertible real change of
the equation blocks, using the first to simplify the
second, and a permutation of variables. It preserves
mod-two degree.

Neither C nor B can be at an end of the gap in these
solutions, by the two support exclusions. Hence the
restriction with both marks there is clopen and contributes
twice to the sum. There is an odd degree with **exactly
one** of C,B in the gap, so a genuine right triangle of
this form exists, with its radial mark M beyond the missing
vertex. The same cancellation works before localization,
using the entire bridge in place of one gap. It does not
follow that the same triangle works for both restrictions,
or that the particular star of §7 carries this odd sum.

### A compact symmetric family crossing the same pocket

In fact the odd selection of §8 gives a stronger symmetric family.
Fix its extreme Q. Normalize by a translation and rotation to
the physical coordinates

    Q=0,    M=2b,    C=h−ia,    B=h+ia,    a>0,   0<h<b.

For **any compact real interval of t** there is a compact
connected family of these configurations projecting onto the
whole interval, with

    b−a = t(b−h).

Exactly one of C,B lies in the selected open support gap, and
the other is outside its closure. Which one is inside is constant
on the connected family. All four parameters are uniformly
separated. The odd degree assertion holds for this restriction
at every finite t.

To check the cuts use N=(−p,r) in this frame. From support at Q
one has a|r|≤hp and p>0. Consequently

    max(L(B),L(C)) ≤ 2hp < 2bp = L(M) ≤ W,

where L(T)=N·(Q−T). Neither B nor C can be on the opposite
support at any of these configurations. For compactness use
that one of C,B belongs to a fixed closed interval away from Q.
If b tends to zero then h tends to zero and the displayed
t equation forces a to vanish too. If a tends to zero with b
positive, C=B must join Q or M. Since h≤b the only possibility
is h=0, giving Q=C=B, again excluded by separation of the gap.
If h tends to zero with a positive, Q lies strictly inside CB,
contrary to extremality. If h tends to b then a tends to b,
giving a square. These checks prove uniform protection on a
compact t interval. They also keep the one-in-gap selection
clopen, including on the root closure.

For the degree use the three parameters of C,M,B with Q fixed
and three real tests. In the actual frame of M−Q require the
real coordinates of C,B to agree, their imaginary coordinates
to sum to zero, and b−a=t(b−h), taking h and a from C.
At t=1 the last equation says h=a. The first two tests and
this one are invertible linear combinations of the equations
B=iC and Im((1+i)C)=0 written in this frame, with h>0
and b>h. These are precisely the right-angle equations of §8
after eliminating k by the positive real coordinate of (1+i)C.
The multiplier for that elimination is 2h at roots. The
normalization by M−Q is continuous on a neighborhood of the
isolator and uses a rotation. Thus the mod-two degree is the
odd one just computed. Homotopy and clopen degree projection
give the assertions.

In particular take [−1,1]. The completions of the actual
segment CB are on the line QM at coordinates

    L₀=h−a=−(1−t)(b−h),      R₀=h+a=2b−(1+t)(b−h).

At t=1 the left completion is Q. At t=−1 the right completion
is M, giving a genuine right angle at M and a missing left
completion strictly beyond the supporting line at Q, hence
in the exterior. At t=0 the perpendicular diagonals agree
in length. On the open interval the left completion remains
strictly exterior and the right completion is strictly between
Q and M. No conclusion about which side of the curve contains
the right completion there is implied.

Take successively larger intervals [−j,j] and use nested
trimmings and Hausdorff subsequences as in §5. One connected
family covers every finite t with the same choice of inside
mark. Its closure in the marked points meets genuine centered
rhombi of both length labels. Indeed b→0 forces h→0. If a
does not vanish along such a sequence, a limit after choosing
a convergent frame puts Q in the interior of CB, impossible.
If a also vanishes this violates the fixed gap separation.
The previous exclusion of a→0 with b positive needs no bound
on t either. Hence h→b as |t| tends to infinity, with positive
a,b in the limit and b≠a by square exclusion. At positive
infinity b>a, at negative infinity b<a. At the limiting
rhombi the gap mark may move to an endpoint of the gap. The
stricter one-inside assertion is for finite t.

### Uniform estimates checked in Lean

[SupportKite](../SquarePeg/SupportKite.lean) cuts the actual curve at
Q=0 with inward depth the real part. It permits either endpoint
of a support face. The axis e varies, with |e|=1, and the
points are (h−ia)e, 2be, (h+ia)e. The equations are closed
and use only |C|≥δ>0, the weak parameter order and h≤b.
Either transverse mark in the chosen gap suffices for such
a δ since |C|=|B|. At a=0 the coincident C and B force M
to join them by the parameter order, impossible for h≤b.
At h=0 extremality forces C=0. Nonnegative depths for C,B
then imply Re e>0.

Compactness and square exclusion give one η>0 bounding
a,h,Re e and b−h+|b−a| below. For |b−a|≤b−h the two
errors in depth satisfy

    −Re(L₀e) + Re(M−R₀e) = 2(b−h) Re e ≥ η².

Each is nonnegative. The same η² is a lower bound for
Re M−max(Re C,Re B), since Re C+Re B=2h Re e.
The theorem applies to the entire set for this fixed curve,
support and δ. Its hypotheses do not include a connected
family or any hypothesis of radial monotonicity.

## 9. Exact test of the remaining implication at one extreme

The same extreme can support the full symmetric family for all
real t, with odd localized radial degree, even when **no square
touches that extreme**. Here is a positive Jordan polygon in
integer coordinates. Number vertices and outgoing edges from
zero, and wind back to the first vertex.

    Q=(0,0),   (25,−60),  (10,−14),   (5,−10),   (10,−6),
    (25,−2),  M=(20,0),   (10,6),    (5,10),    (10,14),   (1,8).

Use the negative real direction as N. The opposite support
gap runs from vertex 1 to vertex 5. Take 6≤a≤14 and set

    b=10,     h=5+(5/4)|a−10|,     C=(h,−a),     B=(h,a).

Then C traverses the two edges of the lower bend while B
traverses its reflection outside the gap. The order is
Q,C,M,B. The two ends are centered rhombi with opposite
longer diagonals. In the open interval the parameter

    t=(10−a)/(5−(5/4)|a−10|)

decreases continuously from positive infinity to negative
infinity. The equal diagonals occur at a=10, h=5, and
the two right openings are at a=70/9 and 110/9. The
midpoint and length equalities never occur together.

For the stronger no-square test at Q, intersect each edge
with the quarter-turned-back copy of every edge. The complete
nonzero list for C,iC on this curve is

    edges of C,iC       C
    0,6                 (300,−720)/61
    2,6                 (210,−390)/37
    3,7                 (70,−70)/9
    4,8                 (970,−530)/91
    4,9                 (590,−302)/53.

In every row (1+i)C misses the entire curve. Moreover the
open radial ray k(1+i)C, k>1, meets the positive arc from C
to iC only in the third row. There it crosses at vertex 6,
k=9/7. The first two equations iC=B on edges 3 and 7 are
transverse. For the radial intersection the incoming edge
is below and the outgoing edge above the ray. The local
mod-two degree is therefore one. Exactly one of C,B is
inside the support gap at this root.

The [rational checker](../tests/test_support_kite.py) verifies the table,
simplicity, orientation, the radial test and an actual square
elsewhere. In detail for the latter put

    P=V₃+(545/8733)(V₄−V₃),      H=(89870,45800)/8733.

Then P, P+H, P+(1+i)H, P+iH lie on edges 3,4,6,10.
This example concerns the geometric data and degree at the
one chosen support star only. It does not test the consequences
of excluding squares everywhere on the original curve.
