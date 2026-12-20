# Ordered upper encounters without a compact crossing assumption

**Conditional paper argument.** Use the distinct-tip hypotheses of
[the joined recut argument](2026-12-20-c4-joined.md). The
[formal scope](2026-12-20-c4-encounter.md) distinguishes the checked
passage implication from its paper inputs and refinements.
Here is the exact topological input. Write a<c<a+1 and use c₀
for the parameter of C. Work with a connected bounded family G,
relatively closed among genuine triples in the indicated lifts,

    d−1 < b < c₀ < d,
    (b,c₀,d) → (c,c,c) and (c,c,c+1).

All positions are on a positive Jordan parametrization Γ of period
one, except for missing vertices. Each G parent has D=0,B=1,C=i
in its own direct similarity frame, and P=1+i is interior. Use also
the relatively closed shifted DB projection H of F(a+1). It is a
connected barrier in the ordered strip approaching bottom and top
both at a+1. The projection is written (d,r+1) where d−1<r<d.
It gives a genuine second parent D,R,S with S=iR on the open
arc R→D, with P′=(1+i)R interior. Here and below the formulas
for R,S are in the G frame, while all comparisons of diameters and
distances are in physical coordinates. Let s∈(r,d) be the parameter
of S. It varies continuously on the incidence set by injectivity,
the inverse homeomorphism, and strict inequalities in a unit interval.

## 1. No clopen separation

Write r=(1−t)b+t c₀, 0≤t≤1. Put

    I = { (G parent,t) : (d,r+1)∈H },
    E = { (G parent,t) in I : s≥c₀ }.

These sets are closed relative to G times the interval. At t=0,
whenever there is an encounter, R=B and S=C. Conversely S=C
forces R=B by the rotation, hence t=0. All encounters at t=1
have s>c₀. Thus for every interior point of E in the sense
0<t<1 the order is

    d−1 < b < r < c₀ < s < d.

**Claim.** No partition of E into two relatively clopen parts
places all t=0 incidences in the first part and all t=1 incidences
in the second. This includes partitions with an empty part, so
both endpoint sets are nonempty.

Suppose there were such a partition E₀,E₁. In the metric space
G times the interval prescribe a scalar f to be −1 on

* t=0 and E₀,
* all incidences in I with s≤c₀,
* all points with |R−D|≥2 diam Γ([c₀,d]).

Prescribe f=+1 on t=1 and E₁. The prescriptions are on disjoint
closed subsets. Indeed for t=1 and also everywhere on E,

    |R−D| ≤ diam Γ([c₀,d]),

by R=C in the first case and |R−D|=|S−D| in the second. The
diameter is positive and continuous by linear reparametrization.
Extend f continuously by the normalized difference of distances
to the two prescribed closed sets.

On each G parent the scalar test f=0 has signed degree +1 in t.
Let K be the relative closure in the strip of (d,r+1) over all
these zeros. It is disjoint from H. In fact any genuine limit of
the projected pair has |R−D| bounded below. Pass to a subsequence
of the bounded real parameters and t. If the parent triangle tends
to zero, all three parameters agree modulo one in the limit.
Either c₀−b→0 and R converges to the same point, or c₀−b→1
and d−c₀→0, in which case the diameter cutoff forces |R−D|→0
as well. Both are impossible. Thus the limit parent is genuine
and in G, so the limit root has f=0 and cannot be in I.

Apply [strip access](2026-12-19-c4-strip-access.md) to H
avoiding K, exactly as in the joined recut proof. Only the
barrier H needs the small-collar partitions, since the
horizontal links can avoid the entire other trace at a fixed
seam by using its compactness there. We obtain a path from
bottom a+1 to top a+1, with open part inside the strip missing
K. Close around the right outside the strip. In horizontal-gap
coordinates the resulting winding weight on K is zero near
top c and −1 near bottom c+1. This follows by deforming the
path to the vertical segment when evaluating at those boundary
points. The endpoint values hold on neighborhoods by compactness.

Weight the scalar degree by that winding at (d,r+1). It is
locally constant on G by excision. Indeed on each compact
fiber there are finitely many weights, its clopen parts have
isolators and the same isolators and weights work nearby by
continuity and compactness of the t interval. At the first
limit all projections converge uniformly to top c. At the
second they converge uniformly to bottom c+1. The weights
would give degrees 0 and −1 on the connected G, impossible.

## 2. Consequences and limits

Every continuous scalar on E with strict opposite signs at
the two endpoint sets vanishes at a genuine interior encounter
in the strict order displayed above. More generally a locally
constant quantity fixed on E at t=0 can be required to keep
that value throughout the test, since its chosen part is
clopen and contains the entire initial set. Likewise several
such fixed labels at both ends can be imposed. A continuous
image with the two endpoint sets mapped to single points
contains a continuum joining them if that image is compact
metric. Indeed distinct components of a compact metric space
are separated by clopens. Without closedness apply this only
to a compact closure, which may supply limiting points with no
genuine parent. No compact connected family or nonzero
intersection multiplicity follows here.

In particular the [three angular tests](../SquarePeg/EncounterAxis.lean)
for the intervals on the ray DP cut by Q=P/2 and P now admit
strictly ordered genuine witnesses. The reflected statement
holds with the lower barrier, interchanging B,C and reversing
parameter. Neither the three witnesses nor the upper and lower
encounters have to use a single G parent.

## 3. A missing-point segment through one of the two interlaced marks

Now assume the angular calibrations of the two parents. In
particular around the missing point the D→B, B→C, C→D arcs
closed by their chords have indices 0,1,0, respectively,
and the B→C arc closed by its chord has index zero at D.
The analogous statements hold in the second frame.

There is an ordered proper encounter

    D, B, R, C, S    in cyclic traversal,    S=iR,

in which **R or C belongs to the open straight segment PP′**.
These are points of the curve between two strictly interior
points. The result excludes a family on which the entire
segment stays in Ω. It does not assert that both marks are on
one such segment.

Use degrees for angles. On E define continuous arguments

    α=arg R,          β=arg(R−P),         γ=arg(R−Q),
    Q=(1+i)/2.

Read α along B→R about
D and β along that arc about P. They start at 0,−90 on t=0
and end at 90,180 on t=1. For γ read the argument δ₂ of
(C−P′)/R in the second frame on its D→C traversal, starting
at −135 at D. It is 180 at t=0 and −90 at t=1 by the
indices. Since

    (C−P′)/R=−(1+i)(R−Q)/R,

we can take γ=δ₂+α−225, with endpoint values −45 and −225.
All lifts are jointly continuous by continuation on the
indicated compact parameter intervals normalized to [0,1].
R≠Q because otherwise P′=C.

Form the two real angles

    F_R=β−α+90,       F_C=−45−γ.

They lift the arguments of (R−P)/(R−P′) and (C−P)/(C−P′)
respectively. Both start at 0 and end at 180. Either angle
equal to 180 gives the asserted segment incidence. To
handle the equality already present at t=1, put ρ=|R| and

    h(ρ)=45+arccos(min(ρ,1/ρ)/√2).

Write z=R/(1+i), so |z|=ρ/√2 with argument η=α−45.
The two ratios have arguments of

    i(1−1/z),        −i/(z−1/2),

respectively. If α=h(ρ), then sin η>0 and at least one
of these quantities is negative real. Indeed the first is
negative real for cos η=ρ/√2 when ρ≤1, and the second for
cos η=1/(√2ρ) when ρ≥1. Thus this equality also gives an
incidence, regardless of the sheets of F_R,F_C.

If no proper encounter has an incidence, take the subset

    F_R<180,     F_C<180,     α<h(ρ).

It is open in E and includes all t=0. All boundary equalities
are impossible on 0<t<1. Nor can these inequalities hold
near a t=1 point. There the first two angles are close to 180,
hence both displayed complex numbers have positive imaginary
part when the inequalities hold. This gives

    cos η < ρ/√2,       cos η < 1/(√2ρ).

Since η is then near 45, necessarily α>h(ρ), a contradiction.
Thus the subset is also closed and separates the endpoint
sets, contrary to §1. Coincident R,C occur only at t=1.

As a check on what is being excluded, the trial path R on the
unit arc from 1 to i has no such proper crossing. Its β ends
at −180 and γ ends at 135, violating both endpoint tests. The missing
angular calibrations are essential to the argument.

## 4. A sharper placement on that segment

In fact one can require one of the two strict alternatives

    R∈open PP′     and     |PR| < |RP′| = |DR|,
    C∈open PP′     and     |P′C| < |CP| = |DC|.

This strengthens §3 and also gives an independent proof. Consider

    z=R/(1+i),    w=(R−P)/(R−Q)=(z−1)/(z−1/2),    δ=β−γ.

Here δ is a lift of arg w, taking values −45 at t=0 and
405 at t=1. Compare with the continuous angle

    H(w)=arccos(min(|w|/2,1/|w|)) ∈ [45,90).

By §1 some strict ordered encounter has δ=H(w). In particular
Im w>0. Put s=|w|. Equality s=√2 would give w=1+i, hence R=C,
impossible at an interior encounter.

For s<√2 the comparison gives Re w=s²/2, hence |w−1|=1
and Re w<1. Since z=1/2−1/(2(w−1)), we have
|z−1/2|=1/2, Im z>0, Re z>1/2. Thus

    P=(1−iλ)R,     P′=(1+i)R,     0<λ<1,

since 1/z has real part 1 and imaginary part −Im z/Re z.
This is the first alternative.

For s>√2 the comparison gives Re w=1 and Im w>1. Thus
z=1/2+iλ/2 with 0<λ<1. Now P′=−λ+i, C=i, P=1+i,
giving the second alternative. In either case the smaller
triangle's missing point lies on the extension of a side
of the larger triangle's completed square. The extension
is strictly shorter than that side.

## 5. Both halves of a diagonal and a second circumcircle

Each incidence of §4 has a useful metric description. The same
test with δ=360−H(w) has a proper solution too, by the endpoint
values −45,405. In that test Im w<0, and equality s=√2 would give
R=B. The geometry below applies to both tests. There are two
witnesses and they need not share a parent.

Allow the following normalization after selecting a witness.
If s<√2 interchange the two triangles, reflect and reverse
parameter order, putting the old second triangle first.
Explicitly send positions Z to conjugate(Z/S), so that
(D,S,R,C,B) become (0,1,i,1/conjugate R,i/conjugate R)
in the sense of the labels (D,B,C,R,S). This preserves the
interlaced traversal order in the new positive parametrization.
The new w is 2/conjugate w by direct substitution. Hence the
sign of Im w is preserved and its modulus becomes greater
than √2. No further barrier is invoked after normalization.

Now Re w=1. Thus in both cases, writing λ positive for the
first test and negative for the second,

    −1<λ<1,    λ≠0,
    R=(1−λ)/2+i(1+λ)/2,    S=iR,    P′=−λ+i.

The ratio of the two physical leg lengths is

    |DR|/|DB| = sqrt((1+λ²)/2) ∈ (1/√2,1).

The actual R lies on the **open straight diagonal BC**, on
the C half for the first test, on the B half for the second.
In particular R lies simultaneously on the traversal arc B→C
and this segment. The actual C belongs to the circumcircle of
D,R,S, since C−R=(1−λ)(−1+i)/2 and C−S=(1+λ)(1+i)/2
are perpendicular. The two corresponding length ratios are

    |CR|/|CB|=(1−λ)/2,       |CS|/|CB|=(1+λ)/2.

The actual four marks D,R,C,S have perpendicular opposite
angles at D and C. Their cyclic order on the circumcircle
agrees with their order on Γ, as the two angles intercept
the chord RS from opposite sides. The diametrically opposite
point to C on this circle is −λ, which is on DB for λ<0
and on its backward extension for λ>0. This last point need
not be on Γ. For λ>0 the two missing vertices flank C, and
for λ<0 the shorter triangle's missing vertex is on open CP.

A useful falsification of any shortcut using only this placement
is λ=1/2. The actual list 0,1,(1+3i)/4,i,(−3+i)/4 has no
four-point square. Indeed for a four-point square there must
be two disjoint equal-sum pairs. The ten sums of distinct pairs
are all different, directly by their real and imaginary parts.
This tests only the placement and does not model the global
winding or barrier hypotheses.

## 6. A single pair of angular sheets through the placement test

Use the original frames before any reflection. On the closed
relative subset

    H(w) ≤ δ ≤ 360−H(w)

the two placement tests can be joined in the same clopen sense.
In fact there is **one pair** of integer sheets m,n for which
the two boundary sets admit no relative clopen separation
within this subset and these sheets.

To verify the domain, its inequalities imply Re w≤1 and
Re w≤|w|²/2. Equivalently,

    Re z≥1/2,    |z−1/2|≤1/2.

The four points 1/2,1,(1±i)/2 in the z plane are all excluded
in the tested subset by Q, P, or the strict endpoint conditions.
Thus 0<arg R<90 modulo 360, and the formulas

    α=45+Arg z+360m,
    β=225+Arg(1−z)+360n,
    γ=45+Arg(z−1/2)+360n

define locally constant integers using principal angles.
Indeed the last two integer sheets agree because the principal
difference 180+Arg(1−z)−Arg(z−1/2) lies strictly between
0 and 360 and so does δ.

If every pair admitted a separating partition, take the union
of their first parts and of their second parts. This is a
clopen partition on the subset since sheets are locally
constant there. Extend the two colors to the rest of E by
assigning the first color below H and the second above
360−H. This separates the endpoint sets of §1, impossible.
The same argument can keep any further locally constant label
on this subset. In particular all intermediate tests

    δ=(1−v) H(w)+v(360−H(w)),    0≤v≤1,

are realized on those fixed sheets. No continuity of a
single-valued choice of witnesses in v has been established.

The case m≠0 forces a geometric alternative. In this case
the three actual arcs B→R, R→C and C→S, closed individually
by their chords, have windings m,−m,m respectively at D.
For B→R and R→C this follows directly from the first lift
and its endpoint values at B,C. For C→S use the fact that
the angular change on R→S is exactly 90 by the second
triangle. Since the principal direction of R is strictly
between 0 and 90 all three chord closures are unambiguous.
Thus D is strictly inside each of three arc hulls with
disjoint arc interiors. This does not yet exclude such a
parent or force m=0 on the passage.

When m=0 either n≥0 or n≤−1, on the same fixed sheet through
all these intermediate tests. In the first case P and P′ lie
strictly inside the hulls of B→R and R→C respectively. In the
second case P and P′ lie strictly inside the hulls of R→C and
C→S respectively. In particular one of the two interior points
has a strict radial extension on R→C throughout this choice
of tests, in the pointwise sense of existence on each parent.

Indeed put θ=α−45 and recall δ₂=γ−α+225 for the second frame.
The bounds on z give |θ|<45, |Arg(1−z)|<90 and
|Arg(z−1/2)−θ|<90. For the last bound use that z and z−1/2
have imaginary parts of equal sign, real parts nonnegative
and Re z positive. Thus β and δ₂ are both in

    (135+360n,315+360n).

For n≥0 the angular changes on B→R about P and on R→C about
P′ are β+90 and δ₂+90. For n≤−1 use the changes 180−β and
180−δ₂ on the other two arcs. Each chosen change exceeds 225.
Both tested endpoints are inside the open disk centered at D
through the corresponding missing point, since 1/√2<|R|<√2
on this domain. This follows from |z| between 1/2 and 1,
strict by exclusion of the two real extreme points. Thus each
straight closing chord avoids that point and its outward radial
ray. The angular change gives positive closed winding and an
actual arc hit strictly beyond the missing point.

Compare the [adjacent hull calculation](2026-12-20-c4-level.md#adjacent-arc-hulls). It uses the
original frames, which need not coincide with the two separate
size normalizations in §5.

## 7. A signed contact on the smaller side

At the **second** placement in §5, use the original frame and
assume the fixed sheets m,n of §6. There is a further dichotomy.
If m≠2n+1, then the open arc R→C meets the open segment PP′
with signed crossing number 2n+1−m up to orientation, and
the complementary arc also meets it with opposite nonzero
count. In particular there are two additional distinct actual
vertices on this segment whenever m is even. In the size
normalization, both are strictly between the two missing points
on the single side CP of the larger completed square. If
m=2n+1, the three disjoint-arc hull conclusion of §6 applies
with an odd number of turns.

Indeed let K be the index function of the actual arc R→C
closed by straight CR. In the first frame the change of
bearing about P along the actual arc is 180−β, giving

    K(P)=−n.

In the second frame the change about P′ is δ₂+90, giving

    K(P′)=1+n−m.

Use the principal bounds of §6, with δ₂ shifted by −360m
in the general case. For example the actual changes differ
from these whole turns by angles in (−135,45), which the
straight chord removes. Both chords are clear of the probes
by the strict disk bounds. The chord CR is disjoint even
from the entire segment PP′ at this placement. In the size
normalization λ<0 the segment lies at height one and does
not include C. The chord has only C at that height. The
possible reflection and exchange preserve disjointness of
these two segments. Moving the probe from P to P′ thus gives
the stated signed count against the actual arc by the
endpoint winding difference. The full curve has index one
at both interior points, so the complementary signed count
is the negative. The actual extra vertices differ from all
five original ones by their coordinates in §5.

## Punctured parameter check on the exceptional parity

Use z=R/(1+i), w=(z−1)/(z−1/2), z=(w−2)/(2(w−1)).
The following is a path of normalized positions only, with the required
three endpoint arguments. It tests attempts to eliminate the exceptional
case by continuity of α,β,γ alone. It does not realize actual parents.

Take a fixed r between √2 and 2, for example 1.6. In w coordinates
move radially outward at −45° from 1−i to modulus r. Rotate positively
on this circle to 360°, then insert one clockwise loop around w=1,
using the positive real segment from r to 1+ε and back and a circle of
radius ε<0.1. Also insert a positive loop about w=2, using the segment
from r to 2−ε and back and the circle of radius ε. Continue the original positive rotation to 405° and
return radially to 1+i. The inserted loops, their approaches, and the two
radial legs all miss the placement region H≤δ≤360−H (on the two
radial legs δ equals −45 and 405). Thus this path has only one
placement passage. It avoids w=0,1,2 and has no extra endpoint
coincidences.

Before the inserted loops, on the passage, arg(w−1) lies in [90,270]
and arg(w−2) lies in (90,270) modulo 360. Use continuous lifts begun
at −90 and −135 respectively. Their ranges on the passage are [90,270]
and (−270,−90). Since α=45+arg(w−2)−arg(w−1), it follows that
m=−1 by the strict 0 to 90 principal bound. Also
β=−135+δ−arg(w−1), so at δ=180 we have β=−135 and n=−1.
Hence m=2n+1 throughout the placement passage. The net shifts in
arg(w−1), arg(w−2), δ are 180,270,450 respectively (the inserted loops
subtract 360 from the first and add 360 to the second).
Consequently α,β,γ have the required changes 90,270,−180.

Even the forbidden placements R=−1 and R=−i are avoided as their w
values are 1.4±0.2i, off all these pieces.
