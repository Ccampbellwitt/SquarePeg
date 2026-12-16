# Direct support tests for a pair of exterior limits

This note gives a direct alternative to the signed splitting used in
[the exposure argument](2026-12-16-c4-exposure-marks.md) and
[the one-end hull argument](2026-12-16-c4-acute-hull.md).
The geometric implication here is verified in Lean.
Its inputs from the [exact selector](2026-12-16-c4-exact-selector.md)
and from the topology of a Jordan exterior remain paper arguments.

## Statement and conventions

Let Γ be continuous and one-periodic, injective on intervals of
length less than one. Work on one connected parameter space of
genuine configurations, with continuous real lifts

    b < c < d < b+1,      B=Γ(b),   C=Γ(c),   D=Γ(d).

The missing point P is continuous and off Γ, and

    B=P+i(C−P),           D=C+i(C−P).

Use a **single** continuous real chart χ(X,Y), in turns, lifting
the bearing of Y−X divided by the circle value α(X). The domain
consists of distinct pairs with X in a set containing Γ and all P,
and Y on Γ. The paper application uses the closed exterior as this
set. Lean does not need a global choice of angle for α itself.
Require the relative turn of the arc Γ([b,c]) against its chord
about P to be nontrivial for every parent. In particular P misses
the closing chord. Let x,y be fixed integers with

    x=χ(P,B)−χ(P,D)−χ(C,B)+χ(C,D),
    y=χ(P,D)−χ(P,C)−χ(B,D)+χ(B,C).

Use the access readings

    R=χ(P,D)−χ(C,D)+1/8,       S=χ(P,D)−χ(B,D)−1/8.

**One end.** If (b,c,d) tends to (A,A,A) on a sequence and R tends
to zero there, then x=0 or y=0. The lifts need no a priori bounds.

**Two ends.** Assume x+y≠0. Let one sequence have (b,c,d) tending
to (A,A,A) and another have (b,c,d) tending to (H,H,H+1). Suppose
R on the first and S on the second tend to a common integer r.
Then r=0, |H−A|<1, and x=0 or y=0. Every supporting point of Γ
different from both limiting tips occurs as D, on this family.
The limits A and H may agree. In the exact diagonal alternative
x+y=−1, the only possibilities are (−1,0) and (0,−1).

## Why a support fixes an integer

For a fixed real z let W and Z be the actual curve points obtained
by clamping z to [d−1,b] and to [c,d], respectively. Write

    F(z)=χ(P,W)−χ(C,W)−R,
    G(z)=χ(P,Z)−χ(B,Z)−S.

These are real lifts of the arguments of (W−P)/(W−C) and
(Z−P)/(Z−B). At D the two complex ratios are 1−i and 1+i.
The endpoints on the first arc give −1/8 and x−1/8, in order.
On the second they give 1/8−y and 1/8. A half-integer reading
therefore requires the parameter z to be strictly inside the actual
arc and puts Γ(z) on open PC or open PB.

The relative turn about P forces a hit of every open ray from P by
the arc or its chord. Thus for every nonzero linear functional some
point of Γ([b,c]) has value strictly above the value at P. A chord
hit can be replaced by an endpoint for this comparison. The same
strict improvement holds at every point of open PC and open PB.
Consequently, at a **supporting** Γ(z) neither clamped angle can ever
take a half-integer value. Each has a constant nearest integer by
connectedness. This step allows multiple and nonisolated contacts.

## Removing the access number

Choose any supporting point different from the two tips. Such a
point exists. Use a nonzero projection taking equal values at the
two tips, with sign chosen so that one P has at least this value.
The strict improvement just proved makes the maximum larger.
Take its lift z in (A−1,A). At the first end W is eventually Γ(z).
Since P and C tend to Γ(A), continuity of χ at this remote pair
gives F(z) → −r. There is no evaluation of χ on the diagonal.

At the second end F(z) tends to −1/8 if z<H and to x−1/8 if z>H.
Equality z=H is excluded. In the latter case constancy of the
nearest integer gives −r=x. Take the representative w of the **same**
supporting point in (H,H+1). Then w≤z<A, so G(w) tends to 1/8−y
at the first end and to −r at the second. This gives y=r and
contradicts x+y≠0. Thus z<H and r=0.

Also H<z+1. Indeed, equality is excluded by the choice of support.
If z+1<H, this representative lies strictly between A and H.
The nearest integers of F(z+1) at the two ends are x and 0,
and those of G(z+1) are 0 and −y. That would force x=y=0.
We have z<H<z+1 and A<z+1<H+1, so the tip span is strictly
less than one and some genuine d equals z+1. This proves
the assertion for every support off the tips.

## The one-end exclusion

Assume both x and y nonzero. For any z<A with z≠A−1 and some
b<z, the first end has F(z) tending to 0 or −1/8. A parent with
b<z gives x−1/8. An intermediate half-turn now forces Γ(z) on
open PC at a parent with z<b<c. Similarly if z>A and some c>z,
the limiting G(z) is 1/8 and the other reading is 1/8−y. This
forces Γ(z) on open PB at a parent with b<c<z.

In particular every b>A−1 and every c<A+1. A violation would put
all points of an open period strictly behind the curve in every
projection. A nonconstant projection and its negative cannot both
have all maxima at the omitted point. Writing m=inf b, M=sup c,
we have m≤A≤M and m<M. For m<z<A the forced strict improvement is
available already on [z,M], and for A<z<M it is available on [m,z].

If M−m≥1, every point apart from at most Γ(A) and Γ(m) has an
interior representative with a strict improvement. Use a nonzero
projection equal at these two images and its negative. Both extrema
must be attained there, which would make the projection constant,
contradicting the strict improvements.

If M−m<1, every projection has its maximum on both [m,A] and [A,M].
For example, maximize first on [m+ε,M] for small positive ε. No
maximizer there can lie below A, and continuity then recovers m.
The reversed argument gives the other interval. Choose a farthest
point from Γ(A) on the full arc and project along its outward radius.
This projection has a unique maximizing image by the disk inequality,
and hence a unique maximizing parameter by injectivity. That parameter
would have to be A, contradicting the positive radius. This also
handles A=m and A=M.

## Verification and scope

* [HullFrame](../SquarePeg/HullFrame.lean) defines the genuine
  configurations and proves `Frame.one_zero`.
  [HullChart](../SquarePeg/HullChart.lean),
  [ChordEighth](../SquarePeg/ChordEighth.lean) and
  [ClampedChord](../SquarePeg/ClampedChord.lean) give the two
  normalized lifts and the open segment test.
* [HullWindow](../SquarePeg/HullWindow.lean),
  [HullCoverage](../SquarePeg/HullCoverage.lean) and
  [HullExclusion](../SquarePeg/HullExclusion.lean) prove actual
  parameter coverage and the periodic bounds.
  [HullArc](../SquarePeg/HullArc.lean),
  [HullTail](../SquarePeg/HullTail.lean),
  [HullSpan](../SquarePeg/HullSpan.lean) and
  [HullPeriod](../SquarePeg/HullPeriod.lean) prove the projection
  arguments with both endpoint cases.
* [HullSupport](../SquarePeg/HullSupport.lean),
  [HullHalf](../SquarePeg/HullHalf.lean),
  [HullLocked](../SquarePeg/HullLocked.lean) and
  [HullEnds](../SquarePeg/HullEnds.lean) handle the support,
  half-integer and limit comparisons.
  [HullAccess](../SquarePeg/HullAccess.lean) proves
  `Frame.access_zero` and `Frame.support_D`.
* [SupportReading](../SquarePeg/SupportReading.lean) separately checks
  cancellation of the chord lift at D from two acute support readings,
  their supporting semicircles and the integral lift discrepancies.
  [HullProjection](../SquarePeg/HullProjection.lean) proves the
  projected width and midpoint bounds from the support readings
  in [the exposure proof](2026-12-16-c4-exposure-marks.md).

The common access limit is supplied on paper by k_D=0 and the
specified diagonal end patterns. Existence and selection of the
families and their coherent lifts are outside these Lean statements.
A zero label permits cancelling pairs of crossings. A common
right vertex leaves both acute endpoints undetermined. C4 and
ROOT remain open.
