# Exposure for the acute terms of the exact selector

Assume a positively oriented square-free Jordan curve Γ of period one.
Use the [exact selector](2026-12-16-c4-exact-selector.md) and
[the signed phase calculation](2026-12-16-c4-exterior-vector.md)
with its nested compact connected exhaustion. Throughout, P is
exterior and C,D,B are actual in that positive cyclic order, with
B=P+i(C−P) and D=C+i(C−P). All angles are in turns. Put

    p=χ(P,B)−χ(P,C)−1/4,   v=χ(D,C)−χ(D,B)−1/4,   t=p+v=x+y,
    q=χ(P,D)−χ(P,C)−1/8,   U_C=χ(P,B)−χ(C,D),
    U_D=U_C+g(C,D),        U_B=U_C+g(C,B).

Here g denotes forward parameter gap and x,y are the two signed
crossing labels in [the positive-order calculation](2026-12-16-c4-exterior-positive.md)
§5. Use real lifts c<d<b<c+1 where indicated. These arguments
are on paper except for the specific Lean results listed below.

A C contribution at level n means a connected union of genuine positive
exterior families at t=0, with two collapsing sequences whose limiting
U_C integers l,h satisfy l≤n<h. Fix a subsequence giving actual limiting
tips and long-gap types on both sequences. No assumption of monotonicity
of any individual angle or parameter is made. Use the same p,q,v,x,y
on the full connected union, with k_D=k_P=−p.

* If (p,q)≠(0,0), necessarily l=n=p and h=p+1. The lower end has C→D
  long and the upper end B→C long. The limits of (U_C,U_D,U_B) are
  (p,p+1,p+1) and (p+1,p+1,p+1).
* The B statement exchanges roles by reflection as below. In particular
  n=p for B too.
* The argument uses no vanishing assumption for other degrees.

## Readings of supports and lift differences

Assume (p,q)≠(0,0) through the reflection argument. Then P is
strictly interior to the convex hull H of Γ. Indeed if p≠0 the
loop B→C closed by CB has nonzero index k_P at P, while if q≠0
the loop C→D closed by DC has index q there. Either index suffices.
Choose any global support mark S away from the two limiting tips and
use parameter zero there, with the positive direction on the curve.
Such marks exist by two-dimensionality of H.

For clarity, the exterior angle α(P) admits a real lift λ on the
open exterior inside int H, agreeing at Γ except S with the parameter
in (0,1). To see this take the semicircle argument of S−P, subtract
χ(P,S), and adjust by a single integer. This extends in H intersected with the closed exterior to the
allowed boundary positions except S, and the additive adjustment
exists by connectedness of Γ minus S. Consequently

    c = λ(P)+U_C,   d = c+g(C,D),    b = c+g(C,B)

are real lifts of C,D,B on the whole family. At the two ends c has
floor l,h respectively, eventually. Thus C reaches every such S.
The positive D→B arc closed by BD has index zero at C when C=S
by the supporting half-plane. Its index is constant because C avoids
this loop. Hence x=p−q, y=q−p by t=0 and the signed formulas
in the positive-order calculation §5. Similarly the index of C→D closed by DC
at B is q−y=p.

If p≠0 then D and B can never be support marks by their two nonzero
indices. Hence the floors of d and b are constant. The three limiting
floor patterns, writing a for the limiting U_C integer, are

    (a,a,a)       B→C long,
    (a,a,a+1)     D→B long,
    (a,a+1,a+1)   C→D long.

The two ends must therefore have h=l+1, lower C→D long and upper
B→C long.

## The floor split and exact level

Consider Y on the open segment PB in the open positive arc C→D.
Its signed fiber degree is y up to sign, and the degree in each
fixed floor of the real parameter η in (c,d) is constant. Indeed
Y lies strictly inside H, so cannot hit S. On compact stages all
incidences avoid the four parameter endpoints. Use local excision
as in [the support argument](2026-12-16-c4-exposure-marks.md). This applies also for total degree zero.

For p=0, q≠0, the total y=q is nonzero. Near either collapse the
only possible floors of η are a or a+1, and only a if C→D is not
long. A common nonzero floor therefore forces h=l+1 and lower C→D
long. For all cases so far, the lower portion at floor l has zero
signed degree because it is absent at the upper end. At the lower
end split C→D at its remote midpoint. All Y approach the collapse
tip, so floor l is precisely the C portion. By [the access comparison](2026-12-16-c4-exterior-access.md)
applied to the shrinking exterior B→P path closed by PB, with
the remote midpoint having zero index, this gives

    0 = n_B^C = lim [χ(P,C)−χ(B,C)−1/8].

The differences of lifts give n_B^D−n_B^C=y. At the lower end
g(C,B) tends to one so n_B^D=l−p+q+v. Since v=−p and y=q−p,
we obtain l=p as claimed.

It remains to exclude an upper C→D or D→B long when p=0, q≠0.
For upper C→D long the floor h+1 portion near D would have
zero degree by absence at the lower end. This gives n_B^D=0
at the upper end. But there n_B^D=h+q=1+q, so the only
possibility is q=−1. In fact the X hits of PC on D→B have
nonzero degree x=−q and miss S as well. At the lower end
all X have parameter in (d,b) with floor l+1, while upper
C→D long puts all in floor h+1, impossible. If upper D→B
is long, its B portion similarly has zero degree in floor h+1,
giving n_C^B=0 there. Yet n_C^B=n_C^D+x=h+q−q=1.
This leaves only B→C long.

## Reflection

Reverse parameter and conjugate all positions, exchanging C and B.
With χ' equal to the transported negative lift, p'=p, q'=p−q,
v'=v, and U'_C=1+p−v−U_B by swap. Thus a B contribution at n
transforms to C at p−v−n, using a complementary cut target if
necessary. Since p−v=2p, the same level assertion follows. The
lower U_B end has B→C long and the upper D→B long. The vectors
are (p,p,p) and (p,p,p+1) respectively.

## The full signed balance on each orbit

There is no need to drop the acute terms when selecting an orbit.
Group all signed localized cut degrees by the state s in this table.

    C (t=0):    (w,−p),       coefficient  (−1)^x,
    B (t=0):    (w−1,−p),     coefficient −(−1)^x,
    D (t=−1):   (p,w),        coefficient  (−1)^x.

Here U(p,w)=(w−1,−p), w=n−p on the corresponding cut, and x is the actual signed
missing-side label of the positive-order calculation §5. Let J(s) be the integer
sum including these coefficients. All sums are finite by compactness.
For every four-point U orbit O one has

    Σ_{s in O} J(s) = 0.

Use [the alternating orientation](2026-12-16-c4-signed-selector.md) on the grid. Give each arrow the displayed coefficient times the indicator
of O, and additionally multiply by (−1)^j on root j. At each square
the signed incoming and outgoing sums agree. In positive order opposite
D arrows agree because x repeats and the states are related by U².
At t=0 the x label is unchanged on rotation since (x,y) changes to
(−y,−x). In the uncorrected state (p,w) write f for the indicator of O.
After removing the common sign (−1)^(x+j) the outgoing minus incoming
sum at j is

    f(w,−p) − f(w−1,−p) + f(p,w) − f(−p−1,−w),

zero by U invariance. In mixed order 0,2,1,3 the two allowed roots
have x₂=−1−y₁=x₁−1−T₁ by the positive-order calculation §5. At T₁=0 the arrows
1→2, 1→0, 2→0 have equal orbit indicator and respective signed
coefficients −,+,− times (−1)^x₁. At T₁=−1 the arrows 2→3,
2→1, 1→3 have respective coefficients +,−,− times (−1)^x₁
and equal orbit indicator. This verifies every vertex, and
all remaining cases are empty.

On the full ordered grid weight each square by the sum over arrows
of these coefficients times [gap>h]−[backward]. Incidence balance
ensures invariance under changing the linearization. The weight
vanishes near collapse. Rotation reverses the weight, compensating
for reversal of the orientation on the four parameters since the
complex square residual transformation preserves orientation.
At the initial ellipse the C and B states are in a common orbit.
Each type has a constant gap indicator, so alternating summation kills
that part. The backward C occurs at j=3, and backward B at j=1,2,3
using the geometric listing. The C and B backward sums therefore
cancel. There are no weighted D arrows. The terminal square set is
empty. The signed boundary formula on the grid gives the sum of
rooted cut degrees with their coefficients multiplied by four. Indeed
rotation from root j to root zero changes the degree orientation
by exactly (−1)^j. The exterior transfer has identical orientation
for each head, since it uses the same two complex residuals and
the increasing gap at the head. Dividing by four proves the formula.

For at least one O the two alternating pairs have opposite odd
signed totals. Indeed the exact selector applies to arbitrary f with
f(U s)=1−f(s) mod two, and gives odd sum over the terms selected by f in the
three displayed rows. Thus some O has odd selected sum, and its
other pair has the opposite signed total by the preceding identity.
This forces two adjacent occupied states. It does not necessarily
force two distinct connected parent families since a single family
may have more than one cut.

In particular if all individual D degrees at t=−1 vanish, the
possible acute states lie on the union of the lines

    (a,0),      (0,−p),      (−1,−p).

The first line is for p=q=0 and the other two use n=p.
Every orbit meeting these lines has the form

    O_r = ((r,0),(−1,−r),(−1−r,1),(0,r+1)),

with O_0=O_(−1), and all other O_r distinct. In a noncore orbit
r≠0,−1, the third state is absent. Consequently an odd orbit there
forces one of C at n=r or B at n=r+1 with p=q=0, paired with one
of B at p=n=r or C at p=n=−1−r. These have different nonzero
versus zero p and hence lie in distinct families. In the core
there is an algebraic obstruction to inferring vanishing of all
acute degrees from the selector identities alone. Equal signed
unit contributions C and B at p=q=x=t=n=0, all else zero, satisfy
both signed and mod-two orbit identities. They even give the
required mod-two value for any balanced choice of arrow weights
depending only on these chart data, since on the ellipse the
initial weight is the sum of exactly these two arrow indicators.
Realizability by a Jordan curve remains a separate question.

## Reading the actual long gap in every acute state

At a state (w,−p) the complete acute part of J is the sum of

    (−1)^x [I_C(n) − I_B(n+1)],      n=p+w,

over t=0 and remaining integer labels. Here I_A(k) is the signed
cut at U_A=k+1/3. For each fixed set of labels this difference is
the boundary charge of the single collapse class

    B→C long,      U_C=U_D=U_B→n+1.

Indeed on a sufficiently small cutoff face, [U_C>n+1/3] minus
[U_B>n+1+1/3] is exactly the indicator of that class, using the
three limiting patterns. This works uniformly even without a global
bound on lift integers. All lift values on a sufficiently small
face lie uniformly near integers, and g(C,B) is uniformly near
zero or one. For rigor as a degree statement, on any clopen of
the compact truncated genuine solutions use the two scalar tests
U_C−n−1/3 and U_B−n−1−1/3 with the same two complex residuals.
If that clopen misses the indicated class on its cutoff face then
the scalar tests have the same strict sign there pointwise, so
linear interpolation has no boundary root and the two localized
degrees agree. If the face has only that class, both scalar tests
have fixed strict signs there and each has zero degree by deformation
to a constant of the corresponding sign. The same applies to an
empty face. Thus every clopen carrying nonzero difference meets
both this class and another. The nested choice in the signed phase calculation
applies to this additive difference, retaining a point of one of
the two compact cuts and witnesses of both kinds at every stage.
Each lift is bounded on the resulting connected union, so the
second class can be fixed by a subsequence. No path along the
solution set or transversality is required.

This makes the core case concrete. When D gives zero contribution
at each state in the core, one acute state in each row is occupied,
provided this orbit has odd selected sum. The columns below pair each state with
its exact (p, B→C-long level) reading.

    (0,0)    (0,1)          or   (−1,1)    (−1,−1)
    (−1,0)   (0,0)          or   (0,1)     (−1,0).

The [common interval exclusion](2026-12-16-c4-outer-gap.md)
applies at every such B→C-long end with p=q=0. In particular
x=y=0 there and throughout its connected family. The two readings
p=0 in the table allow nonzero q, in which case the earlier
acute floor comparison still applies.

When both p=0 readings occur they force the two distinct long-gap
levels 1 and 0. If they occur in a common connected component of
the genuine t=0 solution space this also forces genuine D coverage,
even if the total D degree at that level vanishes. To use compact
connectedness as in the probe proof, one may instead assume they
belong to a common nested exhaustion, or distinguish equivalence
classes under joining by compact connected genuine subsets.
Indeed U_D tends to 0 and 1 along the two sequences, and probe
correction to the phase measured at any interior point leaves
these limits unchanged. The intermediate-value assertion only
requires connectedness of the union on which the corrected lift
is defined.

When both p=−1 readings occur they cannot belong to the same
connected solution component. With p nonzero the previous level
theorem permits only the B cut at (−1,1) and only the C cut
at (0,1). Hence respectively B and C reach supports, forcing
k_CD(B)=0 on the former component and k_CD(B)=p on the latter.
Both indices are locally constant. Different p values already
separate components. In a noncore orbit, the two required acute
states when no D contributes likewise have distinct p values.

## An exact marked crossing at t=0

For each genuine t=0 parent and X on the positive B→C arc define

    F(X)=χ(P,X)−χ(D,X)−U_D.

Its exponential in turns is the bearing ratio of X−P and X−D.
Thus a half-integral value means X belongs to the open segment PD.
Swap and v=−p give

    F(B)=−p−1/4,        F(C)=−p−3/4.

Consequently the precise level −p−1/2 on this arc has oriented
one-dimensional degree −1 for every parent. Write Z for a root.
These give a fourth actual mark Z on the curve. Their cyclic
order is C,D,B,Z. All fiber roots avoid the two parameter boundaries.

At a B→C-long collapse with common U level L, F tends to −L at
the parameter midpoint of that arc because this midpoint stays
remote. All Z lie uniformly near B or near C in the lifted arc
parameter by inverse continuity. For L≥p+1 the signed degree on
the B portion is −1 and on the C portion zero. For L≤p the degrees
are zero and −1 respectively. This applies to the indicated level
alone, without summing over any other intersection multiplicities.

For example suppose both core p=0 levels occur in one connected
family. More generally suppose one connected family approaches
B→C-long ends of both kinds. Then the open segments BZ, CZ and DZ
each cover the entire Jordan interior, on this same marked space.
Indeed orient the three chords B→Z, Z→C and D→Z. At the higher
level the full signed degree is concentrated at limiting gaps 0,1,0
respectively and at the lower at 1,0,1. This includes D→Z since
g(D,B) tends to zero. Here concentration refers to the signed
totals. Other roots can occur.

For any interior probe O and any of the three chords suppose its
open segment always missed O. The bearing ratio at O then has a
principal argument in (−1/2,1/2) turns. It also has a real lift
given by the forward gap plus the difference of a continuous
correction on the two endpoints. The bearing of X−O divided by
α(X) on Γ has degree zero. Subtract the principal argument to give
an integer on each marked root. The signed fiber degree at each
integer is locally constant by compactness of each fiber, continuity,
and excision on the fixed arc-parameter interval. More explicitly,
at a given parent choose disjoint isolating neighborhoods of the
finitely many integer classes in that fiber. Nearby parents have
all roots in these neighborhoods with the same integer labels,
since any violating sequence has a subsequence converging in the
compact interval. The integer difference tends uniformly to the
respective limiting gaps on each cluster. Thus the degree at integer
zero changes between the two ends, contradicting connectedness.
The argument uses no path lifting of Z. The same comparison with
the gap itself split at any intermediate value forces every
strictly intermediate gap. In particular BZ and CZ are strictly
shorter than the original diagonal and are at most the original
side length by convexity on PD, strictly less in the open segment.

When the lower end instead has C→D long, all B→Z and Z→C gaps tend
to zero, and D→Z gaps also tend to zero. Thus a higher B→C-long end
L≥p+1 paired with a C→D-long end already forces coverage by CZ.
Reflecting gives BZ when the opposite B→C-long
end is paired with a D→B-long end. These are the exact end patterns
of the nonzero-(p,q) acute alternatives above.

## Bounded parameter lifts without a pocket

Let T be the genuine positive exterior solution space. Choose a
continuous real lift c of α(C) on all of T, available by
the signed phase calculation §2 using the nonzero side winding. Then c is
bounded on every connected subset of T. In fact it can be chosen
bounded on all T by changing integer translates on clopen pieces.

To verify this, use [the small-triangle partitions](2026-12-15-c4-paired-level.md) §5 on the actual right triangle
C,D,B. For sufficiently small δ>0 the closed collar in T of leg
length at most δ admits a finite relatively clopen partition on
each piece of which C belongs to a parameter arc of length <1/2.
The set of leg length at least δ is compact by square exclusion,
so |c|≤M there for some M. Split each collar piece by lifts of
its short arc to real intervals. This is a locally finite clopen
partition relative to the collar, because c is continuous and
the lifts can be taken in disjoint translates of open intervals
of length <1/2. Each piece so obtained meeting a point with
|c|>M+1 misses the seam of length δ. It is therefore clopen in T.
A connected subset either avoids all such pieces, or lies in one
of them and has c oscillation <1/2. Alternatively translate each
such piece separately to put its c values in (−1,1), obtaining a
bounded continuous lift on all of T by local finiteness. Put
d=c+g(C,D), b=c+g(C,B) as usual. This applies without a fixed
pocket and without restrictions on p,q,x.

In particular, for any two B→C-long ends of the same connected
family, take limiting lifted c parameters a,h. Their endpoint
patterns are (a,a,a),(h,h,h). Necessarily |h−a|≤1. Otherwise
compare (c,d) and (d,b) translated by one on the strip as in
[the projected-strip proof](2026-12-16-c4-projected-tips.md). Their
two returns to gap zero interlace strictly.
The closures in the open strip are disjoint by ordered-side
exclusion, and the collar and seam arguments apply by the
boundedness just proved. The same noninterlacing conclusion
applies to any four B→C-long tips from two families by comparing
one (c,d) to the other (d,b).

## Real-parameter coverage by the PD hits

Suppose a connected genuine family has B→C long at two ends
with U levels p and p+1 respectively, and actual c readings a,h
respectively. For every

    h < z < a+1,       z ≠ a,       z ≠ h+1,

there is a genuine Z as above with real parameter z in (b,c+1).
Indeed clamp z to [b,c+1] and evaluate F there, adding p+1/2.
At the first end it is positive. A clamp at b gives +1/4,
and a fixed remote point gives limiting +1/2. At the second
it is negative. A clamp at c+1 gives −1/4, and a remote point
gives limiting −1/2. A zero is necessarily interior. The same
proof works for any continuous moving target z on the family
whose first limiting reading is <a+1 and second >h, each avoiding
the corresponding tip modulo one.

For h<a this gives two distinct parents for every point of Γ((h,a)).
Apply the calculation to z and z+1 with h<z<a (recall a−h≤1).
The two parents have respectively

    z−1 < c < d < b < z,       z < c < d < b < z+1.

They are distinct because the c lift is single-valued on the
parent space, and one parent cannot carry both hits. No assertion at
the tips themselves follows from a remote-point limit. More generally each closed subinterval strictly inside
(h,a) has both coverages by parents bounded uniformly away from
collapse provided one uses a compact connected stage with the
two signs uniform there. Such a stage is available for a nested
connected exhaustion since the remote convergence is uniform on
that subinterval.

## If two marked parents exchange C and Z

For a direct parent define H=(Z−B)/(Z−C) and R=(Z−P)/(Z−D).
The square equations give R(H+i)=i(H−i), hence

    |H+i|² Re R = 2 Re H,      |H+i|² Im R = |H|²−1.

On open PD one has R<0, so |H|=1 and Re H<0. For a second
parent with C′=Z and Z′=C, write H′=(C−B′)/(C−Z). Substituting
the two square equations gives

    (1−i)(P−D′)=(iH′−H)(Z−C).

Thus H′=−iH would put P on Γ, and H′=iH would put P′ on Γ
by the exchanged equation. Both are impossible under square
exclusion. For two open diagonal marks this says the two unit
ratios cannot be orthogonal. Neither an exchanged pair nor
orthogonality follows just from the two parents covering Z.

## Verification boundary

[SignedOrbit](../SquarePeg/SignedOrbit.lean) proves the three
signed incidence computations, including the floor corrections,
and the ellipse cancellation for every invariant integer weight.
The degree transfer, acute exposure and choice of a connected
family remain on paper.

[DiagonalWindow](../SquarePeg/DiagonalWindow.lean) and
[DiagonalClamp](../SquarePeg/DiagonalClamp.lean) use b−1 in place
of the parameter b above. The Lean integer n is p, the phase is
U_D−p and the tested function is F+p. Under the stated chart
and end data the exact contact theorem and the two distinct lifted
parents are verified. Distinctness of the physical parents in
this application uses the single-valued lift on the genuine space.
[SwapMarks](../SquarePeg/SwapMarks.lean) checks the complex
identities and the exclusion of both signs. These marks lie
strictly between P and D. Closing C4 would require a simultaneous
fourth square vertex at positive scale or a contradiction.
