# Two signed bridges for unequal x

**Conditional paper argument.** Use [short reverse diagonals](2026-12-19-c4-diagonal-jump.md) with x₁≠x₂. In the notation there let a_i and h_i
be the lifted horizontal limits of the lower and upper short pairs
(A,B*)=(B,C) in the full positive gap strip. Write points of the
strip as u<v<u+1. Thus at the lower end the actual lift (c,d,b)
tends to (a_i,a_i,a_i+1), and at the upper to (h_i,h_i+1,h_i+1).

## 1. Positioning the two intervals

For clarity these pure families admit h_i≤a_i<h_i+1 with no support
strictly between h_i and a_i. This follows directly by reading the
two limiting U_C levels, both n_i, using the support slit of
[diagonal-filter](2026-12-19-c4-diagonal-filter.md), since the missing P lies in the interior of the
hull. Explicitly, for any support S off both tips choose its
parameter as the cut and the exterior argument lift as there.
The c floors in this cut equal n_i at both ends (up to the common
deck adjustment). Hence the difference of the two real c limits
equals the difference of the representatives in that cut. This
gives absolute difference less than one and no intervening support.
Self-comparison of the disjoint CD and DB projections by the
[boundary access](2026-12-19-c4-strip-access.md) seam lemma excludes a negative a_i−h_i, as no integer
lies strictly between a_i−h_i−1 and h_i−a_i.

For the same comparison CD₁ against DB₂ no integer lies strictly
between a₁−h₂−1 and h₁−a₂. Thus they are in one [k−1,k]. Translate
the second family by k so [h₁,a₁] and [h₂,a₂] overlap. The two
CD projections have disjoint genuine relative closures by their
different labels and the uniqueness of the triangle given C,D.
Their endpoints cannot alternate. Relabel and obtain

    h₁ ≤ h₂ ≤ a₁ ≤ a₂.

In particular [a₁,a₂] contains no support in its interior and has
length <1. There is a support with representative σ in (a₂,a₁+1):
the hull has at least three extreme points. Likewise the upper
comparison [h₁,h₂] admits its own support cut. This use of lifts
does not assume common tips.

## 2. A clopen integer on the full strip

For genuine H contacts of reverse order let d be the unique lifted
parameter of H in (v,u+1). Use r′,s′ of diagonal-jump. The exact
boundary differences are integers on the full actual locus.
The actual indices at A,B*,H are r′,−s′,1+s′−r′ as in
[separate-transfer](2026-12-19-c4-separate-transfer.md) §5. Denote the last by K_D. Define on this
entire reverse-order zero set

    L = r′                  if K_D=0 or d>σ,
        s′+1                otherwise.

This is locally constant. For K_D≠0 the mark H cannot be a support
since the opposite arc and its chord lie in a closed half-plane
avoiding H, so d≠σ. For K_D=0 the two formulas agree.

On all sufficiently late lower straight comparisons, L=r′ at
every earlier H contact and L=s′+1 at every later H contact.
Indeed by uniform inverse continuity, d approaches the horizontal
comparison coordinate plus one at an earlier contact and the
coordinate itself at a later contact. The strict slack at σ works
also for connections within the two short charts near a_i, after
these are chosen sufficiently small.

Orient a lower comparison from family 1 to family 2. Put
e_k=[x₂≥k]−[x₁≥k]. The scalar degree (positive inside) on earlier
contacts with r′=k is e_k. On later contacts with s′=k−1 it is
−e_(k−1), by the second bit [s≥k], since s=x_i+1 at the two
exterior endpoints. Therefore the full localized degree at L=k is

    e_k−e_(k−1) = [x₁+1=k]−[x₂+1=k].

There are two signed units in different global clopen classes.
Crucially, on the lower path these count **all** contacts in the
global class, without restriction to one short position. Middle
contacts have the opposite cyclic order and are omitted throughout.

## 3. Simultaneous continuation

Use the compact convex exhaustion of [separate-transfer](2026-12-19-c4-separate-transfer.md) §2, including
the lower and upper comparisons and the two global side paths in
H exterior through each finite stage, as well as the two local
connections between successive lower comparisons. On the reverse
H zeros at either of the two indicated L values weight any clopen
by the scalar degree over the first retained lower comparison.
The weights agree on every included lower and upper comparison by
homotopy in the compact domain with moving endpoints in H exterior.
This uses the same global L throughout. It need not agree with the
analogous upper formula. The compact supported-component argument
now gives, for **each** of the two different L classes, a nested
connected family meeting every lower and every upper comparison.
Indeed each nonzero clopen meets both and each such test is closed
on the stage. The missing G sign and all actual indices are fixed
on each connected union. The two resulting families in the lifted
strip are disjoint, even in genuine relative closures there. This
does not assert disjointness after arbitrary deck translations.
One may alternatively retain the upper support cut for a dual result.

The two readings of each family thus have limiting positions in
[a₁,a₂] and [h₁,h₂]. This forces an actual bridge even if the
earlier/later jump on a single comparison could have canceled
within other classes. It does not on its own force the two signs
to differ, or the long-gap types at the ends to differ.

## 4. Retaining the same short rule on both comparisons

We can require the same label k to be read at the two ends using
the short rule (r′ earlier, s′+1 later), and if K_D≠0 the two
positions then agree as well. Here are details avoiding a separate
corner exclusion.

First a₂−h₁<1: otherwise [h₁,a₂] covers the parameter circle,
while the two overlapping intervals have no interior supports,
leaving only h₁,a₂ and possibly h₂=a₁ as representatives.
If a₂−h₁=1 the endpoints coincide. For a longer interval both
endpoints have interior representatives. Both options are
impossible. If there is a support σ in (a₂,h₁+1), use it in §2
for both ends. Otherwise the only three possible support parameters
in one turn are h₁,h₂=a₁,a₂ and all three must be supports.
The hull is then a triangle and has at least two strictly acute
vertices. Each original D sweep attains every support away from
its two tips by the lift interval [a_i,h_i+1]. No strictly acute
vertex can be D since the rays from D to B and C form a right
angle in the hull. Both acute vertices must therefore be common
tips, contrary to the displayed three distinct positions.

A selected K_D≠0 family has r′≠s′+1 constant
throughout. Equality of the two short readings implies equality
of the positions (earlier or later). For K_D=0 the two actual
indices are fixed as r′=k and −s′=1−k. In particular at k=0,1
the two families, if both of this kind, differ at both acute
indices. None of these conclusions identifies the missing signs.

## 5. Complementary actual bridges and a compact joining region

Write F=ρ(H) and J=ρ(G) with positive sign inside. On F≥0 both
r′,s′ are continuous exact integers throughout the strip by
the indicated chord identities. No rounding and no small-gap
restriction are needed. Refine the nonzero degree at a selected L
by r′,s′ and by a strict sign ε of J. Some such fixed subgroup has
nonzero degree. There are only finitely many classes on the compact
first comparison, and all transfer to every comparison by the global
clopens. Call this selected set of F zeros A.

On the region

    Y = {F≥0, εJ≥0, r′ and s′ as selected}

the three fixed boundary classes are A, the remaining F zeros B,
and the zeros C of J there. These are everywhere relatively clopen
in their union. Square exclusion forbids a double zero. For every
comparison and on the part of these boundary classes belonging to
any clopen piece of Y in the compact stage one has

    deg_F(A) + deg_F(B) + deg_(εJ)(C) = 0.

Indeed apply the scalar test min(F,εJ), negative at both endpoints
since the two original parents have H strictly exterior. At a zero
the minimum agrees locally with exactly one entry. Localize first
to a clopen of the closed nonnegative set in the comparison
interval, including the exact label restriction. Its boundary
zero degree is zero: isolate by a finite union of intervals with
endpoints in the negative complement, possible by compact
separation of the two complementary closed subsets. This proves
the formula with no transversality. The homotopies between
comparisons keep endpoints at F<0, so also transport all three
degrees separately for corresponding full-strip clopen labels.

In particular there are two genuine nested bridges: the selected
reverse H class A and at least one of the following.

* A complementary actual H bridge with the **same** sign ε of
  G and the same r′,s′. Its order is either middle or reverse
  with the other short rule. When K_D=0 for A the other reverse
  rule has identical L and belongs to A, so the complementary
  class must be middle (positive order).
* An actual G bridge with H strictly interior and the same
  r′,s′. One may further localize to a fixed cyclic order there.

For clarity, a bridge here means the nested supported-component
conclusion of §3 meeting every lower and upper comparison, and
does not assert that its two limiting positions differ. For
the G class, its zeros with F>0 and the given r′,s′ are relatively
clopen among all G zeros by square exclusion. Thus ordinary
scalar continuation applies to either class with nonzero degree.

There is a joint compact statement as well. On stages n use Y_n
equal to the entire closed region Y in the compact convex stage,
and weight its clopens by the degree on A there over the first
lower comparison. The support argument produces nested connected
K_n in Y_n. For every n there is a supported component of A and
a supported component of B or C **inside K_n**, each meeting
all lower and upper comparisons through n. Indeed the degree
on A is opposite that on B∪C for every clopen of Y_n. The union
of supported components of A in the stage is compact, and every
clopen of Y_n of nonzero weight meets it. The same holds for B∪C.
Hence K_n meets both compact sets, and contains each entire
component which it meets. Components on B∪C have a single type
since B and C are separated. The weights on these actual contact
spaces use the corresponding scalar residual, or their sum on
B∪C. The boundary classes always remain disjoint.

This last assertion is for each compact stage, with the joining
regions nested. It does not require, or claim, that the selected
actual subcomponents inside K_n can be made nested there. Nor
does it infer an actual square from a connection in Y.

If ε is positive one may refine throughout this last argument by
**both** exact G interior integers h′,j′ as well: they too are
continuous on the corresponding closed quadrant. Thus in this
case all four readings can be fixed on both actual classes and
on the joining region.

## 6. Endpoint and deck restrictions

At an earlier reverse end the short order is H,A,B*. Its endpoint
actual indices K_D and −s′ cannot both be nonzero. Indeed both
endpoints would be strictly inside the hull of this short arc,
by the indices of the two opposite arcs, and their parameter
limits coincide. The common-interval argument of [Outer.common_interval](../SquarePeg/OuterGap.lean) is a contradiction, using their
bounded continuous real lifts. For a later end the same proof
with A,B*,H rules out r′ and K_D both nonzero. In particular
in a core bridge with K_D≠0 the earlier option forces s′=0 and
r′=k≠1, the later option r′=0 and s′=k−1≠−1. Thus at k=0,1
the only nonzero-K_D possibility is r′=s′=0, with the earlier
position at k=0 and the later at k=1.

Even a genuine intersection after deck translation of the two
reverse bridges requires a common tip of a specified kind. Indeed
it requires the same r′,s′ and K_D≠0. One family then has d>σ
throughout and the other d<σ, the first always earlier on the
comparisons, the second later. Translate the later by an integer
m≥1 to obtain the intersection. Their connected union now gives
a reverse family with earlier upper limiting coordinate z∈[h₁,h₂]
and later lower coordinate w+m, w∈[a₁,a₂]. Its CD and DB projections
in bottom,top order have endpoints

    (w+m,z),       (z+1,w+m)

respectively. The ordered-side exclusion and seam argument say
that no integer is strictly between w+m−z−1 and z−w−m, hence
0≤w+m−z≤1. But w≥z. Thus m=1 and w=z=a₁=h₂. The A and B*
projections now sweep a whole turn in the limit, giving r′=s′=0,
so only the core pair k=0,1 can participate. This test concerns
intersection of genuine lifted families (or their relative
closures, with the same connectedness and avoidance). It does
not exclude shared collapse limits.

## 7. Simultaneous actual exhaustions in a single quadrant component

In §5 one can choose the two actual nested bridges in a single
connected component of the genuine closed quadrant. This conclusion
concerns the full component relative to the open strip. We do not
assert compact exhaustibility of that component.

Indeed let Q be the connected component of Y containing the nested
union of the K_n. It is relatively closed in the open strip since
Y is, including any exact labels used on the quadrant. Write
T_n for either A or B∪C at stage n, with its indicated signed
weight on clopens (using the first comparison). The weights are
compatible under stage inclusions because the first comparison
is fixed. For each N choose a supported component of T_N contained
in K_N. By the saturated support ancestor lemma
(`LocalDegree.Stages.ancestor` in [NestedSupport](../SquarePeg/NestedSupport.lean)),
there is a point t_N in T_0 belonging to this component at stage N
and to the support of T_i at every i≤N. In particular t_N lies in Q.
Compactness of T_0 gives a subsequential limit t in T_0∩Q. For
every fixed i the support at that stage is closed, so t lies in
it. Its components in the successive T_i are compact, connected
and nested. Every one lies in Q, since it is a connected subset
of Y through t. Being supported, each meets every comparison
included by that stage. Apply this separately for A and B∪C with
the same Q. The latter connected union has a single boundary type.
No semicontinuity of components from below is needed, and the
components through the limit points need not lie in K_i itself.

The related [formal argument](../SquarePeg/RunAncestry.lean)
applies to two weights on one scalar equation in a short strip.
The closed quadrant and these reverse classes use a separate paper
argument. A connection through the region Y need never encounter
a simultaneous zero.
