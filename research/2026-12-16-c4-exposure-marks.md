# Exposure on a positive diagonal exhaustion

Use the D-only alternative of [the positive-order calculation](2026-12-16-c4-exterior-positive.md) §6, and the indices
of [the exact selector](2026-12-16-c4-exact-selector.md). No assumption about ties, rectifiability,
or paths through the triples is used. The two end witnesses lie in
a connected compact genuine family K_j, in positive order C,D,B.
The labels used below are fixed, as on a connected exhaustion.
The first end has D→B long, the second C→D long, the acute access
limits unchanged between them. Write J for the actual positive B→C
arc closed by CB, and k_D,k_P for its indices at D,P.

## Support readings

First k_D=0. Otherwise D lies in the interior of conv J, hence
never on a supporting line of the whole curve. Pass to subsequences
so the two collapsing tips converge. Choose any supporting mark S
different from both limits, possible since the hull is two-dimensional
(e.g. maximize in a normal direction separating the curve from
the segment between the limits). Use period-one real parameters
with S at 0. Then D has a continuous parameter d in (0,1), and

    c=d−g(C,D),   b=d+g(D,B).

At the first end c lies in (0,1), b in (1,2), and at the second
c lies in (−1,0), b in (0,1), for all sufficiently large j.
Thus both C and B have readings at S.

Here are the chord-lift details of why those readings give k_D=0.
Write α(s,t) in turns for the absolute chord lift on s<t<s+1,
with α(t,s+1)=α(s,t)+1/2. Use parameter lifts B<C<D<B+1
in this paragraph, available from the above by period translation
of B alone. Put φ=α(B,C). At C=S the rays from C to D and
to B+1 are in one supporting half-plane throughout the endpoint
interval [D,B+1]. Thus α(C,D)=φ+3/8 by the right triangle.
At B=S similarly α(B,D)=φ+1/8. Both identities hold everywhere
by connectedness since their errors are continuous integers.
Consequently α(D,C+1)−α(D,B+1)=1/4. The closing segment
contributes −1/4, proving the contradiction.

## Signed splitting without assuming a global parameter lift

Assume k_P nonzero. Then P is interior to conv J. Every point X
of open PC, and Y of open PB, is interior to the same hull. In
particular they miss any chosen global support S off the two limits.
For an individual parent give C an arbitrary local real parameter c,
and put d=c+g(C,D), b=d+g(D,B). Give X on D→B and Y on C→D
the corresponding lifts d<X<b and c<Y<d, respectively, using letters
for parameters in inequalities. To compare these lifts over the family
one must first justify that they can be chosen globally.

Indeed x+y=−k_P is nonzero. If x is nonzero, the compact set of
open PC hits on D→B carries signed fiber degree x up to a fixed
orientation, by §5 of the positive-order calculation. In a local c chart split this
degree by floor(X) with S at zero. The splitting is locally constant because
the hits miss S and all parameter boundaries, and separated compact
subsets may be excised into disjoint open neighborhoods. In particular
the least integer with nonzero subdegree is locally constant and
translates by precisely the integer change of c chart. Subtracting
it from c gives a global continuous real lift. If x=0 use y and
floor(Y) instead. This also works across multiple or nonisolated hits. The
independent lift proof in [the phase calculation](2026-12-16-c4-exterior-vector.md)
can be used instead. After fixing the integer translation on
one member, lifts on nested compact connected pieces agree by
uniqueness. In particular all these floor comparisons can be made
on the same exhaustion.
With global lifts chosen, every individual floor subdegree is constant
on K_j, including those for the possible zero total degree.

Write a=c at the first end and h=c at the second, suppressing j.
At the first end the triple parameters are within o(1) of
(a,a,a+1), at the second within o(1) of (h,h+1,h+1). These numbers
stay uniformly away from integers. By uniform inverse continuity
the X at the first end up to the parameter midpoint of D→B have
floor(X)=floor(a), those after have floor(X)=floor(a)+1. At the
second end all have floor(X)=floor(h)+1. The signed subdegrees at
the first end have absolute values |n_C^D| and |n_C^B| respectively,
by [exterior access](2026-12-16-c4-exterior-access.md) applied with the remote midpoint. Similarly Y
has floor(a) at the first end, and floor(h) or floor(h)+1 at the
second according to the C or D portion. Those two absolute subdegrees
are |n_B^C| and |n_B^D|, by reflection. Here the reflected access lift is

    n_B^C = χ(P,C)−χ(B,C)−1/8

with the limit understood, and similarly for n_B^D. In particular at most one
portion in each split has nonzero degree.

By the swap identity n_B^D−n_C^D=k_D=0 (see the exact selector).
If their common value were nonzero, both opposite portions would
vanish. But x=n_C^B−n_C^D and y=n_B^D−n_B^C by subtraction of
the access lifts. This would give x+y=0. Hence

    n_C^D=n_B^D=0,     n_C^B=x,     n_B^C=−y.

Since x or y is nonzero, the remaining portion forces floor(a)=floor(h).
This applies with the same global lifts for every support S off
the limiting tips, changing the origin for the floors as appropriate,
for all sufficiently large j depending on S. In particular D passes
through S. The real interval between the two limiting c parameters
(after normalizing by common integer translations and passing to a
subsequence) contains no support reading in its interior off the
limiting tips. Its length is strictly less than one, since there
is a supporting point distinct from the two limits. These statements
concern the span forced by the two ends, and do not exclude excursions
of c or b outside it.

## A common projected range across different exhaustions

Let H be the global convex hull and K the closed convex hull of the
actual positive arcs B→C on the given nested exhaustion. In particular
all limiting tips belong to K. Assume k_P nonzero. At every exposed
point D of H off the two limiting tips take the reading above. Then
C,B belong to K and P is interior to K. In complex vector notation,

    D=C+B−P,       D−P=i(C−B).

At either exceptional tip one may take all four points equal for
the identities, since the tip itself belongs to K. In fact, for
Minkowski sums,

    H ⊂ int(2K−K) ∩ int(K+i(K−K)).

Both strict interior inclusions hold on each nonexceptional reading
because P is interior to K. They hold on K itself because K−K
contains a neighborhood of zero. To justify strictness for all H
without any uniformity over exposed points, use supporting functionals
directly. The floor argument above gives every supporting point of Γ
off the two limiting tips. For each
nonzero linear functional f choose a maximizing point on Γ. At that
point both strict inequalities for the support values hold. Separation
now gives the stated inclusions.

In particular denoting infimum and supremum of f on H by l,u and on
K by a,b, we have

    2a−b<l≤a<b≤u<2b−a.

Consequently (l+u)/2 lies strictly between a and b and b−a>(u−l)/3.
Moreover u−l < b−a + 2 width_K(f∘i). For any two such exhausted
families the two hull interiors intersect since a separating nonzero f
would contradict the common strictly interior projected value (l+u)/2.
These consequences hold also for triangular and quadrilateral H,
even if all support vertices are exceptional for at least one family.
The same projected value in different directions need not be the
projection of any *single* point unless H is centrally symmetric.
