# At most one nonzero missing-side incidence in the zero-access alternative

## 1. The genuine family

Use any connected exhaustion by nested compact connected families of
genuine exterior triples on the same positively oriented Jordan curve Γ
as in [the positive-order selector](2026-12-16-c4-exterior-positive.md) §6. Use positive cyclic order C,D,B and write
the coherent lifted parameters

    c=q_C < d=q_D < q_B < c+1,       b=q_B−1.

Such lifts exist by [the chord lift calculation](2026-12-16-c4-exterior-vector.md) §2, fixing the integer ambiguities
on overlaps. In particular b<c<b+1. Consider all genuine parents in
the union, with no compactness requirement at its ends. Write

    m=inf b,         M=sup c,

allowing infinite endpoints for now. Let K be the closed convex hull
of the union of the actual positive arcs Γ([b,c]). Since the parent
union is connected, the union of the real intervals [b,c] is an interval
with infimum m and supremum M. Thus K is the convex hull of Γ([m,M])
if the endpoints are finite, and that of Γ otherwise. These planar
convex hulls of compact sets are compact.

Use the signed labels x and y of §5 of the positive-order selector. Assume that
the index k_P of the positive arc B to C closed by the segment CB
about the missing point P is nonzero. Then for every parent

    P ∈ int conv Γ([b,c]).

Indeed a separating or supporting line through P would put the loop
in a closed half-plane with P omitted, forcing zero winding. In
particular K has nonempty interior. Every point on open PC or PB
belongs to the interior of this same individual convex hull, since C
and B belong to it.

Use a single collapse sequence on which the D-to-B gap tends to
one. At this end suppose
the limiting canonical access integer n_C^D is zero. This is the index
of a short exterior path C to P closed by PC about D by [the access formula](2026-12-16-c4-exterior-access.md).
There is no need to control other ends of the genuine family. These
hypotheses hold in the D-only alternative at exact t=x+y=−1 with
zero access at both acute vertices. Indeed then k_D=0 and k_P=1 by
[the support calculation](2026-12-16-c4-exposure-marks.md). In fact only the specified one access integer
is used below. Reversal and reflection allow its counterpart at the
other end instead.

**Claim.** At most one of x,y is nonzero. In particular, at t=−1
the sole possible pairs under these hypotheses are (−1,0),(0,−1).
This is a paper result. It requires neither a no-tie condition nor
monotonicity of the lifted coordinates.

## 2. Comparing signed degrees at a real parameter

Take actual contacts X on the open segment PC in the positive open
parameter arc D to B. Lift X to ξ with d−1<ξ<b. Take Y on open PB
in the positive open arc C to D with lift η satisfying c<η<d.
The signed incidence totals are x and y up to the universal choice
of orientations, by §5 of the positive-order selector. We use only nonvanishing.

For a fixed real number z, if ξ=z never occurs, then the signed
degree restricted to ξ>z is constant throughout the connected union.
Indeed the arc and segment can be parametrized on fixed closed
intervals by linear interpolation in their respective parameters.
Their endpoints are protected since P is exterior, C is off the
D-to-B arc, and D and B are off PC. The inequality cuts out a
clopen portion of the compact solution set over each compact stage.
Local isolation and homotopy invariance give local constancy and then
constancy on that stage. Nestedness gives constancy on the union.
Likewise for η<z. Thus any change of such a degree forces a genuine
contact at z, with no continuous choice of contacts required.

Whenever ξ=z occurs with m≤z≤M we have

    Γ(z) ∈ int conv Γ([z,M]),

because ξ<b<c. Here and below only use finite intervals in this
refined assertion. Likewise η=z implies

    Γ(z) ∈ int conv Γ([m,z]).

In particular neither kind of incidence is possible at a generating
boundary point of K.

Suppose henceforth x and y are both nonzero. Necessarily m and M
are finite. If m=−∞, fix any parent and take z<d−1 at that parent.
All its X have ξ>z, whereas at a parent with b<z none do. Thus
every sufficiently negative z occurs as ξ, putting the entire
periodic curve in the interior of its own convex hull. This is
impossible. If M=+∞ use y, η<z, and a parent with c>z instead.

## 3. Coverage from one collapse limit

Pass to a subsequence of the given D-to-B-long end, possible by the
finite bounds and the ordered lifts. The limit in (c,d,q_B)
coordinates is (A,A,A+1). Both b and c tend to A. All the Y
have η→A because c<η<d. Thus for A<z<M compare the restricted
degree at this end with that at a parent with c>z. Every such z
occurs as η.

For m<z<A, z≠A−1, the signed degree of X with ξ>z is nonzero on sufficiently
late members of the same sequence. Indeed X approaches the collapse
point in the plane, so its parameter lies uniformly in clusters
ξ→A−1 or ξ→A by uniform inverse continuity. The first cluster
has signed degree zero. To see this, split the arc D to B at its
parameter midpoint R, which stays uniformly remote. The shrinking
exterior path C to P closed by PC has index zero about D by
hypothesis and zero about R by separation. The arc D to R misses
the exterior path including its endpoints, hence has zero signed
intersection with PC by the ordinary difference-map degree on
the arc-loop product. This arc contains exactly the first cluster.
The other cluster therefore has the whole signed degree. For
z<A−1 simply retain both. Comparing with b<z proves ξ=z occurs
for all m<z<A except possibly z=A−1.

Consequently every interior parameter of [m,M] gives an interior
point of K except possibly A and A−1, representing the same
physical point. If M−m=1, both endpoints also have the same image.
If M−m>1, each endpoint has an interior representative. In either
case there are at most two possible generating boundary points of K.
This is impossible for a compact convex hull with nonempty interior.
For example, maximize a linear functional strictly larger somewhere
than on the segment joining these two points.

## 4. The remaining span below one

We now have M−m<1, so A−1<m. For m<z<A the comparison of §3
gives an X with ξ=z.
Thus Γ(z) is interior even to the convex hull of Γ([z,M]). Fix any
nonzero linear functional. On [m+ε,M], for every sufficiently small
ε>0, its maximum on Γ must be attained in [A,M], since no point to
the left of A can maximize it on its own later subarc. By continuity
the same maximum is the maximum on all [m,M]. Hence

    K = conv Γ([A,M]).

This follows by equality of support functions, or strict separation.
Likewise η=z throughout A<z<M gives

    K = conv Γ([m,A]).

These two compact generating arcs meet only at Γ(A), since M−m<1.
Every extreme point of a convex hull of a compact planar set belongs
to that set, as is immediate by a finite convex combination. The
two equalities are therefore impossible. Indeed a nonzero linear
functional has distinct minimum and maximum on K, and endpoints
of the two supporting faces are distinct extreme points.

This proves the claim without any assumption about additional
collapsing subsequences. The same
maximization shows in general that x≠0 gives
K=conv Γ([A,M]) whenever the lifts are bounded, the first access
is zero and A−1≤m. If another end has C-to-D gap tending to one
and c→H, all ξ tend to H there since d−1<ξ<b. Comparison with
b<z then gives ξ=z for m<z<H and thus K=conv Γ([H,M]). A reflected statement holds for y.
These are
one-sided restrictions and do not by themselves exclude a single
nonzero incidence.

## 5. A single nonzero label already bounds the lifts

Even without assuming both labels nonzero, either one suffices to
rule out unbounded lifts. For x≠0 the lower bound on m is exactly
as in §2. An unbounded M would force d−1 unbounded above as well.
Fix a parent and z>b there, then compare with a parent at which
d−1>z. The same restricted X degree forces an X at z for every
sufficiently large z. This is again impossible by periodicity.
The proof for y is reflected. The same comparison gives quantitative
bounds. If x≠0 all z with m<z<sup(d−1) occur as ξ, whereas if
y≠0 all z with inf d<z<M occur as η. Neither such interval can
have length at least one, since even omitting one point from the
period cannot leave only a single generating boundary point.

## 6. Strict shortening on one side or an acute alternative

Continue with x≠0. Let R=sup d and T=max(m,R−1). Then T≤M≤R.
By §5 and the maximization in §4, K is generated by Γ([T,M]).
If m≥R−1 this just uses the original generating interval. In
particular M>T since K has nonempty interior. When a second
sequence has C-to-D gap tending to one, b and d−1 have the same
subsequential limit there, so m≤R−1 and T=R−1. At the original D-to-B-long
end one has c→A and all the access integers used in §3.

Suppose the two acute lifts used in [the positive-order selector](2026-12-16-c4-exterior-positive.md) §6 have
the same limiting values as at that end along every collapsing
subsequence of this family. If they did not, one would already
have a nonzero acute phase change on the same genuine family.
In particular g(C,B) must tend to one along every collapse since
it is the difference between the two coherent lifts U_B and U_C.

Then M<R. Indeed if M=R, take a sequence c→M. As c<d≤R this
gives d−c→0, hence collapse by uniform continuity. The preceding
condition forces D-to-B long again. Moreover n_C^D still vanishes,
since χ(P,D)−χ(C,D)+1/8 differs from U_C by a fixed integer on
the connected family. Apply §3 at this new end with A replaced by
M. Every z in (T,M) must occur as ξ, since T≥m and T≥M−1.
Thus every point of this open arc lies strictly behind its
own later subarc. Maximization on [T+ε,M] and continuity at T
would reduce the generating set to Γ(M) alone, impossible.

One can further assume without an acute alternative that M is
attained on the genuine closure. Otherwise any limiting parent
with c=M must be a collapse by compactness, preservation of
the defining equations, and square exclusion. Its B-to-C gap
tends to zero. Passing to a subsequence gives either D-to-B
long or C-to-D long. In the former case §3 at A=M forces ξ=z
on (T,M), which misses M−1. In the latter, all ξ→M, giving
the same conclusion by direct comparison. In either case
maximization on [T+ε,M] as in §4 forces K to be generated by
Γ(M) alone, impossible. This argument takes the closure only
at genuine limits and does not require that the original union
be closed.

Thus in the absence of an acute phase change, a final subarc
of lifted span strictly between zero and one generates the whole
hull K, with a genuine maximum-C reading on the closure. Reversal
and reflection give the corresponding first subarc for y≠0.

## 7. A direct clamped comparison and extra circle tests

The signed degree comparisons used above can be replaced by the
following continuous lifts. In the signs of exterior-positive put

    r=χ(P,D)−χ(C,D)+1/8,       s=χ(P,D)−χ(B,D)−1/8.

For a fixed real z clamp it to [d−1,b] and use the resulting actual
point W. Independently clamp it to [c,d] and call that point Z. Set

    F_z=χ(P,W)−χ(C,W)−r,       G_z=χ(P,Z)−χ(B,Z)−s.

These are continuous lifted arguments in turns of (W−P)/(W−C)
and (Z−P)/(Z−B). Their endpoint values are

    W=D   −1/8,           W=B   x−1/8,
    Z=C    1/8−y,         Z=D   1/8.

In particular a half-integer value is impossible at a clamped
endpoint and gives exactly a contact at the tested parameter z on
the respective open segment. The endpoint comparisons of §§2 and 5
now follow directly by connectedness. At the D-to-B-long collapse
of §3 and A−1<z<A, W=Γ(z) is fixed away from the limiting tip,
so F_z tends to zero by continuity and r tending to zero. At z<A−1
it eventually equals −1/8. For nonzero integer x either limiting
value is separated by a strict half-integer from x−1/8, the value
at b<z. This proves the same comparison as in §3. Likewise for
the reflected argument. At the C-to-D-long collapse with c→H, any
z<H eventually clamps to D on [d−1,b]. These are all the needed
endpoint tests.

There are additional geometric consequences of retaining both components
of each complex ratio. Let

    V_z = log |(W−P)/(W−C)|,      T_z = log |(Z−P)/(Z−B)|,
    a = log √2.

Each takes the value +a at D and −a at the other endpoint. Thus
for every z in (inf d,sup c) and every positive radius ratio λ with
1/√2<λ<√2 some parent has a genuine additional mark Z=Γ(z),
strictly between C and D in parameter, with

    |Z−P|=λ|Z−B|.

This conclusion uses no sign or access hypotheses. Use parents with
d<z and c>z. In particular at λ=1 the same arbitrary tested point
is on the perpendicular bisector of PB. There is an analogous
statement for z in (m,sup(d−1)) on the other arc, with P and C.
At nonunit ratios these tests use circles through neither focus.

More generally on a compact subinterval of (inf d,sup c), the
lifted pair (G_z,T_z) attains the zero set of every real continuous
test taking strictly opposite signs at (1/8,+a) and (1/8−y,−a).
One can vary the test continuously over a compact connected parameter
space and require the same fixed signs. One compact connected marked family suffices to
cover both the
whole parameter product and the whole parent stage times the
test parameter space.

Indeed take a compact connected parent stage with d below the
tested z interval at one member and c above it at another.
Parametrize the actual mark Z on C to D by an independent
interval variable. For each parent and each test the scalar
degree in this variable is ±1 by the fixed strict endpoint
signs. The compact marked solution set has a locally constant
fiber degree on each clopen part, by local isolation. Thus
every clopen part with nonzero degree covers all parents times
all tests. At a fixed test its restriction still has nonzero
degree over the connected parent stage. Consequently one
connected component of that restriction covers every parent.
Otherwise a finite disjoint clopen refinement into pieces
each missing a fiber would make the total degree zero.
The real parameter of Z on that component covers the tested
z interval by connectedness. So every nonzero clopen part
also covers every z times every test. If no component of the
full compact solution set covered both products, compact
quasicomponent separation and finite disjointization would
give a finite clopen partition whose every member misses
some fiber of at least one product. Each such member has
degree zero, an impossibility.

For λ=1, Z is on the common perpendicular bisector of PB
and the actual side CD, giving |Z−C|=|Z−D| as well.
The same proof works for (F_z,V_z) on compact subintervals
of (m,sup(d−1)), with marks in the open arc D to B. Products
of the two scalar fiber tests allow both marks on each parent,
with the same separate parameter coverage. The two marks
occupy disjoint actual arcs. This does not prescribe both
mark parameters at once.

These comparisons guarantee separate tests, or one scalar function
of the pair. They do not prescribe both the ratio and the angle at
once. For example if y=0 the vertical segment between the two stated
endpoint pairs already crosses every such scalar separator and
has constant angle. This is only a model of the scalar constraints.

The [direct support proof](2026-12-16-c4-support-hull.md) now verifies
the two-end exclusion in Lean. The shortening and extra circle tests
in §§6–7 here are paper arguments.
