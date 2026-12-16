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
