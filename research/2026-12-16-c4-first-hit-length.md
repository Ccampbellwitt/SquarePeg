# C4 · Strict samples at a fixed fraction of the first-hit radius

**Paper theorem.** This resolves the small-chord alternative of
[§§8–9 of the first-hit comparison](2026-12-15-c4-record-labels.md#8-a-physical-scale-or-exact-triangles-at-prescribed-right-vertices)
on the **full** equal-radius rectangle. It does not assert a length
bound for both triangles of any earlier paired family.

## 1. What has a length bound

Take incoming and outgoing arms E and F of one oriented Jordan curve,
both parametrized away from a common point translated to zero. Use
signed distance ρ positive on the left, allowing the exterior on that
side. Set

    α=(1+i)/2,  β=(1−i)/2,  A=αE(u)+βF(v),  H=ρ(A),
    G=ρ(βE(u)+αF(v)),       Δ=E(u)−F(v).

Assume **only** that G≤0≤H on the two short axes u=0 or v=0.
No square exclusion is needed for the local theorem. For small
r>0 let U,V be the first times at radius r on E,F, and U′,V′
the first times at s=r/√2. Write B=[0,U] × [0,V].

For every sufficiently small r and every 0<c<1−1/√2 there is a
point of B with

    H<0,     |Δ| > cr.

There is also a point with G>0 satisfying the same length bound.
The witnesses may differ. At the limiting length r−s the sign
can become weak.

More precisely use the union S of the following four segments in B.

* u=U, 0≤v≤V′ and v=V, 0≤u≤U′.
* u=U′, 0≤v≤V and v=V′, 0≤u≤U.

There is a point of S in the relative closure in B of H<0 with
|Δ|≥r−s, and likewise for G>0. In particular one has either
a genuine H contact with this bound or two crossings giving
genuine H triangles at **one fixed acute endpoint** at radius s.
In the latter case the other acute endpoints return near that
same point on the two sides of an excursion of size at least r−s.
The lengths at the actual crossings may be small. See §6 for
the strict inequalities and §7 for a lower bound on the diameter
of the common anchor arc in the short-contact case.

The proof compares two integer degrees. If all long enough chords
near S satisfy H≥0, both degrees equal that on the inner rectangle.
The two first-hit angle comparisons instead give a sum of −1.
No step varies a first-hit time continuously with radius.

## 2. Two first-hit comparisons

Use real angle lifts on the positive arms as in
[the two-radius argument](2026-12-15-c4-record-labels.md#2-comparing-two-first-hit-radii).
Use degrees as angle units. Write e,f for the angles at U,V
and e′,f′ at U′,V′. The same normalization gives
δ=e−f and δ′=e′−f′ in (0,360). Put

    z=e−f′,     w=e′−f.

The cap argument there uses only the axes. It gives unique
integers k,l with

    |z−360k|≤45,     |w−360l|≤45,      k+l=1.

Here are the endpoint details for the sum. At radius s the closed
left cap arc from f′ to e′ contains e+45 and f−45. The right arc
contains e−45 and f+45. Passing from either side to the other
gives the two bounds, allowing equality. If δ<90 the left arc
must contain the long arc from e+45 to f−45, since the shorter
one contains right samples strictly inside. Hence δ′≥270−δ.
Reflection gives δ′≤450−δ when δ>270. Thus
90<δ+δ′=z+w<630, including δ=90,270 by 0<δ′<360.
The bounds now force k+l=1.

Suppose for a contradiction that there is **no** point of S in the
relative closure of H<0 with |Δ|≥r−s. By compactness choose
0<d<r−s such that in a relative neighborhood of S,

    |Δ|≥d  implies  H≥0.                                      (1)

Indeed the maximum chord length on the intersection with that
closure is strictly below r−s if the intersection is nonempty.
Take d strictly above it and avoid the compact part of the
closure of length at least d. No phase labels are needed.

## 3. The two degrees

Use a small orientation-preserving Jordan chart around zero, with
the left domain above. All points used below are inside a fixed
compact part for small enough r. Write A⁺ for a small upward shift
of A in the chart, pulled back to the physical plane. Write Z⁻
for the analogous downward shift of a target Z, with the same
positive displacement ε. Use these maps consistently throughout.
On the boundary of any of

    B₁₀=[0,U]×[0,V′],    B₀₁=[0,U′]×[0,V],    B₀₀=[0,U′]×[0,V′]

the pushed difference A⁺−Z⁻ is nonzero for every Z in the closed
right domain with |Z|≤r/2, for all sufficiently small ε. Equality
would require H<0, excluding the axes. On every other edge one
endpoint has radius at least s. Uniform closeness and

    |E−A|=|F−A|=|Δ|/√2

would imply |Δ|≥√2(s−r/2)−o(1)=r−s−o(1)>d, contradicting (1).
The same proof permits sufficiently small changes of the cuts
inside B, keeping the changed outer edges in that neighborhood.

Denote the counterclockwise boundary windings of A⁺−0⁻ by
D₁₀,D₀₁,D₀₀. Here 0⁻ is the pushed origin. Each winding is
independent of sufficiently small positive ε, by homotopy.
We claim

    D₁₀=k−1,       D₀₁=l−1.                                  (2)

On the boundary of B₁₀ times the interval 0≤t≤V′ compare A with
Z(t)=αF(t). This target stays in the permitted part of the closed
right domain by the axis condition. After division by α the
unpushed difference is

    D(u,v,t)=E(u)−iF(v)−F(t).

For two paths on this cylinder with the same ordered endpoints,
suppose the first followed by the reverse of the second projects
once counterclockwise around the rectangle. The difference of
their pushed argument changes is **360 D₁₀**. Indeed the cylinder
retracts onto the rim at t=0 and the entire pushed difference is
nonzero on it. If the unpushed paths avoid zero the same formula
holds in the limit by uniform convergence on these compact paths.
This correction matters even though the two paths have identical
endpoints.

Set X=E(U), P=F(V′). The first path runs from (U,0,0) to (0,V′,V′)
on the outer two edges in the plane v=t. The second first runs in
v=0 with u=U as t increases, then with t=V′ as u decreases to
zero. Finally v increases from 0 to V′ at u=0,t=V′. Their
projections have exactly the indicated orientation. On the
second path the E−F lift gives change f′+180−e up to the last
segment, which adds 45. On the first path compare E with (1+i)F
at equal first radius r. If X≠(1+i)P, the strict half-turn bound
of [FirstHitAngle](../SquarePeg/FirstHitAngle.lean) gives

    |225−z+360 D₁₀|<180.

Since |z−360k|≤45, this forces D₁₀=k−1.

## 4. Exact corner equality

If X=(1+i)P then z=45+360k. Use
[the two backward comparisons](2026-12-15-c4-record-labels.md#4-first-hits-measured-backwards)
at these particular points. To recall the conventions, let u_R,t_R
be the first times at distance R going backwards from X,P. Set

    a(R)=arg((X−E(u_R))/X),     b(R)=arg((P−F(t_R))/P).

Both are strictly between −90 and 90, by the original first hits.
For D hold v=V′ and use the two backward edges from (U,V′,t_R)
to (u_R,V′,V′). Compare to the detour retracting t then v to zero,
using the second path of §3 and finally increasing u to u_R.
The backward edges project along the top toward the left. The
detour goes down the right side, along the bottom, up the left
side and then right on the top. Thus the same winding correction
applies. For every small R either

    |270−z+a(R)−b(R)+360 D₁₀|<180

or the backward corner vanishes and b(R)−a(R)=45 modulo 360.
This uses the extra 45 from retracing v when X=(1+i)P. The
other comparison, for βE−F, is independent of the rectangle
degree. Moving βE to the right side of Γ gives a clockwise
exchange with change −180. Thus either

    |−b(R/√2)−180+a(R)|<180   or   a(R)=b(R/√2).

The exchange and the sign are proved in
[§§5–6](2026-12-15-c4-record-labels.md#5-the-sign-of-the-exchange).
They need only the axis condition.

If D₁₀≥k the first comparison forces b(R)≥45+a(R).
If D₁₀≤k−2 the strict edge inequality is impossible, so the
backward corner must always vanish, again giving this bound.
In both cases b(R)≥45+b(R/√2). Four iterations contradict
|b|<90. This proves (2) for the first rectangle in all cases.

For the second rectangle reverse the parameter and conjugate
the plane. The new arms are conjugate F and conjugate E, with
lifts −f and −e. The new difference z is w. Use the chart obtained
by also reflecting its horizontal coordinate, so upward and
downward pushes correspond exactly. Conjugating the range and
interchanging the parameter coordinates each reverse orientation.
Thus the computed degree is D₀₁ with no sign change. This proves
(2). In particular D₁₀+D₀₁=−1, so the two integers differ.
[MixedIndex](../SquarePeg/MixedIndex.lean) verifies the angular
and integer deductions, including both exceptional cases, given
the comparison bounds.

## 5. Removing the strip between two cuts

We now show D₁₀=D₀₀. The difference is the winding on the
boundary of [U′,U] × [0,V′] by cancellation on the shared edge.
We will change the two vertical cuts slightly before moving the
target. This avoids any need to identify one-sided limits at
boundary zeros of a second difference map.

**Choosing the cuts.** There are cuts a,b arbitrarily close to
U′,U respectively, with a<b<U, for which

    βE(a), βE(b) ∉ F([0,V′]).

Indeed, consider any sufficiently small open interval of possible
cuts just below U or U′. On it |E|/√2>d, and (1) applies for
all 0≤v≤V′. Suppose βE(u) belongs to that F arc throughout the
interval. At F(v)=βE(u) the chord has length |E(u)|/√2 and

    A(u,v)=E(u)/2=αF(v).

The first expression puts this point on the closed left by (1),
the last on the closed right by the axis. Thus the interval maps
by E/2 to a nontrivial simple subarc of Γ. Shorten it so that
|E(u)−βE(t)|>d throughout the product of the interval with
itself, by strictness at a diagonal point and continuity. For
any two points x=E(u)/2, y=E(t)/2 there, (1) then gives

    ρ(x−i(y−x)) = ρ(αE(u)+β²E(t)) ≥ 0.

Reversing x and y gives ρ(y+i(y−x))≥0. But the
[two-disk construction](2026-12-15-c4-shared-vertices.md#short-forward-chords-with-nearly-maximal-interior-clearance)
in the right domain gives a chord in this very subarc with both
endpoints shifted by the same perpendicular chord vector strictly
on the right. Either direction contradicts one of these inequalities.
This proves the cut assertion. [ShiftPin](../SquarePeg/ShiftPin.lean)
verifies the interval argument assuming the two-disk samples.

**Moving the target.** The degrees at the fixed pushed origin
are unchanged by these small cut changes, by §3 throughout the
interpolation. On the rim of [a,b] × [0,V′] move the target
from zero to αF(v) by using αF(λv), 0≤λ≤1. The pushed difference
continues to miss zero by the same estimate. At the end the
unpushed difference is

    A(u,v)−αF(v) = i(βE(u)−F(v)).

It misses zero on the entire rim. The vertical cuts give this on
the sides. On top |F|=s while |βE|<s since b<U. On the bottom
F=0 and E≠0. Thus for sufficiently small pushes we can remove
the displacement at the end without changing the winding.

Finally βE stays on the closed right by the axis hypothesis,
whereas F lies on Γ. Moving βE a little into the open right gives
a nonvanishing difference on the **whole strip**. Its boundary
winding is zero, hence so is the unpushed end winding by compact
separation on the rim. The interior may include arbitrarily many
zeros before this displacement. This proves D₁₀=D₀₀.
[ShellLift](../SquarePeg/ShellLift.lean) proves the rim lift from
the indicated approximation, size and separation hypotheses.

Apply the same argument after the conjugation and interchange of
§4 to get D₀₁=D₀₀. This contradicts (2) and proves the closure
claim of §1 for H. Reflection without reversing the parameter
interchanges the predictions and the left and right domains.
This proves the G claim separately.

## 6. Strict samples and genuine contacts

At the point supplied in S one has H≤0 and |Δ|≥r−s. Approaching
it by strict samples in B proves the assertion with |Δ|>cr for
every c<1−1/√2. If H=0 we already have the indicated genuine
contact. We do not infer a strict sign at the limiting length.

Otherwise suppose **no** H contact anywhere in B has |Δ|≥r−s.
On u=U, v≤V′ we have |Δ|≥r−s, so H>0 throughout by the axis
condition and connectedness. Likewise on v=V, u≤U′. The point
in S must therefore be on an inner cut, say v=V′, with strict
H<0. The case u=U′ is identical with the endpoint roles exchanged.
Put P=F(V′). On this row both ends u=0,U have H>0 by the axis
and outer-edge arguments. If u₀ is our negative sample and
(a₀,b₀) the negative component containing it, then

    0<a₀<u₀<b₀<U,
    |E(a₀)−P|, |E(b₀)−P| < r−s ≤ |E(u₀)−P|.

At both ends of this excursion A is on Γ. The order is strict
in parameter even for a wild arc. More generally, if contacts
of length at least h are absent in B for some 0<h≤r−s, both
endpoint distances above are <h.

On a sufficiently small one-sided closed interval of anchors
near V′ the same positive, negative, positive samples at 0,u₀,U
persist. By shortening the test intervals a little we can keep
them strictly separated and away from zero. Apply
[connected projection](../SquarePeg/RootProjection.lean) twice,
with the first family as base the second time. This gives one
compact connected family of pairs of genuine H triangles covering
that anchor interval, each pair with P in common as an acute
vertex. The two other endpoints are on opposite parameter sides
of u₀. Each chord length has a positive minimum on this family.
Under square exclusion each missing sign is constant on this
connected family by continuity. No relation between the two signs
is asserted.

## 7. A sweep over a long arc when all contacts are short

Assume no H contact in B has length at least h, with

    0<h<r−s,     0<b<r−s−h.

Use the v=V′ case of §6. Take the **last** v₀ before V′ with
|F(v₀)−P|=b. It exists since |F(0)−P|=s>b. On [v₀,V′] we
have |F(v)−P|≤b, so

    |F(v)| ≥ s−b > h,
    |E(u₀)−F(v)| ≥ r−s−b > h,
    |E(U)−F(v)| ≥ r−s > h.

Hence all three sample signs in §6 persist on this entire interval.
At 0 the axis gives the positive sign, at u₀ and U use connectedness
starting at V′. Thus the paired connected family covers a common
acute anchor arc of diameter at least b, even with unboundedly many
radial returns. In particular take b=(r−s)/2 if h≤(r−s)/4.
[ExcursionPair](../SquarePeg/ExcursionPair.lean) treats this step
given the anchor set, the endpoint estimates and the negative witness.

There is also an approximation on a **single specified diagonal**.
For each pair over v write Y=F(v), X for its first E contact
endpoint. The axes give

    ρ(αY)≤0≤ρ(αX),     ρ(βX)≤0≤ρ(βY).

Consequently both segments [αY,αX] and [βY,βX] meet Γ. Apply
[root projection](../SquarePeg/RootProjection.lean) twice on the
same compact connected pair family, using affine parameters and
reversing the second segment as needed. This gives simultaneous
points on Γ within h/√2 of **both** predictions for the diagonal
(0,Y), in one compact connected family covering the anchor arc.
For h≤(r−s)/4 and b=(r−s)/2 all four points are distinct, since
|Y|≥s−b>2h, the predictions are |Y| apart and their distances
to the diagonal endpoints are |Y|/√2. The roles interchange if
u=U′ is the selected cut, with the same segment comparisons.

This bound does not give a limit at fixed positive size. At fixed
r the admissible h must exceed the lengths of all actual H contacts
in B, including the two already produced. Taking r to zero also
shrinks the specified diagonal.

The analogous G conclusion may use the **other** inner cut or
a different excursion. The proof uses the full equal-radius box
for the length alternative. A single smaller mixed rectangle in
§8 of the preceding paper need not contain the long sample.
Neither the closure witnesses nor the two short contacts have
been matched on a common full diagonal. C4 and ROOT remain open.
