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

In the short-contact case §8 places two further genuine curve
points on **opposite initial arms** over one connected family.
They give a new long diagonal. The predictions for this diagonal
are a point of the short segment and a perpendicular vector at
the origin. Neither is guaranteed to lie on the curve.

Sections 11–12 show that over a shorter arc the two short
connectors can retain one common winding index, hence the same
assignment of arms to the rotated hits.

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

## 8. The two approximate corners can be put on opposite arms

Here is a stronger version of §7. In §§8–10 use the case v=V′
of that argument when applying the estimates to H. The conjugation
and arm interchange of §4 reduces the other case to this one.
Reflect first for G. We give the argument for an E
endpoint X and an F endpoint Y, with the segment

    L(t)=Y+tD,      D=X−Y,       0≤t≤1

inside the open radius-r disk and avoiding zero. In §7 take
h≤(r−s)/4, b=(r−s)/2. Then |Y|≥s−b>2h, |D|<h and
|X|,|Y|<r. The argument also works over **any compact connected
base** of such pairs in the initial arms, varying continuously.
Write C for the loop following X through zero to Y in curve order,
then L from Y to X. At the origin C has only the original oriented
Jordan germ. Call its local left index n. Its right index is n−1.
These integers are constant over the base. Indeed all the loops
share a fixed initial portion on each side of zero and the rest
is uniformly separated from zero. Use a common near probe on each
side and local constancy of winding. The arcs in the loops depend
continuously on the pair by the inverse parametrization.

There is a compact connected cover of the same base with
simultaneous parameters t,q in [0,1] such that

* if n≠1 we can require Z=αL(t) on E and W=βL(q) on F,
* if n≠0 we can require Z=αL(t) on F and W=βL(q) on E.

Here E and F stop at U,V. When both conclusions apply, use
separate parameters for them. We can carry all these choices for
**both** short chords of §7 together by successively taking each
new cover as the base. Connected cover means a compact connected
set of the enlarged tuples projecting onto every original tuple.
It does not require continuous selection.

**Index calculation.** Work in the oriented Jordan chart of §3.
For the loop αC its incoming arm lies weakly above the horizontal
axis and its outgoing arm weakly below by the axis hypotheses.
Apply the shears (x,y)↦(x,y+ε|x|) on the incoming image and
(x,y)↦(x,y−ε|x|) on the outgoing image in the chart. Each formula
extends to an orientation-preserving homeomorphism. These arms now
lie in the required open sides except at zero. For the closing
segment join their displaced endpoints by a straight segment in
the physical plane. It converges uniformly to αL and stays away
from zero. Use sufficiently small ε throughout, with the images
in a fixed chart and inside the radius-r disk since s<r
bounds the original transformed loops.

The left index of the perturbed oriented germ is still n. To
check this without a tangent, choose a fixed nonzero interior
point on the common incoming portion sufficiently near zero.
A small neighborhood there sees only a single embedded arc,
uniformly over the base and small ε. Transport a left probe by
the incoming shear. It stays off the loops throughout the
deformation. Its index starts at n since multiplication by α
preserves orientation. The local left index is constant along
the embedded germ to zero by local Jordan separation. At zero
the oriented germ travels from above to below the horizontal
axis, so its left side contains the short positive horizontal
ray. This follows also by closing the two first hits of a tiny
chart circle by the counterclockwise arc from the lower hit to
the upper hit, which passes the positive horizontal ray.
Thus a probe on F near zero sees n, a probe on E sees n−1.
For βC use the opposite two shears and reverse the probe roles.
At the first hits of radius r the probes see zero index.
The estimates and tiny probe parameters can be chosen uniformly
on the compact base for each fixed ε.

**Connected intersections.** Move each indicated probe out along
its arm, starting at the tiny positive parameter and ending at
the first radius-r hit. The two perturbed transformed arms miss
this whole path. The degree of the difference between the
perturbed closing segment and the probe on their parameter
rectangle is therefore, up to sign, the initial index. Indeed
adjoin the other two arms along the loop parameter. The two
seam edges cancel, the end windings give the index difference,
and excision removes the added arms which have no zeros. No
rectangle boundary zero is possible, including at the endpoints
of the segment. This gives nonzero integer degree for exactly
the choices asserted above whenever the indicated index is nonzero.

On the compact zero set any clopen part has locally constant
fiber degree by isolation, compactness and degree stability.
It is constant on the connected base and vanishes if the part
misses any fiber. Thus [full projection](../SquarePeg/DegreeComponent.lean)
gives a connected cover. Apply it successively for all desired
intersections with the same ε. To remove ε include all probe
parameters from zero to the first hits in the ambient product.
Use the sum of the unperturbed intersection errors as a single
nonnegative continuous residual. On the covers this sum tends
uniformly to zero. [ProjectionLimit](../SquarePeg/ProjectionLimit.lean)
gives an exact connected cover at zero error. Neither segment
can meet the origin, so no probe collapses there. The proof
allows t or q to be an endpoint after passage to the limit.

## 9. Predictions for the new diagonal

For the actual opposite-arm points above, direct calculation gives

    αZ+βW = i(t−q)D/2,      βZ+αW = L((t+q)/2),
    |Z−W| ≥ |Y|−|D|.

For the last inequality, Z−W equals i times Y plus i times
((t+q)/2−i(t−q)/2)D. The coefficient of D has modulus at most
one since (t²+q²)/2≤1. See [RotatedContacts](../SquarePeg/RotatedContacts.lean).
In §7 this gives |Z−W|>s−b−h>h. In the first assignment (n≠1)
the small perpendicular vector is the **H prediction** on this
straddling diagonal. Hence absence of long H contacts forces
t≠q, with one strict order on the entire connected cover.
In the second assignment it is the **G prediction**. Here absence
of long H contacts instead precludes the midpoint from lying on
the curve. A coincidence t=q in general puts one prediction at
zero. The midpoint L(t) may still be off the curve.

There is a further side constraint. In the first assignment
βZ=L(t)/2 and αW=L(q)/2 are both weakly right by the axes.
In the second they are both strictly left in §7 since |Z|,|W|
are at least (s−b−h)/√2>h and long H contacts are excluded on
the axes too. Thus if the two short contacts allow different
assignments, the half-scaled segments from Y/2 to their respective
endpoints contain a point of Γ on their union by continuity.
No matching of the two segment parameters follows.

**Pointwise check.** Mark the parts of L on each initial arm.
These two compact parameter sets are disjoint. There are only
finitely many complementary intervals with endpoints of different
labels by their positive separation. Each such interval is a
bridge in one open cap of the initial crosscut in the radius-r
disk. Orient it from F to E. Closed through zero it makes a
simple loop of left index 1 for the left cap and 0 for the right
cap, since the other cap connects to the outside and the local
jump is one. Reversed bridges contribute with a minus sign.
The remaining pieces have endpoints of one label and avoid the
other label. Closed along their own arm they have zero index at
zero, since the other arm runs out to radius r disjointly.
Adding loops cancels the inserted arc traversals. Thus n counts
the left bridges with sign, and 1−n counts the right bridges.
Selecting a shorter bridge need not preserve the original H
contact or give a connected selection.

## 10. Different indices at the actual excursion endpoints

Return to the actual endpoints a₀,b₀ in §6 with fixed P=F(V′).
Assume absence of H contacts of chord length ≥h, 0<h<r−s.
If the two left indices n(a₀), n(b₀) from §8 differ, then
for some j in {a₀,b₀}, 0<t≤b₀ and 0<λ<1 we have

    E(t)=(1−i)P+λ(E(j)−P).

In particular E has already returned to within h of the point
(1−i)P on the outer circle by b₀. This uses the original
negative excursion. Arbitrary pairs obtained by connected
projection need not bound such a component.

Indeed let K run along E from a₀ to b₀ and close by the segments
E(b₀)→P→E(a₀). Its index at zero is n(a₀)−n(b₀) by cancellation
of the common arms. For T(z)=αz+βP the loop T(K) therefore has
nonzero index at βP. The open excursion maps strictly to the right.
Both closing edges stay within h/√2 of P, away from the closed-left
path βF from βP back to zero, since

    |βF|≤r/2,      s−r/2=(r−s)/√2>h/√2.

Hence the index of T(K) at zero is also nonzero. If the closed-left
path αE on [0,b₀] missed both closing edges it would miss all of
T(K). Pulling back gives nonzero K index throughout E([0,b₀])+iP.
But at a point of E([0,b₀]) maximizing projection on iP the translated
projection strictly exceeds that of all of K, since P has projection
zero and the original maximum is nonnegative. This is impossible.

Pull back the intersection with a closing edge to obtain the
displayed equality with 0≤λ≤1. The case λ=0 would reach radius
r before U. We have |E(t)|>r−h>h, so αE(t) is strictly left by
the axis hypothesis and contact exclusion. This also excludes
λ=1, which would put it on Γ.

**Review and next step.** Euclid proposed the opposite-arm and
index arguments. Independent checks by the lead and turn confirmed
the local winding signs, the degree continuation and the strict
endpoint exclusions. Scale checked the bridge decomposition.
The next two sections rule out unequal indices at the smaller
threshold and select simultaneous pairs carrying the same index.

## 11. The indices must agree in the short-contact regime

The return in §10 admits a stronger obstruction. Suppose no H
contact in B has length at least h. Fix **any** Y=F(v), v≤V′,
with

    s+2h ≤ √2 |Y|.

For two parameters a≤b in (0,U) with |E(a)−Y|, |E(b)−Y|<h,
assume H(u,v)≤0 throughout [a,b]. Then the two local indices
of §8 are equal. In particular at P this rules out the unequal
indices of §10 for h≤(r−s)/2, including equality.

Form K as before with Y in place of P. Each point of K lies
within h of F([0,v]). This is immediate on the closing edges.
At each E(u) on the excursion, H(u,0)≥0 and H(u,v)≤0 give an
H zero on that same initial F arc, necessarily of length <h.
Thus K lies inside the open disk of radius s+h about zero.

Consider the connected set of targets

    Z(w)=i(Y−F(w)),     0≤w≤v.

Each is at distance at least √2|Y|−s≥2h from Y, so misses the
closing edges. At a putative hit E(u)=Z(w) we would have

    αE(u)+βY=βF(w).

The left side is weakly right and the right side weakly left.
It would be a long H zero, impossible. This argument allows
interior zeros of H on the excursion.

If the indices differed, K would have nonzero index at Z(v)=0,
hence at every Z(w). The first disk now gives |Y−F(w)|<s+h for
every w. Using the same h approximation once more puts all of K
in the open disk of radius s+2h about Y. Yet Z(0)=iY has distance
√2|Y|≥s+2h from Y and would have nonzero index. This contradiction
proves equality without any assumption on later returns to zero.
[ExcursionIndex](../SquarePeg/ExcursionIndex.lean) proves this
obstruction to a nonliftable argument for the loop, including
the sign change, the moving targets and both disk bounds.

## 12. Keeping one common index as the anchor moves

For 0<h<(r−s)/2 take the terminal arc of §7 with

    b=(r−s−2h)/√2.

Then b<r−s−h and √2|Y|≥√2(s−b)=s+2h. On this entire arc there
is a compact connected pair family as in §7 with **one and the
same integer n for both short connectors**. If h≤(r−s)/4 the
arc has diameter at least (r−s)/(2√2).

Indeed each row has positive H at 0 and U and negative H at u₀.
Label each H zero by the local index of §8. The labels are locally
constant on the compact total zero set, since each connector
stays away from zero, both arms stay off the collapsed endpoints
and the near probes can be chosen locally in common. There are
only finitely many labels. By §11 every negative component has
two endpoints with equal label.

On a fixed row the signed scalar degree on [0,U] is zero
**separately for each label**. Partition by finitely many points
off the zero set so that each cell meeting it carries just one
label. Such a partition exists by compactness and separation of
distinct label sets, taking disjoint finite unions of isolating
intervals with endpoints off the zero set. Give a zero-free
negative cell the label of the ends of its negative component.
A positive zero-free cell contributes nothing. Each cell contributes
the negative indicator at its left endpoint minus that at its right
endpoint. At every negative partition point the adjacent cells have
the same label, by taking the nearest zeros on either side and
using §11. The two contributions cancel. No enumeration of the
negative components is needed.

On [0,u₀] the degrees sum to −1. Choose a label with nonzero
degree. On [u₀,U] its degree is the opposite by the preceding
calculation. Both localized degrees are constant on the anchor
interval by clopen isolation and the strict endpoint signs.
Apply [component projection](../SquarePeg/DegreeComponent.lean)
for the selected label on the first interval and then on the
second over the resulting compact connected base, as in §8.
This gives the asserted simultaneous family. The construction does
not require the maximal negative component endpoints to vary
continuously. In §8 we can now impose the **same arm assignment**
for the new long diagonal on each side of u₀.

**Review.** The two-disk obstruction strengthens the earlier
return argument. Euclid and turn independently checked the index
contradiction. Euclid supplied the per-label degree cancellation.
The remaining question is whether the two ordered intersections
can be forced to coincide, or their missing signs forced to change
along a protected family. The common integer alone identifies
neither of the other acute endpoints. C4 and ROOT remain open.
