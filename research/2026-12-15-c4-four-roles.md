# C4-G · Four strict tests at one vertex

December 15, 2026. **Paper theorem under square exclusion.** The
[earlier arguments](2026-12-15-c4-shared-vertices.md) used different
intervals for the two triples of roles. Here all four tests are strict
on one interval. On that same interval we can also move the second
endpoint of each acute diagonal through a strict crossing. The two
second endpoints remain separate. [Section 8](2026-12-15-c4-complementary-acute.md)
forces opposite multipliers at a possibly different shared anchor.
C4 and ROOT are open.

## 1. Precise conclusion

Let γ be a Jordan parametrization of period one, Γ its image. Assume
there is no inscribed square. A genuine right-isosceles triangle on Γ
has one missing square corner off Γ. Write R or A according as a
specified vertex of the triangle is right or acute, and + or − for the
side of the **missing** corner, positive in the chosen left domain.

For every η>0 there is a nondegenerate closed arc of anchors P on Γ
and a compact connected family projecting onto that arc. Over each P
in this family there are four genuine triangles sharing P, one in
each role A+, R−, A−, R+. Each comes from strict tests with the
same directed endpoint choice for that role throughout the arc.
Their leg lengths lie in [h,η) for a common h>0 depending on the
family. Distinct roles require distinct triangles. All their vertices
on Γ can be confined to a common parameter arc of arbitrarily small
length. In fact there is a single parameter p₀ every neighborhood of
which contains such families at arbitrarily small scales.

There is no claim of a continuous selection, a common value of h across
scales, or that p₀ itself occurs as an anchor. No global minimum family
or control on radial returns is assumed.

## 2. Chord phase and the four tests

For x<y<x+1 set B=γ(x), T=γ(y) and

    C=B+i(T−B),     D=T+i(T−B).

Take ρ to be signed distance to Γ, positive on the left. The pair
(ρ(C),ρ(D)) never vanishes. Use a continuous lift f of its argument
in **quarter turns** on this strip. By [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340)
the shift f(x+1,y+1)−f(x,y) is 4m with m odd. Reversing the
parametrization and changing the positive domain sends the lift to
f(−x,1−y)+2 up to full turns. Choose the orientation with m>0.
The exterior version of the [two-disk argument](2026-12-15-c4-shared-vertices.md#stronger-follow-up--paired-triangles-over-an-arc-of-shared-acute-vertices-paper-proof)
is needed if the left domain is unbounded.

Restrict to gaps 0<y−x<δ with δ<1/4 small enough that every leg
length is below η. Every open parameter interval contains **both
ends** of a chord in this strip with f<1 or f>4. Indeed the disk
argument gives values within 1/8 quarter turn of 1/2+4j for some
integer j. This uses the actual lift. No choice of label shared by
different intervals is needed.

At an anchor t call a role strict if either its incoming column
x ↦ f(x,t) takes values strictly below and above c, or its outgoing
row y ↦ f(t,y) does so at 5−c. Here are the exact levels used.

| c | role at t | incoming contact | outgoing level | outgoing contact |
|---|---|---|---|---|
| 1 | A+ | C | 4 | D |
| 2 | R− | D | 3 | C |
| 3 | A− | C | 2 | D |
| 4 | R+ | D | 1 | C |

For example at incoming 1 it is C that lies on Γ. The right angle
is at B, and D is in the left domain. At outgoing 4 it is D that
lies on Γ. The right angle is at T, and C is in the left domain.

## 3. A transition with complementary bounds

Suppose every t misses some role. No row or column can contain both
a sample below 1 and one above 4. Call an anchor low if **both**
its row and its column contain a sample below 1, high if both have
one above 4. These open disjoint sets have dense union. To see this,
in any interval choose a whole chord with one of the two extreme
values. A smaller open interval about its initial endpoint has that
type of outgoing sample throughout. Choose another whole extreme
chord there. The row prohibition makes it of the same type. Its
terminal endpoint now has both samples.

Translating two incident chords by large integers of either sign
gives a low anchor a followed by a high anchor b. Take the supremum
p of the low anchors below b. Openness gives a<p<b and a sequence
of low anchors approaching p from the left. Density gives high
anchors approaching from the right. Pass separately to subsequences
with constant missed roles c and d.

At each selected low anchor the **entire** column is ≤c and the
entire row is ≤5−c. Otherwise the corresponding low sample would
give the missed crossing. At the high anchors the bounds are ≥d
and ≥5−d. Pass to p with any fixed other endpoint in the open
strip. We get d≤c from the column and 5−d≤5−c from the row.
Consequently d=c and

    f(x,p)=c    for every p−δ<x<p,
    f(p,y)=5−c  for every p<y<p+δ.

The same one-sided bounds hold on the selected sequences for **all**
admissible chords there. This scalar alternative is
[`four_roles_or_pinned`](../SquarePeg/RoleTransition.lean).
Its regularity input needs only separate continuity inside the strip.

In the original units of turns the possibilities are
(1/4,1), (1/2,3/4), (3/4,1/2), **and (1,1/4)**. For the increasing
good-label transition of PR #225 normalize the adjacent labels to
0 and 1. A high terminal sweep reaching strictly below 1/2 from
above 1 crosses 4,3,2 in quarter turns. Its only possible miss
is c=1. Such terminal anchors accumulating at the transition can
be approximated by simultaneous high anchors, preserving both
strict inequalities by openness and density. The high column sample
excludes low anchors nearby. Comparing to the accumulating low
anchors gives the pair (1/4,1). Likewise a low initial sweep
strictly above 3/4 crosses outgoing 1,2,3 and gives the same pair.
This reasoning needs no uniform margin along a sequence. Equality
in those sweeps by itself gives no third strict crossing. The full
four-case argument below includes incoming 1/2 and all other endpoints.

## 4. Ruling out every pinned pair

Translate γ(p) to 0. Write B=γ(x) on a short preceding arc. If
c=1 or 2 take tₙ from the high sequence to the right of p, and
if c=3 or 4 take it from the low sequence to the left. Put Tₙ=γ(tₙ).

| c | corner vanishing at p | z | w | bound at tₙ |
|---|---|---|---|---|
| 1 | C | 1−i | i | f≥1 |
| 2 | D | −i | 1+i | f≥2 |
| 3 | C | 1−i | i | f≤3 |
| 4 | D | −i | 1+i | f≤4 |

Thus zB belongs to Γ. For **each fixed compact subarc** of the open
preceding arc, all sufficiently late chords (x,tₙ) are admissible,
and f(x,tₙ) is uniformly within 1/2 of c by joint continuity.
The table gives ρ(zB+wTₙ)≤0 throughout that subarc. This follows
from the cosine for C and sine for D, including zero. No estimate
is needed on arcs moving into p with n.

In a local parameter chart the image B ↦ zB runs along one side of
p, covering a whole germ there. This follows by continuity and
injectivity of the inverse parametrization composed with that map,
and strict monotonicity of an injective real interval map. Orient
this image arc by Γ, regardless of the direction of the map.
Pass to a subsequence Tₙ/|Tₙ|→e. There is a fixed secant U to V
in the oriented image, away from 0, with det(V−U,we)>0.

* If the image is forward, it contains Tₙ eventually in the high
  cases, and zTₙ eventually in the low cases. In both rows of
  multiplier choices, det(e,we)=det(ze,we)=1. Choose V from the
  appropriate sequence and then U closer to the origin in parameter.
* If the image is preceding, multiplication by z carries sufficiently
  small preceding points into that same germ. For a sufficiently
  small nonzero point X all iterates through z⁶X stay there. Their
  directions include two independent directions and their negatives,
  since the rotation is −π/4 or −π/2. For some such point U we have
  det(−U,we)>0. Choose V nearer 0 in parameter. This allows even a
  dilating image on the same side.

The direction and ordered-secant arguments are formalized in
[GermTranslation](../SquarePeg/GermTranslation.lean). The following
last step uses planar topology on paper.

Rotate we upwards. Between U and V the arc travels a net positive
horizontal distance. Cut out a left-to-right crossing of a vertical
strip between their abscissae by taking the last left hit before
the first right hit. Close it above by the two sides and a high
horizontal edge. This simple closed curve is positively oriented,
so its interior locally agrees along the open crossing with the
left side of Γ (local Jordan separation, or a Schoenflies chart).
The part of the crossing in the closed middle third of the strip
is a positive distance from Γ outside the open crossing.

A line parallel to wTₙ through a fixed point on the strip midline
meets the crossing for large n. All hits are in the middle third
since the heights are bounded and the lines become vertical. At
the topmost hit, translating by wTₙ goes into the capped interior.
Indeed the segment upward to the high edge misses the crossing and
stays between the sides, and the translation length tends to zero.
By the separation just noted this short open segment also misses
the rest of Γ, hence lies in the left domain. The crossing lies in
a fixed compact image subarc whose preimage stays away from p.
This contradicts ρ(zB+wTₙ)≤0 there, even with equality allowed.

## 5. Keeping one anchor throughout

All four strict tests therefore occur at one t. The eight strict
sample inequalities persist on a nontrivial closed anchor interval.
Each pair defines a rectangle entirely in the strip, reversing
the free parameter if necessary. On each rectangle the lifted
phase minus its level has opposite strict signs on the free ends.
Start with the anchor interval. Pull the first equation back over
this base, take a compact connected root family projecting onto
the base and repeat with that family as base for the next test.
[`root_projection`](../SquarePeg/RootProjection.lean) proves this
step for any compact connected metric base, even for weak endpoint
inequalities. The last family retains every preceding projection.
Each leg has a positive minimum by compactness and injectivity.
Taking δ small and shortening the anchor interval confines every
contact parameter to a short common arc by uniform continuity of
γ and its inverse. Take intervals of lengths tending to zero and
a convergent subsequence of their centers modulo one to get p₀.

## 6. Moving the second acute vertex

Fix an interior P. For each acute test use V for the right vertex
and W for the other acute vertex. For the outgoing test put ε=1,
for the incoming test ε=−1. Then

    W=K(V)=P+(1+εi)(V−P),     M=P+εi(V−P).

Here M is the missing point. Trim the strict sweep to a compact
V arc I with the phase inside a small open band around the specified
axis and straddling it at the two ends. This is possible by taking
the last and first hits of two nearby levels in traversal order.
Then M has the designated strict sign throughout, and K(V) crosses
Γ in the sense of strictly opposite endpoint signs.

**Swap the variable by intersection degree.** The contacts of K(I)
on Γ are a compact relatively open and closed part of Γ ∩ K(Γ),
because the two endpoints miss Γ and K is injective. Cover this part
on Γ by finitely many disjoint closed parameter intervals J with
the contacts in their interiors and their endpoints off K(Γ).
Indeed the remaining contacts form a disjoint compact set. Take a
small open neighborhood of the chosen part avoiding that set, cover
the chosen part by finitely many smaller open arcs with closures in
the neighborhood and merge overlapping or touching closures. The
neighborhood can avoid P, a contact from outside I. It can be so
small that M evaluated at K⁻¹(W) retains the designated strict
sign on all J. It can also avoid any parameter outside the desired
short arc containing the three genuine vertices.

Here are degree details for arbitrary Jordan arcs. On I times the
parameter circle take the difference map

    (v,w) ↦ K(γ(v))−γ(w).

Its degree at zero modulo two is one. Cut the second circle at P
and compute winding on the boundary of the rectangle. The cut
edges cancel and the two remaining windings are those of Γ about
the endpoint images, one odd and one zero. By excision and
additivity some I × J has odd degree. For this J every zero on
the full first circle times J lies in the interior of I × J.
Extend to that cylinder by excision, cut the first circle outside I
and compute in the other order. The endpoints of J lie on opposite
sides of K(Γ). This proves a **strict** crossing on the original
diagonal space. With α=1/(1+εi),

    G(P,W)=ρ(P+α(W−P))      changes sign across J,
    H(P,W)=ρ(P+(1−α)(W−P))  keeps the designated strict sign.

Every zero of G on this interval gives an original right vertex V
in the interior of I, with the same directed role and lifted level.
All these properties persist for P in a smaller closed nondegenerate
interval by strict inequalities, compactness and exclusion of zeros
on the complementary V arc. Thus both acute tests can be replaced
in §5 by actual diagonal tests simultaneously with the two right
tests. In particular the four connected choices can be made using
the same anchor throughout this change of variables.

**What happens on reversing a test.** On the resulting P × J
rectangle either a fixed W admits a strict sign change of G as P
varies, persisting on an open W interval, or some W₀ has G(P,W₀)=0
for every P. In the second case, with no reverse crossing, choose
W₀ on the boundary of the open projection of {G<0} to J. This
projection and the projection of {G>0} are disjoint nonempty open
sets. At W₀ continuity forces all values to vanish. There are
Wₙ≠W₀ tending to W₀ with G(P,Wₙ)≤0 for all P. These alternatives,
including connected projection in the strict case, are formalized
in [ReverseCrossing](../SquarePeg/ReverseCrossing.lean).

The exceptional case embeds the entire anchor arc back in Γ by
the similarity P ↦ W₀+(1−α)(P−W₀) of ratio 1/√2. Its image arc
translated by α(Wₙ−W₀) stays outside the open left domain.
Pass to a limiting unit direction v of those translations. By the
strip argument in §4, every oriented secant S of the open image
arc satisfies det(S,v)≤0. Hence this image, and in turn the original
anchor arc, has a monotone linear projection. A constant projection
on a subinterval would be a straight subarc.

## 7. Why the second endpoints can stay apart locally

For one P, the opposite-sign contact sets of W are disjoint under
square exclusion. With equal α a common W would give incompatible
signs at the same missing point. With conjugate α the two right
vertices would be both square completions on Γ. We can take the
two J intervals disjoint already in the covering step and retain
disjointness on shrinking the P interval. A proof of a square must
break this separation by additional geometry.

For a local check consider the simple polygon in the listed order

    (−1,0), (0.5,0), (0.9,−0.1), (1.1,0.1), (1.9,−0.1),
    (2.1,0.1), (2.5,0), (2.5,2), (1.5,2), (1.5,1),
    (0.5,1), (0.5,1.5), (−1,1.5).

Close it to the first point. For P=(p,0), W=(k+u,k), k=1 or 2,
|p|,|u|≤0.02 and ε=1, the potential right vertex is

    V=(k+(p+u)/2,(p−u)/2).

It lies near the middle of the edge y=x−k, with signed offset
y−x+k=−u. The missing point is ((p+u)/2,k+(u−p)/2), strictly
inside for k=1 and outside for k=2. The W tests are strict over
the same P interval. Neither has a strict reverse test. The roots
are exactly W=(1,1) and W=(2,2), respectively. Even the original
V sweeps are strict since K((k+s,s))=(k,k+2s−p) crosses the
horizontal edge near each W as s runs from −0.02 to 0.02.
This polygon itself contains a square, for instance with vertices
(0.5,0), (1.5,0), (1.5,1), (0.5,1). It checks only the local
inference from two strict acute tests.

The remaining problem is to force coincidence of **both** acute
vertices with complementary right vertices, or a connected family
of genuine triangles with a change of missing sign away from
collapse. Connected tuples of different triangles do not give
that family. Neither the proof nor the example controls the ratio
of the two diagonal scales in a sequence of shrinking neighborhoods.
