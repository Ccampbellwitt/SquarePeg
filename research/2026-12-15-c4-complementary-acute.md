# C4-G · Opposite orientations at a common acute vertex

December 15, 2026. This is §8 of the [four-role argument](2026-12-15-c4-four-roles.md).
References to §§1–7 are to that note. The
[PR #225 follow-ups](2026-12-15-c4-shared-vertices.md) supply the two-disk
construction for either complementary domain.

**Paper theorem under square exclusion.** There are arbitrarily small
compact connected families of pairs of genuine triangles sharing an
acute vertex P. The missing corners have opposite signs and the two
orientations at P are opposite in the following precise sense. Write

    K[σ]_P(V) = P+(1+σi)(V−P),    M[σ]_P(V) = P+σi(V−P),    σ=±1.

The triangles are (P,V,W), with right vertex V, W=K[σ]_P(V) on Γ and
missing corner M[σ]_P(V). One uses σ=+1 and the other σ=−1. In each
family P projects onto a nondegenerate closed parameter interval.
The two tests are strict throughout that interval. For each test the
right vertex V varies on a fixed closed parameter interval disjoint
from the anchor interval, ρ(K[σ]_P(V)) has opposite strict signs at
the two free endpoints, and ρ(M[σ]_P(V)) has a fixed strict sign on
the whole rectangle. V may precede or follow P for either multiplier.
The theorem does not prescribe which multiplier has positive missing
sign or put these pairs on the interval from §1.

The two second acute vertices still need not agree. All genuine
vertices can be confined to an arbitrarily short common parameter
arc, with both legs in [h,η) for arbitrary η>0 and some family-dependent
h>0. We use the orientation and quarter-turn lift f of §2.

## 8.1. Strict tests and the transition

Fix a small parameter radius R<1/8. Allow a strict test at P with V
on either side of P within distance R in a lifted chart, excluding P.
Suppose no anchor has two such tests with opposite multipliers and
opposite missing signs. We will derive a contradiction. As in §2 choose
a strip width δ, now strictly smaller than R. A strict crossing of one
of the indicated acute levels of f on the corresponding slice gives
a strict test by trimming to a
narrow band around the level where the other coordinate has constant
strict sign, with values on opposite sides at the ends. For a fixed
initial anchor the acute test is K[+1] at outgoing levels 2 (negative
missing sign) and 4 (positive). For a fixed terminal anchor it is K[−1]
at incoming levels 1 (positive) and 3 (negative).

Call an anchor low if both its incoming column and its outgoing row
contain values <1, and high if both contain values >4. These open sets
are disjoint by the supposition. Their union is dense, with the
following adjustment to §3 since now a single row may have both
extremes. The open set of anchors having some extreme (<1 or >4) in
the row is dense by the whole-chord property of §2, and likewise for
columns. In any interval take a smaller open interval where a row
extreme and a column extreme of fixed respective types persist.
If the types differ, choose a whole extreme chord inside that smaller
interval. If its type is the row type, the terminal endpoint now has
both samples of that type. If it is the column type, use the initial
endpoint instead.

As in §3 use positive monodromy to obtain a low anchor followed by a
high anchor, and a transition p with low anchors approaching from the
left and high anchors approaching from the right. At a low anchor
either the whole column is ≤1 or the whole row is ≤2, for otherwise
we obtain K⁻ positive and K⁺ negative. At a high anchor either the
whole column is ≥3 or the whole row is ≥4, for otherwise we obtain
K⁻ negative and K⁺ positive. Pass on each side to a sequence with
one fixed alternative. Two column bounds are incompatible by taking
limits at p with the other endpoint fixed, as are two row bounds.
A low row ≤2 and high column ≥3 contradict each other on the chord
from the low to the high anchor. Thus we have low columns ≤1 along
the left sequence and high rows ≥4 along the right sequence. In
particular

    f(x,p) ≤ 1,      f(p,y) ≥ 4       (p−δ<x<p<y<p+δ).

The scalar statement, including the one-sided approximating bounds,
is [`complementary_or_split`](../SquarePeg/RoleTransition.lean).

## 8.2. Sign control from absence of strict tests

We detail a local observation used for both strict alternatives.
Write x,V,W interchangeably for parameters and their points on Γ
when forming complex expressions. Let I be an open interval of
anchors on which **both signs** of K[σ] occur by strict tests. Then
K[−σ] has no strict test of either sign at any x in I. For a fixed x
the function ρ(K[−σ]_x(V)) cannot take both signs on either open
half of the R-window about x. Indeed on a compact segment between
strictly opposite values the zero set is compact, and the missing
corner is nonzero in signed distance on that set by square exclusion.
Cover the zeros by finitely many open intervals on each of which the
missing sign is fixed, with closures retaining that sign and avoiding
the two end samples. Merge overlapping or touching closures. Each
merged interval still has fixed strict missing sign, and the ends
are nonzeros since the zeros lie in the open union. Some interval
must have opposite signs at its ends. This also handles entire
intervals of zeros.

In particular, throughout the region

    W ∈ I,       0 < σ(V−W) < R        (parameter differences),

we have ρ(K[−σ]_W(V)) ≤ 0. For σ=+1 a short forward chord W,V
from the two-disk construction for the **opposite** domain (traversed
backwards) has both endpoints shifted by −i(V−W) strictly on the
right. For σ=−1 take the forward chord V,W instead, whose opposite
shift is i(V−W). Such samples occur with both endpoints in every
open subinterval of I. If a positive value existed it would persist
with V fixed on an open interval of W, contradicting the preceding
one-sided sign property at one of these sample anchors.

A second consequence concerns the inverse of K[−σ]. Put

    H(x,W) = ρ(x + (1+σi)(W−x)/2).

There is a fixed small r>0 such that

    H(x,W) ≥ 0     for x ∈ I and 0 < σ(W−x) < r.

Choose r by uniform continuity of γ and its inverse so that every
genuine inverse point x+(1+σi)(W−x)/2 for |W−x|<r in parameters
has parameter distance <R from x. For fixed x, H cannot take both
strict signs on the indicated half-window. Otherwise consider a
closed W subinterval there between opposite signs. On this interval
the inverse points trace an arc whose endpoints are on opposite
sides of Γ. Apply the intersection-degree swap of §6, starting now
with that inverse arc and cutting the other parameter circle at x.
In detail the mod-two degree of

    (W,V) ↦ x+(1+σi)(W−x)/2 − V

is one, with W on the chosen subinterval and V on the whole curve.
Its V contacts all have parameter distance strictly between 0 and R
from x. They form a compact clopen part of the intersections of Γ
with the full inverse curve, since the W endpoints miss Γ and the
inverse similarity is injective. Enclose them in finitely many
disjoint V intervals inside these punctured windows, with endpoints
off the full inverse curve and no intersections from outside the
chosen W interval, exactly as in §6. On one V interval the localized
degree is odd. Extending W to its full circle there and computing
in the other order gives opposite endpoint signs of
ρ(K[−σ]_x(V)), impossible.

For σ=+1 take a forward two-disk chord x,W for the left domain;
for σ=−1 take W,x. The midpoint shifted to the left by half the
chord length lies strictly in that domain for sufficiently good
chords. Indeed its distance from a full-shift endpoint is the chord
length divided by √2, while that endpoint's clearance divided by the
length tends to 1. Thus H has positive samples in every anchor
subinterval. Continuity and the one-sided sign property just proved
give the asserted weak inequality throughout. In both sign controls
we only need density of sample anchors, never a sample at every
prescribed anchor.

## 8.3. Strict departure from a limiting bound is impossible

If f(p,y₀)>4 for some admissible y₀, all x just left of p have both
signs of K⁺ by their outgoing row from (x,p) to (x,y₀). Use σ=+1
and I=(p−ε,p) sufficiently short. If f(x₀,p)<1, all x just right
of p have both signs of K⁻ by their incoming column from (x₀,x)
to (p,x). Use σ=−1 and I=(p,p+ε). In either case the negative test
can be taken with V arbitrarily close to p as x tends to p.
The relevant level is 2 in the first case and 3 in the second.
A subsequence of level hits bounded away from p would yield
f(p,V)=2 or f(V,p)=3 in the strip, contrary to §8.1. The same
compactness argument works for a fixed sufficiently small closed
band about the level, say of half-width 1/4. Trim the crossing in
this band as before. Thus V is on the opposite side of p from x
and its whole test interval approaches p.

Fix such an x sufficiently near p and its closed strict negative
V interval. All contacts W=K[σ]_x(V) on it are close to p in parameter
by continuity and inverse continuity. They differ from x and satisfy
H(x,W)<0, since the inverse of K[−σ] gives exactly M[σ]_x(V) at
these contacts. Section 8.2 forces σ(W−x)<0 in parameters. Hence
W is in I, farther from p than x. This also rules out W=p.
In particular every contact pair lies in the open region
W∈I, 0<σ(V−W)<R of the first sign control.

On the V interval times the W circle the map K[σ]_x(V)−W has odd
mod-two degree at zero by the strict endpoint signs, as in §6.
All roots are compactly inside the indicated open region, so excise
to an open neighborhood of them with closure there and away from
the parameter boundary. Now use the exact identity in complex
coordinates

    K[−σ]_W(V) − x = σi (W − K[σ]_x(V)).

The identity holds off the zero set as well, as checked in
[`exchange_difference`](../SquarePeg/CornerExchange.lean).
The left side still has odd degree at zero. Its image on the
neighborhood therefore contains a neighborhood of zero, by degree
stability under a small target displacement. This contradicts §8.2.
K[−σ]_W(V) stays in the closed right side, whereas points
of the open left domain accumulate at x. This step needs no
transverse root and no assumption that a particular reversed
intersection is itself strict.

## 8.4. Excluding the pinned values 1 and 4

It remains that f(x,p)=1 and f(p,y)=4 throughout their strips.
Translate γ(p) to zero and call the preceding and forward open
germs E and F. With z=1−i the pin gives

    zE ⊂ Γ,      (1+i)F ⊂ Γ,     iF in the open left domain

locally. As in §4 each indicated image of a germ on Γ covers one
whole germ after shrinking. Take the selected low anchors from the
left sequence with points Tₙ and Tₙ/|Tₙ|→e on a subsequence. For
each fixed compact subarc of E the low-column bound and convergence
to 1 give ρ(zB+iTₙ)≥0 for all B in that subarc and all large n
(the cosine near 1 in quarter turns is nonnegative on the lower
side). Thus every oriented secant U to V on the open image germ zE
satisfies

    det(V−U,ie) ≥ 0.

Indeed the opposite strict inequality gives the strip contradiction
of §4 with sides reversed, producing a translated point in the open
right domain. The secant is oriented by Γ, independently of the
direction of the map from E.

The image zE cannot be preceding. Otherwise arbitrarily small
preceding points and their first seven z iterates stay there, giving
all eight directions spaced by π/4. With a point U from those iterates
and V nearer zero along the preceding germ we could make the
determinant negative. Thus zE covers the forward germ. In coordinates
rotated so e points right, its oriented horizontal projection is
nondecreasing by the secant inequality. In particular every forward
point has nonnegative horizontal coordinate. The image (1+i)F
cannot be forward, since eight iterates would violate this half-plane
condition. It therefore covers the preceding germ. Composing the
two germ identifications shows that F agrees with 2F as germs.
In particular every sufficiently small forward point may be halved
indefinitely within F.

Take forward arguments in [−π/2,π/2], and let b be their supremum
on a sufficiently small forward germ stable under halving. Such a
germ can be taken by intersecting the parametrized forward germ with
a sufficiently small ball and taking the initial component. Halving
maps its connected initial arc into that component, adjoining zero.
All directions in it recur arbitrarily near zero. The preceding
directions near zero then lie in [−π/4,b+π/4] by the germ identity
with (1+i)F. Thus the open angular sector

    b+π/4 < θ < 3π/2

is free of Γ in some punctured neighborhood of zero.

We specify which side contains this sector, allowing nonmonotone
radial distance along Γ. Let θ(r) be the argument in the indicated
semicircle at the first hit of radius r when moving forward from
zero. For all sufficiently small radii the first hit moving backward
along E has argument θ(r/√2)+π/4, since the map from F onto E by
1+i preserves order measured away from zero. For arbitrarily small
r the latter argument is strictly greater than θ(r). Otherwise
iterating θ(r/√2)≤θ(r)−π/4 contradicts the bounded angle range.
Fix such an r. The two first-hit arcs form a crosscut in the disk,
oriented from the preceding hit through zero to the forward hit.
Close it on the circle counterclockwise from the forward hit to the
preceding hit in the stated angle range. The angular difference
is positive and less than 2π. This Jordan loop is positively
oriented, since its circular part has the disk on the left and the
outside of the disk in the unbounded component. Along the crosscut
near zero its interior therefore agrees locally with the left domain
of Γ. The remaining pieces of Γ stay away from zero by injectivity
and compactness. Each ray in the empty sector runs to the complementary
circle arc without meeting the crosscut or the closing arc, hence
lies outside the capped loop. It follows that near zero the sector
is on the right of Γ.

Finally take a forward direction strictly greater than b−π/4 and
use repeated halving. Its rotation by π/2 is strictly inside the
empty sector, yet the pin places every such iF in the open left
domain. This contradiction excludes the last alternative.

## 8.5. Pairing

We have proved the existence of the two strict tests at a common
anchor at every small radius R. Strict endpoint inequalities and the
strict missing signs on compact test intervals persist on a small
nondegenerate closed anchor interval, keeping each free interval
disjoint from it. Apply the connected projection argument of §5
successively to the two scalar equations on these rectangles. The
resulting pairs project onto the whole anchor interval. Compactness
and distinct parameters give a positive minimum leg. Taking R small
and shortening the anchor interval gives the claimed upper scale
and localization by uniform continuity of γ and its inverse. As in
§5 one may also take a convergent subsequence of interval centers
as R tends to zero. Using the degree swap of §6 again, one can instead
take two strict diagonal tests at the same anchors. Their vanishing
coordinates are complementary because the multipliers are opposite.
The two second endpoints W may still differ. Coincidence would put
both square completions on Γ at positive scale. C4 and ROOT remain open.

The scalar transition and the complex identities are Lean results.
The degree, orientation, disk and planar separation arguments here
remain on paper.
