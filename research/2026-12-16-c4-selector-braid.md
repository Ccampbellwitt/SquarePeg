# Deletion, slides, and the two unavoidable diagonal flags

Use the weighted boundary argument of [the positive-order selector](2026-12-16-c4-exterior-positive.md). Consider
mod-two arrow rules which are constant on the actual three-mark
isotopy class with P exterior and the chosen angular level for the
tested contact, and require incidence balance at every boundary
square. Only roots leaving C,D,B in positive order are allowed.
The following obstruction does not require a finite label quotient.

## What deletion forgets

Fix four marked locations in square order P,C,D,B. Identify
positive-order curves through all four up to isotopy fixing
those marks. Their classes are a torsor for the pure four-strand
braid group modulo its full central twist, with origin the
round marked circle. Indeed the ambient plane mapping class
group with four points fixed is this quotient (equivalently
cap the fixed boundary of the marked disk by a disk with the
point at infinity). The action is transitive by boundary extension
and Schoenflies. A stabilizer can first be isotoped to fix the
circle pointwise. The complementary disks on the sphere are
unmarked inside and marked only at infinity outside, giving
trivial stabilizer by radial contraction. With P exterior instead,
the outside disk has two marks P and infinity, with the infinite
cyclic stabilizer given by a twist around all three boundary
marks. Equivalently generate it by pushing P around the whole
curve once in its exterior. This argument uses the usual disk
mapping class identification, but the flag obstruction below
also follows by explicit slides alone.

For a fixed slot of P among the other three, outward deletion
therefore loses this cyclic freedom. It is recovered by one
integer lift level. Move P once positively
round the exterior of the reference curve, beginning and ending
at the same slot, using a narrow collar. Realize the motion by
an ambient point-push H_t fixing the other three marks, and use
the curves H_t⁻¹Γ in the fixed physical square frame. Then
α_t(P)=α(H_t(P)) turns once while the other three parameters
are fixed. Thus every lift of α_t(A)/α_t(P) for A=C,D,B
decreases by one. The formulas of the positive-order selector give
these lifts continuously throughout the motion including at
both ends. The sense reverses for the inverse twist. Moving P between slots
instead changes the floor for a tested contact exactly when
P passes that contact, as detailed below.

## Slides on the boundary

Write e for the positive round class. Write R for changing
the root to the next geometric vertex and restoring the standard
frame by a direct similarity. For a positive configuration g,
slide the marked strand P forward past C by a small exterior
half-twist. The new mixed parameter order is C,P,D,B.
Its only allowed roots are P and C. From the viewpoint of C,
reach the same mixed class by sliding C backwards past P from
a second positive configuration. Denote that positive configuration
rooted at C by Fg. Thus F is an adjacent pure twist followed
by R. To apply the twist in the coordinates of the *source curve*,
first identify its marked disk with the round model and twist
the neighboring labels there. In particular it is a fixed
right multiplication on the torsor before rotating, not a
fixed left multiplication in the physical plane.

For precision a slide can be described on the reference marked
circle by moving P a little outward, along the outside to the
next slot, then back to the circle. Transport this path by the
ambient representative of g, and pull the curve back by the
inverse of the moving point-push. On deleting P this preserves
the exterior three-mark class. One can use the transported
isotopy of curves with the four spatial marks fixed and P
exterior except at the ends. At intermediate times the four
fixed locations are still a square. The relative lift at a
tested mark other than the passed one has unchanged floor because
in transported material circle coordinates the angular position
of P passes only C. The exterior collar used for the slide
can be chosen as narrow as desired. Equivalently its small
positive forward gap to C turns into a gap near one, decreasing
the floor at C by one, and crossing no other mark. This
description is independent of the chosen curve parametrization since
orientation-preserving changes can be interpolated without
any parameters passing one another. The inverse slide has
the opposite effect. In particular no convention on the sign
of a full push is needed for the next two identities.

Let a(g),d(g),b(g) denote the flags to C,D,B out of the root
of a positive square. Balance at the two **disallowed** vertices
of the mixed square gives exactly

    b(g)=d(Fg),        d(g)=a(Fg).

Indeed B receives arrows from P to its previous neighbor B and
from C to its diagonal B. Neither arrow points to the passed
mark. Likewise D receives the diagonal from P and the forward
neighbor arrow from C. These identities require no assumption
on the remaining flags.

## Consequences

At the ellipse e the mod-two weight is a(e)+b(e). Diagonal
arrows contribute evenly. Hence a successful selector necessarily
uses one of

    d(F⁻¹e),        d(Fe).

These are positive classes with just a full adjacent twist of
P,C or P,B respectively, of opposite senses. The functions
χ(P,D), χ(C,D), χ(B,D) in these representatives are unchanged
from the round model in their relative lift differences. In
the model twist the adjacent pair inside a disk missing D
and the other vertex. Neither strand circles D. Equivalently
compute by pulling back the representative curve, or evaluate
changes of the chord direction with the material parameters
held fixed during the full twist. Thus both candidate flags
have the round values of the D-level and n_D. Indeed the floor of
χ(P,D)−χ(C,D)+1/8+g(C,D) equals zero and
χ(D,C)−χ(D,B)−1/4 equals zero. The latter uses the boundary
swap formula. The two states are (−1,0) and (0,−1). Indeed the slide of P
from e preserves (0,0) at its own root by continuity of the two
integer labels, including the ends. Changing root in the mixed
order applies (x,y) ↦ (−1−y,−x) by the positive-order selector §5. The
other slide uses its inverse. The inverse point-push on the curve
matters for this sign.

Banning these two labels for diagonal flags
is impossible even with unrestricted nonabelian information.

Also b(e)=1 implies a(F²e)=1. The condition a(e)=1 implies b(F⁻²e)=1.
Each of the latter classes has two successive adjacent twists
on distinct pairs. It cannot be the untwisted positive class
after deletion of the root. In pairwise winding coordinates
modulo the constant six-vector, the deleted stabilizer consists
of multiples of the three-edge star of the root. The two-twist
vector has exactly two nonzero entries of the same sign, and
is not of that form modulo constants. Thus no such successful
rule can require elegance at all its acute flags either.

These are limits of this particular universal balanced-arrow
method. They do not assert that the two diagonal flags can
carry all required degrees on a square-free curve, or exclude
an obstruction using simultaneous interior constraints.
