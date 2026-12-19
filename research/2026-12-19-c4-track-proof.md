# Four connected families from two limits of one family

## Scope of the verified implication

Take a positively parametrized Jordan curve γ with period one and
[compatible angular charts](../SquarePeg/JumpChart.lean). The signed
function ρ vanishes precisely on the curve and is positive inside.
The exterior argument χ, the interior argument ψ and their common
phase α are supplied data. We use the
[calibration](../SquarePeg/JumpParam.lean) α(γ(u)) = exp(2πiu).
Their construction for an arbitrary Jordan curve uses the paper
argument in [§1](2026-12-19-c4-side-jump.md). Assume there is no
square in the sense of [the centered criterion](../SquarePeg/ProtectedMidpoint.lean).

Consider one preconnected family with continuous real parameters
b<c<d<b+1 for the actual points B,C,D. The exterior point P satisfies

    B=P+i(C−P),       D=C+i(C−P).

In [the acute notation](2026-12-16-c4-acute-exposure.md) require
p=q=0 and constant integer labels x,y with x+y=0. The index hypotheses
are literal equations of real lift values in
[JumpLimits](../SquarePeg/JumpLimits.lean). Assume there are two
sequences in this family such that

    (b+1,c,d) → (A,A,A)   with U_D → 0,
    (b+1,c,d) → (H,H,H)   with U_D → 1.

Either order of A and H is allowed. The previous
[outer turn result](../SquarePeg/OuterTurns.lean) gives x=y=0
already on the first sequence's evidence. It gives these values
everywhere by the constant-label hypotheses.

The conclusion of `four_tracks` holds simultaneously for the
four rows below on every sufficiently late comparison, at fixed
0<δ<1/2. The pair (u,v) in the second column is evaluated on both
parents to give the endpoints of the comparison segment. Write
U=γ(u), V=γ(v). Each row has **its own** compact connected set K
of pairs in the strip 0<v−u<1. The last two columns hold on K.

| Test | Parent pair | Actual Z | Companion W | Real parameter of Z |
|---|---|---|---|---|
| E | (c,d) | U+i(V−U) | V+i(V−U) | u+1−s |
| F | (d,b+1) | V+i(V−U) | U+i(V−U) | v+s |
| G | (c,b+1) | U+(1+i)(V−U)/2 | U+(1−i)(V−U)/2 | v+s |
| GV | (c,b+1) | U+(1+i)(V−U)/2 | U+(1−i)(V−U)/2 | u+1−s |

On K, U,V,Z are pairwise distinct points of the curve and ρ(W) has a
fixed strict sign. The [separation](../SquarePeg/JumpContact.lean)
s is positive. It covers [δ,1−δ] and meets both s<δ and s>1−δ
on the comparison segment. In particular at s=1/2 the chord UV has
length ≥r for one r>0 independent of the comparison, row and δ.
Indeed Y and Z are then antipodal in parameter, with Y=U for E,GV
and Y=V for F,G. Their distance is at most |UV|. This bound is for
a point on each K. A whole K has positive minimum length by compactness,
which can depend on that K.

[JumpMark](../SquarePeg/JumpMark.lean) verifies that the displayed
real mark is continuous on K and lies in (v,u+1). It also proves a
finite form of the sweep, without the endpoint ordering used in
[the paper refinement](2026-12-19-c4-outer-jump.md). If both comparison
pairs have both coordinates in [l,w], every prescribed real parameter
in [w+δ,l+1−δ] occurs as the mark on K. For example, if A=H then
every compact interval in (A,A+1) is covered on all four sets once
δ is small enough and the two witnesses late enough. One can use
the same support mark away from the tip in all four tests.

## Proof of connected pairing

[SidePasting](../SquarePeg/SidePasting.lean) treats a real residual
R with integer readings on its two closed sectors. The readings are
continuous on their respective sectors. At a zero, the exterior
reading equals the interior reading or exceeds it by one. Select the
jump from exterior 1 to interior 0. Comparing each reading to 1/2
gives a closed cover with precisely these selected points as overlap.
A signed difference of distances to the cover pieces gives a
continuous cut whose sign agrees with R near the selected points.

Now deform a comparison to one with no contacts, keeping both ends
clear. Suppose no connected component of the full zero set contains
both a selected and an unselected comparison contact. By compact
clopen separation and a continuous extension there is a continuous
weight w equal to one on the selected part of the zero set and
zero on its complement there, on both side edges and on the final
comparison. The circle map

    exp(2πi w [R>0])

is continuous across every zero because w is integral there. Its
initial comparison has a continuous real lift in turns

    w [R>0] − [cut>0].

The indicator discontinuities cancel at every selected point.
At all other zeros w vanishes. The lift values at the two endpoints
are 0 and −1, so a lift vanishing at both ends is impossible.
This contradicts the deformation to the constant circle map with
the boundary values held fixed. See [JumpLift](../SquarePeg/JumpLift.lean)
and [JumpPair](../SquarePeg/JumpPair.lean). The proof works on
products of compact connected metric spaces.

For actual chords use the interior integer M and exterior real F
given by the chosen signed angle difference plus an eighth turn.
The [four formulas](../SquarePeg/JumpRules.lean) use signs +,−,−,+
in table order. On contacts F−M=s. It cannot vanish by distinctness.
The [collar estimate](../SquarePeg/JumpCollar.lean) places F within
δ of an integer for short comparisons. On their contacts −δ<s<1,
so the rounded readings have the required jump property. On a
connected set of zeros containing a selected comparison contact,
M stays zero and s stays positive. Thus the other comparison contact
has s<δ. See [JumpRange](../SquarePeg/JumpRange.lean) and
[JumpSpan](../SquarePeg/JumpSpan.lean).

For the avoiding deformation use the connected image of the parents
in the open sector with Z exterior. An open connected component in
the plane is path connected. Join the endpoints there and use
convexity of the full strip for the deformation.
[JumpDisk](../SquarePeg/JumpDisk.lean) and
[JumpTrack](../SquarePeg/JumpTrack.lean) implement this step.
[JumpParents](../SquarePeg/JumpParents.lean) verifies Z=P on the
parent projection and the exact readings U_C or 1−U_B. The two
limits therefore supply the required strict comparisons.

## What remains

No result here selects two such ends on one family from persistent
paired winding. In particular, taking separate ends from independent
families could invalidate the avoiding deformation. The signs on
the four connected sets need not agree, and a shared predicted mark
does not fix the other two genuine marks. A
[local example](2026-12-19-c4-jump-example.md) realizes a jump
with the interior companion even at arbitrarily small scales. It
contains squares elsewhere. The [signed period](2026-12-19-c4-side-period.md)
relates the two types to the exterior count on paper. C4 and ROOT
remain open.
