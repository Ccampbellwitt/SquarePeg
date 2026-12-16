# Sharp local test of the remaining ordered-circle case

This is a counterexample to a local strengthening of [the ordered degrees](2026-12-16-c4-ordered-six.md).
It does not impose square exclusion elsewhere on the curve.
Nor does it supply a continuation between the displayed sequences
through comparable larger configurations, or the required signed
counts on such a continuation.

## A positive marked polygon

Normalize P=0, C=1, D=1+i, B=i, X=1/2. Use the polygon in order

    C, D, H=(−1.1,2), J=(−1.1,−1), X, B,
    (.42,.02), (−.9,−.82), (−.9,1.82), (.3,1.2), C.

The companion [exact polygon test](../tests/test_ordered_circle.py) verifies the following on
the integer lattice after multiplication by 50. Nonadjacent
edges are disjoint, adjacent ones noncollinear, the signed
area is 6129/5000 and the index at P is zero. The polygon is
simple and positive with P exterior. In the notation of
[the positive-order selector](2026-12-16-c4-exterior-positive.md) the indices are x=1, y=0. Indeed the arc
D to B closed by BD has index difference one at P and C.
The actual straight arc C to D retraces on closing. The
positive arc B to C has total turn 1/4 about D, since closing
by CB gives index zero. In particular the angular label
χ(D,B)−χ(D,C)+1/4 is zero.

The only contact on the open PC segment by the arc D to B
is X, a genuine transverse crossing in the topological sense,
since the two incident edges lie on opposite sides. The
actual D to X arc avoids the segment BC. On that arc the
D circle of radius one is met just once, on DH. The P circle
of radius one is met just once, on JX. These are both long
hits, in order U before V. Indeed DH and HJ are strictly
outside the P disk and HJ and JX strictly outside the D disk.
On each remaining edge the endpoints have opposite strict
signs for the tested disk. Thus n=0 and even the full
geometric V-before-U incidence is empty. All six marks of
[the three rows](2026-12-16-c4-exterior-six.md) still exist by its three row tests.

## Two collapse types

Attach this polygon to a much larger rectangular body below it
in either of the following direct isometric frames.

* In type 1 replace the subedge from (−1.1,.6) to (−1.1,.3)
  on HJ. Use the rotation z↦iz. This makes the selected
  subedge horizontal at the polygon's lowest height, directed
  to the right.
* In type 2 replace the subedge from (1,.3) to (1,.6) on CD,
  using z↦−iz so the same description applies.

In either frame extend downwards from the first endpoint,
follow the remaining boundary of the large rectangle, then
return up to the second endpoint. As in the tooth construction
of [the exterior access calculation](2026-12-16-c4-exterior-access.md), the new arc and the removed subedge bound
a disk disjoint from all the other polygon points and from P,
except for the two attachment ends on the polygon. This is
immediate from the supporting line in the chosen frame.
The attachment preserves the normalized marked isotopy type
of P,C,D,X,B. The indices x,y and the turn of B to C about
D are unchanged. In type 1 the inserted portion stays exterior
to both unit disks in the first row, since in original
coordinates its stems have real part −1.1 or smaller and
the remote body can be taken arbitrarily distant. Type 2
does not modify that row at all. Both types preserve the
unique X on the indicated parameter arc.

Both types can occur infinitely often on one positive Jordan
curve. Begin with [0,1]×[−1,0]. In the j-th position use a
rotated copy multiplied by λ_j=2^(−3j−6) and translated by
(2^(−j),2^(−j−4)), j≥1. Alternate the two types. The stems
end on the top of the rectangle. The replaced intervals are
disjoint, since each whole tooth lies within horizontal
distance 2λ_j of 2^(−j). All attached pieces except the feet
are above the rectangle. Parametrize each on its replaced
interval. Continuity at the only accumulation point follows
from the vanishing tooth diameters. The resulting map is a
positive embedding, with the original bottom edge unchanged.
In each normalized copy the other teeth lie arbitrarily far
away for late j and are disjoint from the closed marked disk
region near that copy. Equivalently the added disk is the
trunk, the rectangular body and its other teeth. It misses
P and all other retained polygon points, so its addition
preserves the preceding local computations.

Along type 1 the sole long gap is U to V on the enlarged
list C,D,U,V,X,B. Along type 2 the sole long gap is C to D.
In both types a remote bottom point is reached from D along
the relevant long arc without crossing either open PC or
open PB. In type 1 the travel starts toward H, then descends
on HJ to the replaced subedge, and the inserted part before
the remote point misses those two segments. In type 2 it
starts backwards on CD and the insertion goes outward on
the C side of that segment. Thus both canonical terminal
integers n_C^D and n_B^D of [the ordered gap argument](2026-12-16-c4-ordered-access-sweep.md) are zero
on both types by the access formula. In the D-only lift pattern the acute lifts have the same terminal values, and adding
g(C,D) gives two different limits for the D lift. The
U-to-V-long gap is consistent with no change for U relative
to D or for V relative to P.

One can also include the reflected copies z↦i conjugate(z)
with reversed parametrization. These exchange the two side
roles, yielding the indices (0,1) instead of (1,0), hence
the same sum and opposite parities. The four types may be
cycled along the same base rectangle, rotating the chosen
supporting subedges to the downward attachment position as
above. This models only the local end data, not their global
degree weights.

The signs here differ from the negative adjacent twists in [the adjacent slide test](2026-12-16-c4-selector-braid.md).
A model for positive x is insufficient to test those two classes.
