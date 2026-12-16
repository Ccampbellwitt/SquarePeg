# Ordered circles on the positive diagonal family

Use [the three rows](2026-12-16-c4-exterior-six.md) §1 in the frame P=0, C=1, D=1+i, B=i,
X=x with 0<x<1. Take the D-to-X row first, and denote a point
on the actual positive arc by Z. Write

    f=|Z−D|−1,           g=|Z−P|−1.

The residual pair runs from quadrant II to quadrant IV off
the origin. Take n to be the signed scalar degree of f on
the short sector g<0. Use the decreasing orientation for g,
that is, take degrees of −g. Write U for a mark f=0 and V for
a mark g=0. In each row below use the indicated two open sectors
and the order on the actual arc. Then the following integer
degrees are fixed by n alone.

    sectors        V before U        U before V
    short, short     n(n+1)/2           n(n−1)/2
    long, long       n(n−1)/2           (1−n)(2−n)/2

Orient both ordered degrees by the two variables in actual order
and the corresponding scalar tests in that order. Each occurrence
of U has scalar f and each occurrence of V has scalar −g.

Indeed lift the argument of (f,g) from an initial angle in
(π/2,π) to a final angle in (−π/2,0)+2πk. Deform its modulus
to one and its lifted argument to the affine interpolation
between those endpoints. The endpoint quadrants remain strict
and the origin is avoided. The scalar zeros in the sectors,
and the ordered pairs, are compact over this deformation.
No pair can merge because f and g have no common zero.
This proves homotopy invariance without transversality.

If k≥1, the short crossings occur as k successive V,U pairs
with both scalar orientations positive. The long crossings
occur as k−1 successive V,U pairs with both orientations
negative. Thus n=k. If k≤0 the short crossings occur as
−k successive U,V pairs with both orientations negative,
and the long ones as 1−k successive U,V pairs with both
orientations positive. Again n=k. Counting ordered pairs
gives the table. In particular the individual short degrees
are both n, the individual long degrees both 1−n.

Consequently unless n=0 one can require V before U on a
connected lift over the whole parent family. Use both short
sectors when n>0 and both long sectors when n<0. The ordered
degree is a nonzero integer. The clopen selection and nested
exhaustion of §2 of the three-row argument use only nonzero total degree
and finite additivity, so apply with signed degrees as well.
The four marks from the other two rows can be carried
simultaneously by using nonzero signed degrees there too.
Their odd sector choices are nonzero as integers. This
statement may choose a different sector from the original
parity prescription in the first row.

Suppose the D-only parent family has the D-to-X-long and
C-to-D-long tails of [the positive-order selector](2026-12-16-c4-exterior-positive.md) §7, with X chosen as
in that alternative. Retain both tails on the marked lift.
Set

    r_V=r_D+g(D,V),          r_U=r_D+g(D,U),

where g(A,Z) in this display denotes the positive parameter
gap. At the C-to-D-long end both new lifts tend to the second
integer limit of r_D because the D-to-X gap tends to zero.
At the first end take subsequences so each new gap from D
tends to zero or one. This is possible since the two marks
have distances equal to the shrinking physical side length
from their respective centers. As V precedes U, either V
is on the D side of the long gap or U is on the X side,
or both. In the first case r_V has distinct limits, so the
open segments PV cover the entire Jordan interior by the
probe argument. In the second r_U−r_D has distinct limits,
so DU gives that coverage. In each case these additional
segments have exactly the parent length L. If the long gap
is V to U then both coverages hold, possibly at different
parents for a given probe.

If n=0, the signed ordered degrees only force U before V on
the long sectors. That ordering allows the first-end long
gap to be U to V, with neither of the preceding two lift
changes. Then r_U−r_V changes, giving coverage by UV,
without an exact length claim. The elementary model of
the residual path along the unit circle with argument
decreasing from 3π/4 to −π/4 shows that strict endpoint signs
and origin avoidance alone cannot repair this ordering.
This example is a residual path only, not an embedded curve.
