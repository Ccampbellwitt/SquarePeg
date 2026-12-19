# The interlaced path can give the interior sign

This paper example by Turn tests the local inference in [the side comparison](2026-12-19-c4-side-jump.md) §2. It does not test
global square exclusion, or even nonexistence of simultaneous
zeros on the full rectangle of §4. It realizes the same small
parent labels at infinitely many scales of a single Jordan curve.

Use the following tooth in positive order, writing coordinates as
pairs:

    (−2,.3), (.3,.3), C=(0,0), D=(1,0), B=(1,1),
    (.4,.4), (−2,.4).

Take the rectangle [−1,0]×[0,1] oriented counterclockwise. For
j≥1 set λ=2^(−3j−6) and insert the tooth translated and scaled by
z↦(2λ,2^(−j))+λz in place of the corresponding short upward
subsegment of its right edge. Each tooth is simple by the displayed
coordinates. Its interior parameter points lie strictly to the right
of that edge. The teeth lie in disjoint horizontal bands with
diameters tending to zero, giving a positive Jordan embedding.
Parametrize CD by t↦t linearly in local complex coordinates,
and DB by t↦1+i v(t), where v(t)=t/10 on [0,.6] and is linear
from .06 to 1 on [.6,1]. Use linear parameters on the other
segments, for instance assigning the ordinary side lengths as
their parameter durations and normalizing the finite total duration.
Thus linear interpolation of the two parameter intervals is exactly
the following synchronized test in these local coordinates.

The missing P=i is exterior, by escaping above the tooth then to
the right in the free band. The short arcs CD and DB are straight,
so their closed indices vanish, in particular q=x=y=0. The B-to-C
arc closed by CB has index zero at P by subtracting the ordinary
triangle from the whole curve. It has index zero at D by the
horizontal ray to the right from D. Thus p=t_label=0. The
B-to-C gap is long.

For the lift, use the local exterior access from C through

    (0,−.1), (1.1,−.1), (1.1,1.1), (0,1.1), P.

The open path avoids the curve and stays in the exterior. The small
extra band of height .1λ above and below is still disjoint from
all other teeth. The path closed by PC has winding +1 about D.
It shrinks in physical coordinates as j tends to infinity.
By [the access formula](2026-12-16-c4-exterior-access.md) the nearest integer to r_C is therefore +1 for
all sufficiently late teeth. Since p=q=0, U_C=r_C. Continuity of
the exterior angle at the accumulation point shows that U_C tends
to 1, and adding the short gaps gives the same limit for U_D and
U_B. Thus L=1. This argument uses only the genuine parent and
the local lift computation, independent of other squares.

Now U=t and V=1+i v(t) give

    E=t−v(t)+i(1−t),       F=1−v(t)+i(1−t+v(t)).

For 0<t<1 the real part of E is strictly between zero and one,
and so is its imaginary part. It cannot hit either horizontal
stem: at heights .4 and .3 the real parts are .54 and .405,
exceeding the respective right endpoints. Its only possible
remaining contacts are on the two sloping diagonal pieces. On the
first time interval the equation is .9t=1−t, with unique solution
10/19. On the second the real part equals 1.35 times the imaginary
part. Hence there is exactly one open-time E contact, at

    E=(9+9i)/19,     F=(18+10i)/19.

It is on the outgoing diagonal from B, strictly after V, and
enters the interior as t increases. F is strictly interior there,
in the open triangle 0<Im z<Re z<1. Indeed E is exterior before
the hit and interior from the hit up to the terminal time. The
jump is the specified one with h₁′=0 by closed pasting and the
endpoint values of the side comparison. At t=1 the actual E=C has earlier
parameter and gives no such jump. In particular the interlaced
path has no simultaneous prediction contact.

For contrast, the full rectangle does contain a square at U=1/2,
V=1, with E=(1+i)/2 and F=1+i/2. Thus the example leaves open
the stronger possibility of obtaining an exterior sign by using
full rectangle information and square exclusion. Reflection plus
parameter reversal gives the counterpart with F as detected contact.
