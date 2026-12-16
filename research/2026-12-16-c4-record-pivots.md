# C4 · Both fixed endpoint roles on arbitrarily short arcs

Assume square exclusion. Parametrize the positive Jordan curve
in turns. Work on the convex strip C<Q<C+1 with Q,C ordered
as in [the kite proof](2026-12-16-c4-support-kites.md). Thus the additional points are on the short
specified arc C<M<B<Q in the lifted parameters. This arc need
not be metrically short until we localize.

Call a pivot (C,Q) protected if either endpoint is farthest
from the other on the closed intervening arc, ties allowed.
At a protected pivot there is no tall rectangle

    B=Q+i(1+s)(C−Q),     M=C+i(1+s)(C−Q),     s>0.

Indeed both diagonals are longer than the base. Along a
compact path of pivots in the strip use these two complex
equations with variables path time, the two intermediate
parameters and s. The lower bound for |QC| bounds s above.
The four positions are distinct and s=0 is excluded by square
avoidance. Thus the test has compact isolated roots for paths
with protected ends and throughout compact homotopies preserving
this protection.

## Colour

Give a protected pivot the parity of the tall rectangle degree
along a path from a fixed protected pivot to it, with the base
following that path. This is well defined by convexity and
the preceding compactness argument. It is locally
constant relative to the protected set, since a compactly
isolated empty fiber stays empty in a neighborhood. For two
protected pivots their colour difference counts any path
between them.

Translation of both parameters by one flips the colour.
First take a translating loop at fixed positive gap, based
at a diameter. The angular homotopy displayed in
[§6 of the kite proof](2026-12-16-c4-support-kites.md#6-localization-to-a-fixed-vertex-in-an-arbitrarily-short-arc)
on this loop identifies the tall degree with the positive
acute-first rhombus count. This application uses only the
angular formulas there, independently of the local choice of
records. The gap count is odd by §2 of that proof. The
same deck change holds at every protected pivot by
translating paths.

Call a parameter mixed if every open interval about it contains
closed subintervals of both colours whose endpoints realize
their own subarc diameter with each endpoint uniquely farthest
from the other. Such parameters exist. Indeed each
open interval contains at least one such pair, by taking
diameter endpoints of minimum parameter span on a smaller
nontrivial closed subarc.
In the absence of mixed parameters this gives a locally constant
colour on the real line, inconsistent with the deck change.
The mixed set is closed and invariant under integral shifts.

## Local stars

Let J be any open interval of length below one containing such
diametral pivots of both colours. Then some y in J has two earlier
marks x in J of opposite colours, each uniquely farthest from y on [x,y].
Otherwise colour y by the common colour of all those record
pairs. They exist, since one may take the nearest parameter to
y among the farthest points on any small left interval ending
at y. The resulting colour is locally constant. In fact this
choice gives a unique farthest x on [x,y]. For y′ close to y
take the closest maximizer to y′ on [x,y′]. It converges to x by compactness
and uniqueness, hence the new record has the original colour.
Constancy on J contradicts the two diametral pairs.

Thus a single fixed Q=y carries odd degree along the C interval
between the records. Both endpoints are protected, and all
M,B lie in J. The two endpoint exclusions for the angular homotopy in
§6 apply since C is farthest from Q at each end. The
argument with increasing records instead fixes C and varies Q,
giving the reflected conclusion in the same J.

Each role is available throughout a nonempty open subinterval
of J. At two strict records of opposite colours nearby maximizers persist
in disjoint neighborhoods, giving the same endpoint role on
an open subinterval with a uniform positive lower bound for
base lengths. There is no assertion of continuity of the
maximizers or coincidence of the two roles at one vertex.
