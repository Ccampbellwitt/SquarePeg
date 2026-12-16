# Splitting the long-gap crossing by access from either end

Use the positive-order notation C,D,B and x of [the positive-order selector](2026-12-16-c4-exterior-positive.md).
Write χ as there. The canonical real lifts in turns

    n_C^D=χ(P,D)−χ(C,D)+1/8,
    n_C^B=χ(P,B)−χ(C,B)+1/8

satisfy n_C^B−n_C^D=x. Both formulas follow from the actual
angles, since the turns of the vector from D to C and then
from D to P, and likewise with B in place of D, are −1/8.
At collapse their integer limits count the winding of a short
exterior C→P path closed by PC, about D and B respectively.

Consider a D family with unchanged acute limits, obtained as
in the last part of the positive-order selector §6. On that family take
the compact connected parents between two sufficiently small
cutoffs, with one end having g(D,B) near 1 and the other having
g(C,D) near 1. The limiting integers of n_C^D and n_C^B agree
respectively between the ends, since they differ from r_C by
constants on the connected family.

Consider all actual X on open PC on the open arc D to B.
At the D-to-B-long end split that arc at its parameter midpoint
Y. This point stays uniformly remote. The parities of the two
portions D to Y and Y to B are exactly the parities of the
limiting n_C^D and n_C^B respectively, by the ordered crossing
argument of [the exterior access calculation](2026-12-16-c4-exterior-access.md). Endpoints do not hit the open
segment. The odd portions determine which gaps sweep the full
open interval.

* If n_C^D is odd, the actual gap g(C,X) sweeps (0,1), and so
  does g(X,B), possibly on a different marked family.
* If n_C^B is odd, the actual gap g(D,X) sweeps (0,1).

Here each sweep is on one connected set of genuine marked
configurations over the chosen genuine parent family. Thus
when x is odd one of these alternatives must occur. The first
alternative does not need x odd. Reflection with reversal of
order gives corresponding statements on PB.

For the proof fix ε positive below 1/3. At the long D-to-B end
all the intersection points X lie near the collapse point.
The ones on D to Y have g(C,X)<ε and g(X,B)>1−ε, and the
ones on Y to B have g(D,X)>1−ε. These inequalities hold
uniformly at sufficiently small cutoffs by uniform continuity
of the inverse curve parametrization. At the long C-to-D end
every X has g(C,X)>1−ε and g(X,B),g(D,X)<ε.

In the compact marked solution space over the connected parents,
give each clopen part its fiber degree modulo two at the
long D-to-B end restricted to the stated odd portion. This
additive weight is one in total. Any clopen part of odd weight
meets the appropriate extreme there. If it avoids the opposite
extreme everywhere, then its unrestricted fiber degree equals
the restricted one at that end and vanishes at the other end,
impossible by local constancy. Thus one component meets both
extremes, by disjointizing a finite cover by clopens missing
one extreme if no component does. For this argument one may
use the closed thresholds ≤ε and ≥1−ε.

Trim by the prescribed gap on successive slabs [ε,1−ε] and
pass to nested Hausdorff limits as ε decreases, as in
the exterior access calculation. The gap itself prevents collapse. When using
a fixed genuine parent family that is not known closed on
each slab, take its closure in the genuine triple space first.
This preserves the connectedness, integer labels, cyclic order
and genuine equations. The marked closure argument applies
there, without a claim that it remains inside a particular
nonclosed exhaustion.

For example, the g(C,X) alternative gives a connected family
of strictly shortened segments CX on the missing side PC that
cover the interior. Indeed for fixed p in Ω replace α on Γ
by bearing relative to p via a degree-one homotopy. As the
gap tends to 0 or 1 the two marks approach one another, and
the correction, a difference of real lifts on Γ, tends to
zero. The corrected gap therefore takes value 1/2. On any
compact gap band the removed length |PX| has a strictly
positive lower bound. This argument does not make P actual.
