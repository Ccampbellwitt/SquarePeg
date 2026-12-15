# C4 · Reversed sides cannot persist on every straddling diagonal

**Paper theorem.** This is the obstruction needed for an isolated
change of label in [§7 of the terminal argument](2026-12-15-c4-moving-acute-anchors.md#7-both-endpoint-directions-at-a-change-of-label).
It uses the two arms of an actual Jordan curve. No smoothness,
radial monotonicity, or square exclusion is needed.

## 1. The local claim

Translate the marked point to zero. Write E(t), F(s), 0≤t,s≤b,
for disjoint incoming and outgoing arms except at E(0)=F(0)=0.
Both parameters increase **away** from zero. The curve is oriented
from E through zero to F. Use signed distance ρ positive in its
left domain. Put α=(1+i)/2 and β=(1−i)/2.

It is impossible that **all** these chords satisfy

    G = βE(t)+αF(s)   in the closed right domain,
    H = αE(t)+βF(s)   in the closed left domain.

Here G,H denote the actual predicted points. The corresponding
scalar residuals in the linked note are ρ(G), ρ(H). It suffices to
assume the inclusions for t,s>0 since continuity gives the axes.
Consequently every such chart contains a straddling chord with at
least one strict sign in its usual direction.

## 2. Two first hits and the side of a cap

Assume both inclusions. For each sufficiently small radius r take
the first hits e=E(tᵣ), f=F(sᵣ) of the circle of radius r from zero.
The two initial arms form a crosscut of the disk. Let δ(r) be the
counterclockwise angle from f to e, strictly between 0° and 360°.
The circular arc from f to e in this direction closes the oriented
crosscut to a positive Jordan loop. Its disk-side region is the
left cap. The complementary circular arc corresponds to the right cap.

A path from zero staying in the closed left domain must first reach
this circle on the **closed** left cap arc. Indeed, before the first
hit it cannot enter the open right cap. The times there are relatively
open and also relatively closed, since a limit on the open crosscut
is impossible by local Jordan separation. Along the crosscut,
including zero, the right cap agrees locally with the open right
domain, by orientation and a Jordan chart. The remainder of the
curve can return into the disk but stays away from a sufficiently
small neighborhood of each individual open crosscut point.
The times omit the initial time. A first hit on the open right
circular arc would be approached inside the right cap. This proves
the assertion, and likewise with sides interchanged.

## 3. Excluding the middle angles

Write δ=δ(r). Suppose 90°≤δ≤180°. Then

    |βe+αf|² = r² (1+sin δ) ≥ r².

Follow G from zero with s=0 to βe, then keep t=tᵣ and increase
s until the first hit of radius r, at a point w. The first segment
has modulus at most r/√2. By §2, w belongs to the closed **right**
cap arc. Normalize by dividing by w. For z=e/w=x+iy we have

    |z|=1,     F(s)/w=1−i+iz=(1−y)+i(x−1),     |F(s)/w|≤1.

Thus x+y≥1 and x,y≥0. The angle from w to e is between 0° and
90°. At 0° the arms coincide at e, impossible. At 90° the other
arm is also on the circle and hence at f, and e/w=i, f/w=−i
force δ=180°. In every case still possible the angle is strictly
between 0° and δ. Thus w belongs to the **open left** cap arc, a
contradiction. Reflecting the picture exchanges the two sides and
the two predictions, preserving the hypotheses and replacing δ by
360°−δ. This excludes 180°≤δ≤270° as well.

## 4. The forced reversal

Suppose first that 0°<δ<90° and take f at angle zero. At radius
r/√2 the four axis paths obtained by letting one arm move while
the other stays at zero have their first hits at the following angles.

| Point | Angle | Required closed cap |
|---|---:|---|
| βf | −45° | left |
| βe | δ−45° | right |
| αf | 45° | right |
| αe | δ+45° | left |

These follow from the first hits at r and §2. The closed left
arc must contain both left points. It cannot contain the short
arc between them, since that would put the two right points
strictly inside it. It therefore contains the other arc. Hence

    δ(r/√2) ≥ 270°−δ > 180°.

Section 3 makes this greater than 270°. By reflection a starting
angle greater than 270° forces the new angle below 90°. This
argument allows hits at cap endpoints.

## 5. Order cannot reverse, even with returns

We give the lift argument because first-hit times need not be
continuous in r. Use just the two radii r and r/√2. Choose continuous
argument lifts e(t), f(s) on the positive arms, now using these
letters for angles in degrees. For each radius R consider the path
in parameter space

    (tᴿ,0) → (tᴿ,sᴿ) → (0,sᴿ),

where the superscripts denote first-hit times. For E−F the change
of argument along this path belongs to (−180°,180°). Indeed on
the first edge the vector has strictly positive dot product with
E(tᴿ), and on the second with −F(sᴿ), since all norms are at most
R and equality of the two arms is impossible. The corner is in
both open half-planes. The changes from the first axis to the
corner and from there to the last axis are each strictly less
than 90° in absolute value.

These two path changes are f(sᴿ)+180°−e(tᴿ) up to the **same**
full-turn correction. The difference map is nonzero on the
parameter square minus the origin, a contractible space, so has
one lift there. Its restrictions to the two axes agree with
the chosen arm lifts up to fixed multiples of 360°. Thus by
adjusting one arm lift we have simultaneously

    e(tᴿ)−f(sᴿ) = δ(R) ∈ (0°,360°)

at the two radii.

Repeat the comparison for E−iF. This time the map can vanish.
Its product with α is H, so there are arbitrarily small vectors a
with αa in the open right domain for which E−iF−a never vanishes
on the **whole** parameter square. On each of the two fixed paths
the unshifted map already misses zero. The only possible zero
would be at the corner with δ(R)=90°, excluded by §3. The same
open half-plane argument bounds both unshifted path changes by
180° strictly in absolute value.

Under the small translation the changes on those paths converge
to the unshifted changes. The same holds on the two positive
axis segments joining their corresponding endpoints. For each
of these four compact paths the quotient of the translated map
by the original is uniformly close to one and its principal
argument gives the error in the lifts. For every avoiding
translation the changes around this closed circuit sum to zero,
by its lift on the full square. Taking the limit therefore gives
one and the same integer n for the two unshifted path changes

    f(sᴿ)−90°−e(tᴿ)+360° n = −90°−δ(R)+360° n.

For δ(R)<90° the strict bound forces n=0. For δ(R)>270° it
forces n=1. This contradicts §4 and proves the claim. In
particular the proof never chooses a continuous first-hit radius
parametrization and never assumes that E and iF are disjoint.

Equivalently apply [avoiding_lift](../SquarePeg/AvoidingLift.lean)
to E−iF on the closed parameter square, with K the union of the
two paths and joining segments. The Lean theorem obtains a common
argument on K directly by a nonvanishing homotopy on K to one
globally avoiding translation. It does not require the original
map to be nonzero inside the circuit. The cap geometry and angular
comparison are on paper.

## 6. Consequence and limitation

Under the simultaneous failure hypotheses of the
[moving anchor argument](2026-12-15-c4-moving-acute-anchors.md),
the two closed sets of labels have a common point p. No point
of their intersection can be isolated, by §7 there and the local
claim above. The intersection has empty interior since a whole
open interval of such points would have only weakly reversed
chords, violating density of the strict fourth quadrant. Thus
locally one obtains a nonempty relatively closed nowhere dense
set without isolated points, with the weak inequalities on every
chord joining different label sets.

An accumulating set of changes leaves same-label chords in the
first-hit rectangles uncontrolled. The proof uses the entire
rectangle both for the paths in §3 and for the avoiding
translations in §5. No extension over those missing chords is
proved. This is a paper obstruction to an isolated transition,
not a proof of C4.
