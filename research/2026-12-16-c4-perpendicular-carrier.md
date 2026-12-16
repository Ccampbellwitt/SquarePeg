# Two simultaneous perpendicular chords on one exact carrier

Let γ be any continuous injection of the unit circle into the plane.
Use the [exchange theorem](2026-12-15-c4-exchange-length.md) to take
a compact connected swap-invariant family K of ordered chords of one
length e>0. The results below apply to **each** such K. No square
exclusion or regularity is needed to obtain the family.

There is a nonempty compact connected family S of pairs of chords
(Q,M), (C,B) in K with

    B−C = i(M−Q).

The same S is invariant under the cyclic step R sending Q,C,M,B
to C,M,B,Q. The two diagonals really have equal length e in every
member. This cyclic step on labels does not imply their curve order.
The two chords may share an endpoint. Define the complex displacement

    z = (B+C−M−Q)/(M−Q).

If z vanishes anywhere we have an actual square of side e/√2.
There is a sharper alternative retaining order. For one choice
of orientation, either some member in strict cyclic order Q,C,M,B
has z=0, or a connected subfamily in that order has Re z > |Im z|
and realizes **all** slopes Im z / Re z in (−1,1). Its quarter
rotations supply the other three sectors. In the second case
z=0 elsewhere on S is harmless.

The direct argument through the sector alternative is now checked
in Lean, including construction of the real increments from the
Jordan parametrization. In particular **every Jordan image** has
the ordered configuration

    Q=Z−V,    C=Z+(a−i)V,    M=Z+V,    B=Z+(a+i)V,
    V≠0,      a≥0.

This is an equal-diagonal kite, allowing a straight angle or a
concave vertex. The square requires the extra equality a=0.

## 1. The quarter-step

[QuarterLift](../SquarePeg/QuarterLift.lean),
[QuarterSelector](../SquarePeg/QuarterSelector.lean) and
[QuarterPair](../SquarePeg/QuarterPair.lean) prove a more general
fact. Let X be compact, connected, metrizable and nonempty, s a
continuous involution, and v a continuous unit complex direction with
v(sx)=−v(x). Put R(x,y)=(y,sx) on X². Some nonempty compact connected
R-invariant subset satisfies v(y)=i v(x) throughout.

First, suppose H on X² is circle-valued, continuous, equal to one on
the diagonal, inverted by transposition and satisfies H(Rp)=c H(p)
for a constant c. Then c=1. For fixed x, vary t in X in the expression

    H(x,y) H(t,x) / H(t,y).

At t=x this is one and at t=sx it is H(x,y)², with y=x fixed at one.
Existence of a real lift zero at y=x is locally constant in t. Indeed
near any slice the quotient by that slice avoids the negative axis
uniformly by compactness, giving a principal correction. Connectedness
thus gives the normalized lift of each squared slice. These lifts vary
jointly continuously by the same correction, subtracting its new
diagonal value and using uniqueness. Half of the resulting joint lift
exponentiates to H since the quotient is a continuous sign on X²,
one on the diagonal. This real lift is antisymmetric by uniqueness.
Its values at (x,sx) and (sx,x) agree somewhere by connectedness and
the involution. Both vanish there. Hence c=1.

For a continuous real g on X² with g(Rp)=−g(p), put

    q(x,y)=v(y) conjugate(v(x)),
    A(x,y)=max(Im q(x,y),0) g(x,y),
    T(x,y)=Re q(x,y) + i(A(x,y)−A(y,x)).

Transposition conjugates T, and R negates it. Its diagonal value is
one. If g has no zero on q=i, then T never vanishes, by testing q=i
and transposing at q=−i. Its direction would be an H with c=−1.
Thus every such g has a zero on the required closed relation.

If no component of the relation is R-invariant, each point can be
separated from both its odd translates by a clopen neighborhood.
Alternate its indicator round the four steps to obtain an odd integer
test nonzero there. Combine such tests using the first nonzero value
of a finite cover. This works even for components fixed by the second
step. Extend the resulting real test to X² and alternate once more.
It remains nonzero on the relation, a contradiction. The reasoning
nowhere needs a path in X.

## 2. Actual chords and a harmonic parameter test

Apply §1 to X=K, with s reversing each chord and v its vector divided
by e. [PerpendicularCarrier](../SquarePeg/PerpendicularCarrier.lean)
proves this specialization and a further conclusion. For **every**
continuous injective reparametrization of the parameter circle, write
a,b,c,d for the resulting parameters of Q,C,M,B. Somewhere on the
same S they are pairwise distinct and satisfy

    2(a−b)(c−d) = (a−c)(b−d).

Indeed the difference of the absolute values of U=(a−b)(c−d) and
V=(b−c)(d−a) changes sign under R. At equality the unit circle gives
U²=|U|²abcd=V². Since U−V=(a−c)(b−d) is nonzero, U=−V≠0.
This is harmonic division on the parameter circle. The member may
depend on the reparametrization. There is no conclusion that these
parameters are harmonic in the physical plane.

## 3. Directions on the same family

Under R the displacement z goes to iz, so R² negates it. If it has
no zero on S its angle has no continuous real lift. For any nonzero
w, Im(z/w) vanishes somewhere by the second step, which also allows
the nonnegative ray to be chosen. With Q=−1 and M=1 in normalized
coordinates, C=z−i and B=z+i. A shared endpoint requires z=±1±i.
Thus away from the four corner rays the two chords use four distinct
curve points. [OffsetRay](../SquarePeg/OffsetRay.lean) checks these
facts, allowing z=0 as a successful hit.

## 4. Obtaining real increments from the curve

[StripLift](../SquarePeg/StripLift.lean) and
[FirstLastAngle](../SquarePeg/FirstLastAngle.lean) give an elementary
proof of the needed chord degree. Use radians
on the parameter circle. Choose a nonconstant linear projection and
start the curve at a minimum. Work on the convex strip s<t<s+2π
and lift the direction of γ(t)−γ(s) to a real angle T(s,t).
Swapping to (t,s+2π) adds a constant odd multiple mπ by continuity.

Choose a level strictly between the minimum and maximum and take its
first and last parameters a<b. On (0,t), a≤t≤b, chords have
nonnegative projection, as on (s,b), 0≤s≤a, by the first hit.
On (a,t), b≤t≤2π, they have nonpositive projection by the last hit.
The real coordinate suffices. If it were constant, the imaginary
coordinate would agree at two antipodal parameters by the intermediate
value theorem, violating injectivity. After normalizing T(0,a)
to the right semicircle
[−π/2,π/2], the first two segments keep T in that interval.
The third segment keeps it within π/2 of mπ, starting from
T(a,2π)=T(0,a)+mπ. At (a,b) both bounds apply. Thus m=±1,
including equality on the supporting lines. Reverse the
parametrization if necessary to give m=1.

Two swaps give T(s+2π,t+2π)=T(s,t)+2π. Hence in turns the difference
b(A)=(T(s,t)−s)/(2π) is a continuous real function on ordered
chords A. With g(A) the forward gap in turns, b(swap A)=
b(A)+1/2−g(A). For p=(A,D) in S put

    d(p)=1/4+b(A)−b(D),     dⱼ=d(Rʲp).

These are lifts in turns of the successive increments of Q,C,M,B.
Each adjacent sum equals the corresponding genuine diagonal gap,
and all four add to one. If all are positive, they give strict
positive cyclic order. If d₀=0 then Q=C, so z=−1+i and z²=−2i.
No assumption that a nonzero real increment is always positive
has been made.

[DirectedChordDegree](../SquarePeg/DirectedChordDegree.lean) works
directly with both signs m. In radians it descends T(s,t)−ms,
periodic under simultaneous translation, to a real correction on
the open cylinder. Near any starting parameter use that parameter
as a local argument reference, so the principal-argument cut makes
no discontinuity. Its swap difference is m(π−g) with g in radians.
The two-step increment sum is g if m=1 and 2π−g if m=−1.
[OrderedPerpendicular](../SquarePeg/OrderedPerpendicular.lean)
checks the four exponential relations, total angle, positivity of
adjacent sums and the exact collision rule on S.

## 5. Keeping the entire sector in the positive order

Put a=min(d₀,d₂), b=min(d₁,d₃). Then a+b>0 and R switches a,b.
Assume z never vanishes where all four increments are positive.
Use the reading

    F = (a+b) z²        when min(a,b)>0,
        2i(a−b)         when min(a,b)≤0.

The formulas agree at the boundary by the collision identity of §4
and its rotations. F is continuous, nowhere zero and negated by R.

Write F=x+iy. One connected subset of x>0 spans every real y/x.
Indeed use the coordinate u=(1+y/(|x|+|y|))/2. Any continuous test
negative on u=0 and positive on u=1 must vanish on x≥0. Otherwise
use its sign on x≥0 and the negative of its sign after R on x≤0.
These match at x=0 and give a continuous sign on the connected S.
It has both signs since x=0 occurs and R exchanges the two ends.
The [open sweep theorem](../SquarePeg/SeparatorSweep.lean) now gives
one connected subset of x≥0 with 0<u<1 meeting all these tests.
Here x>0, and the tests y−t|x| give every slope t.

Consequently a,b>0 and |Re z|>|Im z| throughout this subset.
Apply R² if necessary to make Re z positive. For each −1<k<1,
the test with t=2k/(1−k²) gives Im z=k Re z there, since the other
factor Re z+k Im z cannot vanish. See
[QuarterSector](../SquarePeg/QuarterSector.lean) and
[OrderedSector](../SquarePeg/OrderedSector.lean). The statement
concerns one connected set, with no continuous selection in k.

[OrderedKite](../SquarePeg/OrderedKite.lean) proves the six parameter
inequalities and reconstructs the actual four points. In the frame
Z=(Q+M)/2 and V=(M−Q)/2 they are Z−V, Z+(z−i)V, Z+V, Z+(z+i)V.
The theorem `exact_ordered_family` keeps the length, carrier, cyclic
orientation and connected subset fixed while k varies. It gives
z=a(1+ki) for some a≥0 for each k. A singleton suffices in the
ordered centered case. Setting k=0 proves `ordered_kite`.
The two lengths from Q to C,B agree, as do the two from M to C,B.
The midpoint mismatch is aV. The sign convention picks a≥0
without swapping to a different parameter order.

## 6. The obstruction at a fixed carrier

[AntipodalOffset](../SquarePeg/AntipodalOffset.lean) verifies the
following example. Take γ(w)=w+εw² for |w|=1 and 0<2|ε|<1.
It is injective by factoring differences. On the antipodal family
the chord ending at parameter w has vector 2w and midpoint εw².
The quarter partner ends at iw and has midpoint −εw². Every such
pair therefore has |z|=2|ε|>0. The length is exactly two on this
exchange carrier. The whole perpendicular relation there misses the
desired center. This smooth Jordan curve has squares elsewhere.

**Remaining implication.** Equal length, perpendicularity, actual
cyclic order and a whole sweep of directions now hold together.
A shared midpoint on the selected carrier does not follow from
these facts. One must use global square exclusion, for example by
controlling how the length comparison changes on actual centered
perpendicular chords as the carrier moves. C4 and ROOT remain open.
