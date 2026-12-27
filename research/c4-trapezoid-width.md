# From a midpoint deformation to a local width test

Passes 70–74. The general Square Peg conjecture remains open.
The new circle theorem is [WidthSquare.square_circle](../SquarePeg/WidthSquare.lean).
Its proof uses the exact image of the curve.

## 1. The width test

Suppose that every point of a Jordan curve has a neighborhood in which
every four distinct image points lie in some strip of width at most
**half the diameter of those four points**. Then the curve contains
a nondegenerate square. The direction of the strip can change with the
four points. The diameter here is the largest of the six pairwise
distances. Using the diameter of the whole neighborhood would weaken
the hypothesis in a way this proof does not justify.

The formal hypothesis is slightly weaker. For every labeling $A,B,D,C$
of the four points it suffices to find one unit direction in which
**both** $D-A$ and $C-B$ have absolute projection at most half the
diameter. A strip gives this by projecting onto its normal.
Lean uses $\operatorname{Re}(w z)$ with $w\ne0$ and multiplies
the diameter by $|w|$, which permits an unnormalized direction.

The contrapositive in [WidthSquare.site](../SquarePeg/WidthSquare.lean)
produces a single point in a hypothetical counterexample. Every ball
around it contains an unequal-base isosceles trapezoid with a long
projection of at least one diagonal in **every** direction.
The point need not be a vertex of any of those trapezoids.

## 2. Moving both equations

Take a positive Jordan chart with period one. In curve order $A,B,D,C$,
put $U=D-A$, $V=C-B$, and define

$$
F=B+C-A-D,\qquad G=(|U|^2-|V|^2,2U\cdot V).
$$

For lifts $a\le b\le d\le c\le a+1$, prescribe
$\beta=(b-a)+(c-d)\in(0,1)$. A zero of $F$ has strict cyclic order.
A joint zero gives a square. Assume there is no square.

The [four-piece index](../SquarePeg/GapCycle.lean) uses a continuous
nonzero multiplier on the first equation in each piece. The signs
agree across the label changes. Factoring it out in
[MovingDefect](../SquarePeg/MovingDefect.lean) allows a deformation
of both equations. A zero of the first must avoid consecutive
coincidences and the second must be nonzero there. These are the
boundary and joint-zero requirements of the index argument.

Let $W$ be any continuous vector field on quadruples. At this fixed
spacing [RayEscape.crossing](../SquarePeg/RayEscape.lean) gives a
compact connected family satisfying

$$
|U|=|V|,\qquad U\cdot V\le0,\qquad F=sW,\quad 0\le s\le1.
$$

It meets $F=0$ and one of the following three sets.

* Two consecutive vertices coincide.
* The diagonals are perpendicular.
* $F=W$.

Indeed, if no component joined the two closed sets, a continuous function
could take value one on the starting set, zero on every exit, and just
zero or one on the compact family of candidates. Use this function to
scale the displacement. Moving the first equation is then safe because
the displacement vanishes on the possible obstructions. The index
forces a hit on the downward ray of $G$. Either binary value at that
hit contradicts the prescribed values.

For each $0<\eta<1/4$, [RayShort.locate](../SquarePeg/RayShort.lean)
and [RayPatch.crossing](../SquarePeg/RayPatch.lean) put the tuples on
arcs of parameter span at most $\eta$ for all sufficiently small
positive $\beta$. The alternative order is a cyclic shift by two
positions. The two compact possibilities are disjoint. Interpolating
between the two labelings before applying the field allows us to
prescribe $W$ in the short order.

## 3. The forced trapezoid

Use $K=U+V$ and $H=U-V$. Choose $W=-K$ in the short order.
The diagonal tests give $K\cdot H=0$ and $|K|\le|H|$. The
two bases and their midpoint separation obey

$$
2(C-A)=(1-s)K,\qquad 2(D-B)=(1+s)K,\qquad
(B+D)-(A+C)=H .
$$

The short order and $\beta>0$ imply $C\ne A$. Hence $s<1$,
$K\ne0$ and $D\ne B$. Since $|F|=s|K|<|H|$, neither of the
other consecutive pairs can coincide. Full displacement is also
impossible. [Trapezoid.crossing](../SquarePeg/Trapezoid.lean)
therefore gives a long rectangle at one member and $U\cdot V=0$
at another. At the latter member $s>0$, since a zero displacement
there would yield a square. The two parallel bases have unequal
lengths and their sum is $|K|=|H|$. Their midpoint separation is
perpendicular to them and has length $|H|/2$.

A compact connected family need not admit a path between these
members. The parameter span bound applies to each tuple, and a common
small ball for the whole family does not follow from this step.

## 4. Why the half-diameter inequality is strict

At the perpendicular exit, $U,V$ are an orthogonal pair with equal
norms. For a complex multiplier $w$ one has

$$
2\big(\operatorname{Re}(wU)^2+\operatorname{Re}(wV)^2\big)
= |w|^2 |K|^2 .
$$

Thus at least one projection has magnitude at least $|w|\,|K|/2$.
Both diagonals have length $|K|/\sqrt2$. Both bases are shorter than
$|K|$ because $0<s<1$. Each remaining side has length at most
$(|H|+|F|)/2<|K|$. Consequently $|K|$ strictly exceeds the diameter,
proving [TrapezoidWidth.wide](../SquarePeg/TrapezoidWidth.lean).

Uniform continuity makes the diameter arbitrarily small. A finite
cover of one period then gives the fixed point in §1. Otherwise each
point would have a ball omitting such trapezoids. Halve the radii,
take a finite subcover and choose a trapezoid of diameter below every
halved radius. A ball covering its first vertex at half radius
contains all its vertices at full radius, a contradiction.

## 5. Separate results on graphs

[HeightEnvelope](../SquarePeg/HeightEnvelope.lean) and
[DropIntegral](../SquarePeg/DropIntegral.lean) give an integral choice
of the cost used in [the peak test](c4-height-peaks.md). For each cut
take the positive part of the past maximum minus the future minimum.
Both extrema are monotone. Their difference with the negative part
removed is integrable, and bounds each drop throughout its interval.
The formal construction also handles empty slices of a compact set.

For a different route, let $u,v$ be continuous on the real line,
vanish at zero and have absolute secant slopes strictly less than one.
No uniform gap from one is assumed. For mean $z$ and variables $p,q$
put

$$
a=z+(p-q)/2,\quad b=z-(p+q)/2,\quad
c=z+(p+q)/2,\quad d=z-(p-q)/2 .
$$

For primitives $U_0,V_0$ of the heights consider
$U_0(a)-U_0(b)+V_0(c)-V_0(d)-(p^2-q^2)/2$.
The two transverse equations are
$p+q=u(a)+v(d)$ and $p-q=u(b)+v(c)$.
[SaddlePoint](../SquarePeg/SaddlePoint.lean) proves existence,
uniqueness and continuity of the pair $p,q$ solving them. For $z\ge0$
all four abscissae lie in $[0,2z]$.

Write $S(z)$ for the value there and $J(z)=u(a)-u(b)+v(c)-v(d)$.
[SaddleAction](../SquarePeg/SaddleAction.lean) proves $S(0)=0$,
$S\ge0$ and $|S(y)-S(z)-J(z)(y-z)|\le 2(y-z)^2$.
If $J$ is never zero in $(0,T)$,
[SaddleAxial](../SquarePeg/SaddleAxial.lean) and
[SaddleSign.J_pos](../SquarePeg/SaddleSign.lean) imply $J>0$ there.
Indeed a negative value would force nonincrease by continuity and
subdivision, and then contradict nonnegativity by the quadratic bound.

[RayAlgebra.diagonal](../SquarePeg/RayAlgebra.lean) gives a projected
criterion for the transverse equations at a perpendicular exit.
Its slope, sign and arm assumptions must be established before use.
The formal nonvanishing hypothesis in the saddle argument is explicit.
The width proof does not rely on the saddle argument.

## 6. Remaining questions

The general problem is still to force both equations to vanish on
the same nondegenerate tuple. A perpendicular exit can have nonzero
midpoint defect. The two fixed points from the width and nested
sweep arguments have not been identified with each other. The next
question is whether the deformation can impose a chosen size and
an intermediate displacement condition simultaneously. The
fixed-gap crossing by itself gives no such two-parameter conclusion.
