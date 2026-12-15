# C4-G · Marked-kite constraints, collinear transfer, and the critical scale

2026-12-15. **C4 and ROOT remain OPEN.** This note records the continuation
of the marked diagonal contact route in PR #224, the exact exchange
theorem in PR #223, and the minimal essential triple route. The new Lean
source supplies proofs for an end-sweep certificate, gap algebra and midpoint
face bookkeeping; the specific Jordan geometry and degree extraction
remain paper-level. Do not equate a certified scalar implication with
the existence of its geometric input.

## 1. Common configuration and scale

Fix one hypothetical square-free Jordan curve Γ with a positive
parametrization γ, bounded domain Ω and diameter D. Let e>0 and K be
the exact exchange length and carrier supplied by
[ExchangeChord.lean](../SquarePeg/ExchangeChord.lean). K is fixed
throughout. In the inward marked class of
[the marked diagonal paper](2026-12-15-c4-marked-diagonal-arcs.md), use

    A=0, B=v, C=iv, Q=(1+i)v, X=tQ, 0<t<1,

after translating A to zero, with positive cyclic order A,B,X,C on Γ.
Let L=|v|, b=|BC|=|AQ|=sqrt(2)L, a=|AX|=tb,
s=|BX|=|XC|. These are actual contact lengths, not just radial probes.
Write the four forward parameter gaps as (g1,g2,g3,g4), summing to 1,
in that same cyclic order. The parent triangle gaps are
(g1,g2+g3,g4). This new ledger uses K97–K104, continuing the earlier
K01–K96 without renumbering or superseding them.

## 2. K97–K98: uniform protection and the strict kite gap

For any fixed positive lower bound L≥d, the closure of these marked
configurations in the circle-times-closed-simplex parametrization is
compact with distinct marks. Indeed t is in [0,1]; t=1 would be a
nondegenerate square. At t=0 nonconsecutive A and X coincide. In an ordered
parameter configuration this forces one of the two arcs between A and
X to have zero parameter length (g1+g2=0 or 1), hence B=A or C=A.
Either contradicts L≥d. All other coincidences are excluded by the
explicit coordinates, including t=1/2. Thus there is a positive lower
bound ρ for both |AX| and |QX| on the nonempty protected marked locus.
It depends on Γ and d; it is not asserted uniform over all Jordan curves.

The exact deficit identity is

    L² − s² = 2L² t(1−t) = a(b−a).

Consequently ρ²≤L²−s², s<L, and because L≤D,

    L−s ≥ ρ²/(2D) > 0.

This gap is available at a carrier crossing of BX or XC, since then
s=e and L≥e; choose d=e before taking ρ. The Lean source formalizes the factorization
and protected inequality in MarkedKite.lean. Compactness and Jordan
inverse continuity supply the geometric inputs on paper.

## 3. K99: connected projections and distinct collapse faces

The purely topological part is now expressed in Lean:
projected_sweep_attains takes any connected parameter set S and continuous
chord projection f:S→Band (formally ContinuousOn on S), with its image
meeting both cylinder ends. Then some x∈S has chord length exactly e.
subcritical_no_sweep excludes every such projection when the length is
strictly below e on all of S. protected_sweep_excess combines a gap at
the attained carrier length with the projection statement. These do
not assert path selection or that two independent incidences coincide.

In the compactified ordered marked configuration, all nonpositive-scale
limits are total collisions, with gap vector one of the four unit
vectors F_i. This follows from injectivity of γ and sum of gaps 1.
For positive scale §2 excludes all collisions. A compact connected
family meeting F_i and F_j, i≠j, projects along the chord belonging to
gap i to a connected sweep from offset 1 to 0 (use the endpoint's
midpoint longitude as in ExchangeChord). The same is true for gap j
with reversed roles. In particular if either face is F2 or F3, at
least one short side BX or XC sweeps and is exactly e at some family
member. Thus any such marked family has

    max L ≥ e + ρ²/(2D).

When its maximum is ≤e, the only possible pair of distinct faces is
F1,F4. On that remaining leg-to-leg family, AX has forward offset
g1+g2, equal to 1 at F1 and 0 at F4. Therefore AX=e somewhere. If L≤e
there, t= e/(sqrt(2)L) ≥ 1/sqrt(2). This is a strict separation from
the collinear value t=1/2, not a contradiction: t in [1/sqrt(2),1)
is still allowed.

## 4. K100–K101: collinear midpoint and transfer of essentiality

At t=1/2, X=(B+C)/2, and both XAB and XCA are genuine smaller positive
right-isosceles triangles (right angle X). Each has leg L/sqrt(2).
In their indicated cyclic orders the forward gaps are, respectively,

    (g3+g4,g1,g2),    (g3,g4,g1+g2).

The two induced face labels (using 1-based labels) are

    F1 -> (2,3), F2 -> (3,3), F3 -> (1,1), F4 -> (1,2).

They are pairwise distinct as ordered pairs. The Lean source formalizes injectivity of
the zero-based code. Thus if a compact connected midpoint-marked
family itself meets two distinct collapse faces, at least one of the
two exact smaller triangle images connects distinct triangle collapse
faces. Its maximum leg is at most the original maximum divided by
sqrt(2). This is a true descent on a connected essential family,
not a conclusion from an isolated midpoint hit.

All three chords from X have squared length L²/2. If the midpoint locus
has L<sqrt(2)e throughout, then each is strictly subcritical. For any
pair of original faces, at least one of AX (g1+g2), BX (g2), XC (g3)
has forward offsets 0 and 1 at the two faces: BX distinguishes face
2, XC distinguishes face 3, AX distinguishes faces 1 and 4. Thus no such
midpoint family connects distinct collapse faces below that threshold.
At midpoint equality L=sqrt(2)e, the crossing is no longer forbidden.

These conclusions rule out **fully midpoint-supported** subcritical
escape. They do not imply that an essential family which merely
touches the midpoint, or a degree class supported partly above and
partly below it, transfers to a smaller essential family. In particular,
continuity of the real coefficient t alone cannot transfer angular
degree across t=1/2.

## 5. K102: lifting from an inward parent class, exact scope

Assume a compact connected parent family T connects two distinct
triangle collapse types and has inward fiber degree one at every
genuine member, as in PR #224. For a clean reverse lift assume T
meets only these two collapse types. Form the compact closure M of
the eligible marked roots over genuine members of T. At positive
scale §2 gives compact fibers and isolation from all degeneracies;
the paper's local mod-two fiber degree is additive over clopen
partitions and locally constant on genuine base points.

If no component of M joins the two parent collapse types, the compact
clopen-separation argument splits M into a part containing the entire
fiber over one collapse type and excluding the entire fiber over the
other. Its localized fiber degree on the genuine base is locally
constant. Near the first collapsed type this degree is one, near
the other it is zero: compactness of M prevents roots of the
wrong part from approaching the specified collapsed type. Extend
the degree by these prescribed values on the collapsed fibers;
if a collapsed point is not approached by genuine points the
extension is still locally constant there. Connectedness of T
contradicts the two values. Therefore some marked component joins
the two types.

This is a paper implication with the stated degree and isolation
hypotheses; the full degree machinery is not formalized. If T meets
other collapse types, the same argument separates one type from all
others, giving a joining component to *some* other type, not a chosen
target. One must not assume that every parent continuum is in the
inward class or that its minimizer has only two collapse types.
A family with a genuine hypotenuse-to-leg joining component now
has the strict gap of §3. The existence of a specific such component
at a globally minimal scale remains open.

## 6. K103: critical leg-to-leg incidence and an inball axis obstruction

For an ordered triangle continuum connecting the two leg collapse
faces, each leg segment must pass through any specified p∈Ω, possibly
at different triangles. To see this, let β_p(Y)=(Y−p)/|Y−p| and let α
be the positive inverse boundary parameter as a circle coordinate.
β_p/α has winding zero on Γ and a real lift h in turns. For a genuine
directed leg with forward offset u, the lifted difference of radial
bearings is u+h(end)−h(start), extending to 0 or 1 on collapse faces.
Connectedness and the IVT give 1/2 and hence antipodal radial bearings.
The segment contains p. This is a paper argument independent of the
inward mark and works with either directed leg.

Suppose e=2r where r is the inradius, p is a center of an inball of
radius r, and D<2e. If max L≤e, then either incident leg through p
has both endpoints on the inball's boundary, at opposite points:
each endpoint is at distance ≥r and the lengths sum to ≤2r.
If the inball has a unique unoriented antipodal contact axis,
the two incident legs are the same unordered diameter {P,R}.
Normalize the first triangle A=P, B=R, C=P+i(R−P), exchanging the
names P,R if needed. For the CA leg of the second triangle:
- A'=R,C'=P forces B'=R+i(R−P). The four contacts form a square.
- A'=P,C'=R forces B'=P−i(R−P). Then |C−B'|=2e, contrary to D<2e.

The same reasoning is valid for any particular shared diameter even
when several axes exist. Thus under the stated critical-length and
diameter hypotheses, the axes chosen by the two leg incidences must
be different on a square-free curve. If there is just one axis, no
leg-to-leg spanning continuum has maximum L≤e. Compactness of the
ordered triangle space and Hausdorff limits of nonempty connected
compact sets imply a positive uniform excess over e for the minimum
of max L in this class, when that class is nonempty. Neither e=2r,
D<2e, nor uniqueness of the axis is known generally. This case is
recorded as a restricted obstruction, not a universal conclusion.

## 7. K104: minimum-scale bottleneck and the remaining objective

Let m be the infimum of max L over a specified nonempty class of
essential triangle continua; in a closed class the infimum is attained
by compactness. Every end-spanning leg projection crosses K, giving
m≥e. The marked hypotenuse-to-leg joining case has a strict gap; the
critical unique-axis test also excludes the narrow leg-to-leg case
under its extra geometric hypotheses. These are lower bounds only.
There is no general upper bound m≤e. A shorter triple existing at one
point (even at the critical carrier) does not imply an essential
shorter continuum, and a globally minimal parent need not be inward.

**Earlier objective, continued in [K105–K110](2026-12-15-c4-paired-angular-transfer.md).** construct a connected exact smaller
triangle sweep, or transfer the true relative angular obstruction
across the collinear locus with controlled boundary contributions.
Equivalently, on a minimal essential family try to rule out the
remaining off-midpoint branch using genuine, same-curve contact
compatibility and the strict gaps; do not assume a degree splits into
uncorrected essential pieces. If pursuing the exchange scale route,
prove a justified upper bound or descent, rather than combining
incompatible lower bounds. Keep the prior outward arc/rectangle
and winding branches as alternatives.

No result here proves C4 or the unrestricted conjecture.
