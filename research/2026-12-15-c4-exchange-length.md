# C4-G · An exact exchange length and transfers on both sides

Lean verifies the exact length theorem for a continuous injection of the circle into the complex plane. The subsequent geometric transfers for a Jordan curve Γ with bounded domain Ω are paper arguments.
The exchange construction does not require square exclusion. Under
square exclusion it forces an exact right-isosceles triple at the
exchange length for **either** selected sign. It gives no essentiality
of that triple locus. C4 and ROOT remain open.

This sharpens the [minimum exchange argument][minimum] and addresses
the all-interior alternative of the [critical exchange paper][critical]
on a specially chosen minimizing continuum. The new ingredients are
an entire invariant continuum on one exact length level, outward ray
transfer for closed-interior completions, and shortening in the closed
exterior before invoking a lift. In particular the last step needs
no exterior lift at the critical value.

## 1. Exact length and intersection

Fix a positive parametrization γ by turns, with inverse α. Distinct
ordered pairs A=γ(s), B=γ(s+t), 0<t<1, form the open cylinder N.
Exchange sends (s,t) to (s+t,1−t). Collapse each of the two boundary
circles separately to a pole. The result is a sphere with antipodal
exchange, using longitude s+t/2 in turns and height 2t−1. Length
L=|B−A| extends continuously by zero at both poles.

Work first on the **closed cylinder**, before collapsing its ends.
Call a compact connected nonempty exchange-invariant subset a carrier.
Set z=exp(2πi(s+t/2)). The endpoints in parameter coordinates are
z exp(−πit) and z exp(πit). The involution is (t,z) ↦ (1−t,−z).
In particular the two end circles have length zero, and L is positive
on the middle circle by injectivity.

### The Lean argument

1. Two connected invariant sets meet if both are nonempty and one is compact. In longitude
   and centered offset write x=(u,a), y=(v,b), and use the complex test

       T(x,y) = b − a Re(v/u) + i Im(v/u).

   It vanishes only when y=x or y is the exchange of x. Exchanging
   y negates it and exchanging x conjugates it. On disjoint families
   normalize T to a circle map F. For fixed x₀ the map f=F(x₀,·)
   is odd on the compact second family. Its inverse square cannot
   have a real lift g, since exp(ig/2)f would be constant in {1,−1}
   by connectedness, and g must take equal values at some exchanged
   pair by the intermediate value theorem. Yet the slices F(x,·)/f
   include both 1 and that inverse square. Liftability is locally
   constant in x by uniform closeness on compact slices and the
   principal logarithm of their ratio. This contradicts connectedness.
   See [exchange_intersection](../SquarePeg/ExchangeIntersection.lean).

2. If a closed invariant set contains no carrier, its components
   occur in exchanged pairs. Separate each point from its exchange
   by a clopen set using compact quasicomponents. Taking the difference
   with the exchanged set gives a disjoint clopen pair around them.
   By compactness finitely many pairs cover, and the first pair
   containing a point assigns a continuous odd sign. Extend by Tietze
   and subtract the exchanged extension to obtain a continuous odd
   real function nonzero on the set. See [SwapSelector](../SquarePeg/SwapSelector.lean).

3. Every odd continuous real f constant and nonzero at the bottom
   has a carrier in its zero set. Otherwise take the preceding odd g
   nonzero on that set. The map f+i t g never vanishes. Its phase is
   constant at the bottom and odd on the middle circle, impossible by
   the inverse-square argument of step 1.

4. Let e be the supremum of the minima of L on carriers. It is
   positive by step 3 applied to 2t−1 and compactness of the resulting
   middle carrier. On every carrier the minimum is at most e and the
   maximum at least e by step 1. Thus every carrier attains e.
   If the level L=e contains no carrier, choose odd g nonzero there
   by step 2. The odd function

       L g + (e−L)(2t−1)

   equals −e on the bottom, so step 3 gives a carrier of zeros.
   At a point of length e on this carrier it equals e g ≠ 0.
   This proves [exact_exchange_level](../SquarePeg/ExchangeLevel.lean).

The resulting carrier K lies entirely in N. Thus e is also the
minimum of the maxima over carriers in N. The instantiation
[exact_chord_length](../SquarePeg/ExchangeChord.lean) uses only
continuity and injectivity. In the same module, `sweep_meets_carrier`
shows that any connected set meeting both ends meets K. Adjoin the
bottom circle to the set and then adjoin the exchange of the union.
The result is connected, invariant and meets K by step 1. Neither
end can supply the intersection.

### Consequences on the curve (paper)

Fix **any** such K. Its complement separates the poles. Otherwise
a path in the open spherical complement joins them, and truncating it
near the poles and extending vertically through the two collars
disjoint from K contradicts the cylinder crossing result. On N outside K the real function t, modified
to t−1 on the component of the upper pole in the spherical complement,
lifts α(B)/α(A) in turns and tends uniformly to zero at both ends.
Thus it extends by zero on equal pairs. Every essential genuine chord
family (no such lift zero at equality) meets K. In particular e≤m_*,
the minimum essential chord length in the sense of maximum length
on a family. In the subcritical exchange case e<m_* this agrees with
the exchange minimum of [the earlier argument][minimum], because on
any connected invariant family with a real lift the difference from
t is a constant integer and the exchange sum is odd.

The direction (B−A)/e runs through the entire unit circle by
connectedness and antipodal symmetry. Also every p in Ω lies on some
segment AB of K. Otherwise the ratio of angular coordinates about p
has an antisymmetric principal lift. The angular coordinate divided
by α has degree zero on Γ, hence has a real lift there. Subtracting
the endpoint difference of that lift gives an antisymmetric lift of
α(B)/α(A), impossible by the odd exchange sum. Consequently

    2 inradius(Ω) ≤ e ≤ minimum projection width of Γ.

## 2. Closed-interior completions force a square

Write C,D for the perpendicular completions of A,B, ordered so that
exchange swaps them. Let f be signed distance to Γ, positive inside.
Suppose C,D both lie in the closed interior throughout K. For each
0<ε<1 set

    X = C+u(C−D),    Y = D+v(D−C),    0≤u,v≤R.

Take R large enough that both far faces give the corresponding
endpoint outside a fixed disk containing Γ with clearance greater
than one, possible uniformly since |C−D|=e>0. In every fiber over K

    (f(X)+ε, f(Y)+ε)

has mod-two degree one on the open parameter square. The signs on
the respective opposite faces are strictly positive and strictly
negative, so use the straight homotopy to (R/2−u,R/2−v). The compact
root set is invariant under exchange with u,v interchanged.

Some root component is invariant. Otherwise the same clopen partition
argument as above splits the roots into two exchanged clopen parts.
The localized mod-two degree of each part is locally constant on K.
Indeed at a given parameter separate the two compact fiber parts by
disjoint open neighborhoods with disjoint closures inside the open
square. Compactness of the total parts keeps each in its designated
neighborhood on nearby fibers. The maps vary uniformly so straight
homotopy on those neighborhoods preserves degree by boundary clearance.
This also works for an empty part of a fiber. Connectedness makes the
degrees constant, and exchange equates them since swapping coordinates
in source and target preserves mod-two degree. Their sum cannot be one.

Take a Hausdorff subsequential limit of such invariant components as
ε decreases to zero in the common compact parameter space. It remains
nonempty, connected and invariant, with X,Y genuine and

    |X−Y| = (1+u+v)e ≥ e.

Its image in genuine ordered pairs is a carrier and meets K. At that
image point the length is e, hence u=v=0 in the preimage. Thus C,D
are both genuine for the original A,B of this preimage, giving a
square. The image chord and original chord need not be the same.

## 3. Closed-exterior completions also force a square

Let E be the finite closed exterior and αₑ a circle extension of α
there, obtained by exterior Schoenflies coordinates. We use the
following precise subcritical consequence of [two-anchor lifting][two]
and [equivariant contact transfer, §§1–3][odd]. For each 0<d<e
there is a continuous real antisymmetric lift l of αₑ(R)/αₑ(P)
on all P,R in E with |P−R|≤d, zero at equality. Indeed d<e≤m_*.
On the genuine sublevel the relative lift from §1 exists. Its integer
symmetry sum is zero at equality and constant on components. An
invariant component of the odd locus would be a carrier of length at
most d. Thus the compact clopen odd locus has an odd sign as above.
Subtract half the symmetry sum on the even locus, and half the sum
adjusted by adding that sign on the odd locus. These are integer
corrections whose sums under exchange equal the original symmetry
sum, giving antisymmetry. The cited transfer gives existence of an
antisymmetric exterior lift at this same d, without prescribing its
restriction. In particular this use is valid when e=m_*.

Suppose C,D belong to E everywhere on K but never both to Γ.
Put a=dist(C,Γ), b=dist(D,Γ). Then a+b has a positive minimum μ.
Choose e/√2<d<e with e−d<μ, and move the two points toward one
another by respective distances

    (e−d)a/(a+b),   (e−d)b/(a+b).

The moves are continuous and commute with exchange. A genuine point
stays fixed, and a strictly exterior point travels less than its
clearance throughout the motion. The final pair C',D' has distance
d. The lift l(C',D') transports back along this exterior homotopy to
an antisymmetric real lift g of αₑ(D)/αₑ(C) on K, by covering homotopy
lifting and uniqueness under exchange. Since |A−C|=|B−D|=e/√2,

    l(A,C) + g − l(B,D)

is an antisymmetric real lift of α(B)/α(A) on K. This contradicts
§1. Compared with [the earlier exterior argument][minimum], shortening
comes before lifting the opposite pair, avoiding any cutoff above e.

## 4. Exact triple and scope

Assume square exclusion. On each exact carrier K some completion is
strictly exterior somewhere and some completion strictly interior
somewhere, by §§2–3. Use the [global phase gate][gate], whose real
phase is odd on the ordered cylinder and whose zeros give both
completions strictly on the selected side. It has a zero on K.
For selected interior, min(f(C),f(D)) passes from positive to
negative, hence vanishes somewhere on K. There exactly one completion
is genuine and the other strictly interior. For selected exterior use
max(f(C),f(D)) instead, obtaining a genuine completion and a strictly
exterior other vertex. In either case the diagonal is exactly e.
In the sign convention of the [signed band][band] for selected
interior, the central phase and its two adjacent levels ±π/4 are all
attained by connectedness and exchange. This makes no claim that
the nonzero index of a more remote band localizes at length e.

For any essential triple family with genuine leg AH whose relative
phase α(H)/α(A) has no lift zero at collapse, the leg image meets K
by §1. At that configuration its original diagonal has length √2 e.
The triple just forced on K has shorter diagonal e, but these
conclusions need not hold at the same ordered pair of K. Moreover
every exact positive-length triple locus has a real lift of its
genuine leg phase by taking the forward boundary offset, since the
leg never collapses. The present argument thus does not supply
descent of the minimum **essential** triple scale. It excludes the
all-interior alternative for the exact carrier, without claiming
that every minimizing carrier with varying lengths has that property.

[minimum]: https://github.com/Ccampbellwitt/SquarePeg/blob/04dabfaa84c490c4506ba92ab5ef6f14e00ac93d/research/2026-12-14-c4-minimal-exchange-completion-descent.md
[critical]: https://github.com/Ccampbellwitt/SquarePeg/blob/04dabfaa84c490c4506ba92ab5ef6f14e00ac93d/research/2026-12-14-c4-critical-exchange-odd-lens-barrier.md
[two]: https://github.com/Ccampbellwitt/SquarePeg/blob/04dabfaa84c490c4506ba92ab5ef6f14e00ac93d/research/2026-12-14-c4-two-anchor-exterior-lift.md
[odd]: https://github.com/Ccampbellwitt/SquarePeg/blob/04dabfaa84c490c4506ba92ab5ef6f14e00ac93d/research/2026-12-14-c4-equivariant-odd-contact-transfer.md
[gate]: 2026-12-13-c4-b-completion-phase.md
[band]: https://github.com/Ccampbellwitt/SquarePeg/blob/04dabfaa84c490c4506ba92ab5ef6f14e00ac93d/research/2026-12-14-c4-signed-phase-band-essential-interior-transfer.md
