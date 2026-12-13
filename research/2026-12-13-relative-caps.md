# Relative matching from paired winding, including deep returns

Paper-level extraction on the same hypothetical square-free Jordan
curve. The input is the common signed mass of [paired boundary
winding](paired-boundary-winding.md), as used in [the chord
grid](2026-12-12-chord-grid.md). After that input the argument needs
only simplicity. It combines [net exits](2026-12-13-net-exit.md) with
[passage transfer](2026-12-13-passage-transfer.md).
[Lean](../SquarePeg/RelativeCaps.lean) verifies the noncrossing graph
bound and scalar estimates. It does not formalize the planar extraction.

## Result

For shrinking containing radius R there is one common center off Γ,
with shared winding magnitude W at least of order R⁻². Put
m=floor((W/20000)^(1/11)), d=1/W and δ=1/W³. Work sufficiently far
along the sequence that m≥3. On **each** genuine flank one of the
following holds, possibly differently on the two flanks.

* There are m disjoint proper angular crossings of width 2πm with the
  same grid signatures of §2 of the passage-transfer note.
* There are m disjoint arcs with both ends on radius δ, interior above
  δ and a marked point at radius at least d. Each contains two genuine
  radial crossings from δ to d, one on each side of the mark.
  The first legs have common signatures and the second legs have
  common signatures, on the **same m arcs**.

The charts use only lifts differing by full turns. For the angular crossings or the two selected radial legs, matching errors
are at most 12π/m in angle and log(6W³)/m in **log radius**. In
particular the radius ratio tends to one even at the smallest selected
scale. This includes the trimmed passages between disjoint grid cells
of #212. Every point on the selected arcs has absolute net angle
at least πW/8 in either direction up to its first hit of the original
flank's radial extrema. These are not the stopping radii δ and d.

## Choosing a high range

Let W(q) be the common positive part of the signed chord-closed indices,
meaning the minimum of the two positive parts after choosing the common
sign. Its integral is at least c>0. Write D(q) for distance to the
nearest of the four flank endpoints. In the containing disk,
the integral of 1/D is at most 16πR by summing the four kernels over
radius-2R disks centered at the endpoints. Discard W(q)D(q)≤1 at cost
at most 16πR and W(q)≤c/(2πR²) at cost at most c/2. Choose q in the
remainder off the null curve and chords. Write W=W(q). In particular
every original endpoint has radius strictly greater than d. Fix a
high threshold d′ strictly between d and D(q).

On one flank A take a proper crossing C of its full radial range [a,b]
as in the net-exit note. Work in (lifted angle, radius). The lift of A
lies between C shifted by ±2π. At **the same radius** as any point of
A, its horizontal rays left and right must hit the respective translated
crosscuts, even at a wall. In particular at the lower-angle endpoint
of A some point of C is at angle at most that endpoint angle plus 2π.
At the higher-angle endpoint some point of C is at angle at least that
endpoint angle minus 2π. Both contacts are above d′. Since the chord
contributes at most π, the angular span h of the compact high set
C ∩ {radius ≥ d′} is at least 2πW−5π, hence at least πW.

The high set can be disconnected. Between its angle extrema every target
is within π of a high angle. On C between the extrema each component below d′
has endpoints on radius d′. Their lift difference has magnitude less
than 2π by the one-sided excursion lemma (close the simple excursion
by either boundary arc and apply Jordan winding). To account for
overshoot, replace **all** low components between the extrema by linear
interpolation of their endpoint angles. This is continuous by uniform
continuity, including at accumulating components. Apply the intermediate
value theorem to this replacement. Each interpolated value is within
π of a high endpoint. No interpolated point is used as a contact.

In the interval between high extrema remove open neighborhoods of
radius πW/8 about the two C endpoint angles. A remaining interval J
has length at least (h−πW/2)/3 ≥ πW/6. Every C point over J is interior
to C. In either parameter direction its first radial extremum of A is
the corresponding C endpoint, proving the claimed net bound.

## Two stops per start

Fit 156m¹⁰ consecutive slots of length 12πm inside J, possible since
1872m¹¹≤W/6. Choose a high start within π of each slot midpoint.
In **both** directions stop at the first angular displacement of
absolute size 4πm from the start or first radius δ. Give angle priority
on ties. The C endpoints force stopping. All stopped arcs stay strictly
inside their respective angular slots and hence are disjoint across
starts. Their radii are in [δ,2R].

At least 78m¹⁰ starts have an angular stop or at least that many have
two radial stops. In the first case choose one angular stop per such
start. The intervening lifted angular range contains an interval of
width 2πm with endpoints in 2πℤ. Trim to a proper crossing of this
interval and translate by whole turns. Use the common angular box
[0,2πm] and log radii from log(δ/2) to log(3R). The genuine crossings
are disjoint by planar injectivity. With m² angular and m logarithmic
divisions there are B=m³ cells. The bound N/(13B³) in #212 before
rounding gives at least m copies. The log width is at most log(6W³)
since R≤1 eventually.

## Keeping the two radial legs together

In the second case use the entire arc between the two radial stops,
called a cap here. Translate the start angle into [0,2π) and use a
common angular box [−5πm,7πm]. Each cap is strictly inside its angular
walls, stays above δ except at its ends, and remains disjoint from all
other caps after translation. On each side take the leg from the δ
endpoint to the first hit of d. Since
the mark has radius at least d′>d, the two legs are disjoint.
Apply #212 with the axes interchanged to these proper crossings of
the rectangle with radial walls log δ and log d. The same m² by m grid
gives B=m³. The cap portions beyond the first hits of d need not stay
above d.

Order the legs along the δ wall. The interval cover in #212 partitions
the whole ordered list into V≤2(B²+1)(2B+1)+1≤13B³ consecutive blocks
with constant signatures, by cutting at the changes of all tagged
intervals. The pairing of endpoints by caps cannot interleave: close
one cap by its segment on the δ wall. A second cap starting strictly
inside that segment enters the bounded side locally and cannot end
strictly outside it without crossing the first cap. This argument takes
place in the full upper half-plane, irrespective of returns across d.

Contract each consecutive block to a vertex. The distinct unordered
pairs of different vertices thus give a simple noncrossing graph in
linear order: strict alternation of four blocks would force alternating
endpoints. There are at most 2V such pairs. For V≥2 the sharper
2V−3 follows by triangulating the ordered polygon, or by splitting at
a diagonal as in Lean's pair_count. Add at most V loop types and allow
two assignments to the two parameter directions. There are at most
6V≤78m⁹ ordered types. Thus at least m caps have the same ordered pair
of leg signatures. The pigeonhole argument does not choose the two
legs independently.

## Consequence and remaining gap

In the angular alternative apply the [eighth-turn test](2026-12-13-net-exit.md)
on a selected crossing. If the exceptional pair occurs, for m sufficiently
large its cells are disjoint. On every retained crossing the associated
trimmed passage transfers. The endpoint angle difference is within
24π/m of π/4 and the larger-to-smaller ratio is at least
√2 exp(−2 log(6W³)/m). This estimate does not lose its meaning when
the lower witness is close to δ. It does not preserve a strict jump.

In the radial case the ordered legs match but the intervening cap
need not match. Neither case controls all visits below δ on the rest
of Γ. To close C4 one must still obtain a protected fourth contact,
for instance by controlling the joint detour of the paired legs, or
a scale-sensitive contradiction. C4 and ROOT remain open.
