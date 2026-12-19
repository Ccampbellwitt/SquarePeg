# Exact running radii on one connected family

Assume the calibrated exterior and interior angle data and square
exclusion of [the four comparisons](2026-12-19-c4-track-proof.md).
There are two versions of the input. Both use the same curve throughout.

* In [RunNeutral](../SquarePeg/RunNeutral.lean), use the hypotheses
  of `four_tracks`, including the two real B→C-long limits with
  U_D tending to 0 and 1. Also bound the lift c on each positive
  slice b+1−c=t. The bounds can depend on t. The argument for
  [bounded parameter lifts](2026-12-16-c4-acute-exposure.md) is
  on paper. It gives more than the formal slice assumption.
* More generally [Projected.exact](../SquarePeg/RunParents.lean)
  allows two independent preconnected sets of pairs a<b<a+1.
  Write A=γ(a), B=γ(b) and

      G=A+(1+i)(B−A)/2,     H=A+(1−i)(B−A)/2.

  On each set require G strictly exterior, H actual, and a bounded
  range of a at each fixed positive b−a. Have a sequence in each
  tending to a real diagonal point, with the points allowed to
  differ. Require the exterior reading −χ(G,A)+χ(B,A)+1/8
  eventually above 1/2 on one sequence and below 1/2 on the other.
  The first version supplies exactly these data at (a,b)=(c,b_parent+1).
  In that substitution G=P, H=D and the reading is 1−U_B.

## What Lean proves

For **each** sufficiently small positive σ there is one increasing
union of compact connected nonempty sets of pairs in 0<b−a<σ.
The union is connected. On the whole union G=γ(g), g<a,
the interior reading −ψ(A,G)+χ(A,B)+1/8 vanishes, and the forward
gap from B to G is greater than 3/4. The sign of ρ(H) is strict
and constant there. In particular these are genuine triples and
the same branch of the angular calculation.

For every sufficiently small d>0 one of these actual triples satisfies

    max { |γ(t)−B| : g≤t≤b } = d.

Moreover in *each* neighborhood of (g,a) there are u<v<b with
u=g or v=a satisfying

    max { |γ(t)−B| : u≤t≤b } = d,
    |γ(v)−B| > √2 |γ(u)−B|.

The strict inequality is for the perturbation. The actual triple
has equality. The center and full running radius are unchanged.
See [Family](../SquarePeg/RunDiagonal.lean),
[Retreat](../SquarePeg/RunSeries.lean) and `radial_families`.
This excludes a bound by √2 on any sequence of these running
radii tending to zero under the given input. The chosen family
and upper cutoff for d may depend on σ. The conclusion does
not include a fixed excess over √2 down to collapse.

## Selecting a component through all the levels

1. [Cut the exterior set](../SquarePeg/RunAnchors.lean) at a
   positive gap less than σ. The component of each late witness in
   the short open exterior sector meets that cut on the parent set.
   Otherwise preconnectedness would separate the part of the parent
   below the cut in this component from the rest. By the slice bound
   the cut lies in a compact subset of the sector. Indeed its limits
   have H actual and G weakly exterior, and a G contact there would
   be a square. A subsequence stays in one open component, so we
   have an exterior connection from a fixed witness to points tending
   to its diagonal limit. This does not require an actual connected
   tail of parents in the short strip.

2. In the strip [round the two readings](../SquarePeg/RunEarly.lean)
   on the closed sectors. Take the bit for rounded value ≥1.
   At zeros of ρ(G) the exterior bit minus interior bit can be
   nonzero only for exterior reading near 1 and interior reading
   exactly 0. The gap formula gives the claimed earlier contact.
   [Extend the mark](../SquarePeg/RunMarker.lean) continuously
   using the unique actual parameter in [a−1/2,a] wherever it
   exists. Include g(a,a)=a. Away from those pairs the extension
   need not be a parameter of G.

3. Use a compact convex [exhaustion](../SquarePeg/RunCollar.lean)
   of the strip containing the two fixed witnesses. On a window
   let Z be the full compact zero set. Any continuous integer jump
   on Z is the difference of two continuous integer readings on
   the closed negative and positive sectors. To see this, extend
   the jump to a continuous real w. Lift the circle map with phase
   w on the positive sector and 0 on the negative one, using turns.
   The lift and the lift minus w on the respective sectors give
   the two integers. See [realization](../SquarePeg/JumpExtension.lean).
   Their difference between the comparison endpoints is independent
   of the realization by [uniqueness](../SquarePeg/JumpPotential.lean).

4. Restrict the jump of step 2 to any clopen subset of Z, setting
   it to zero elsewhere. The resulting endpoint difference
   [is additive and compatible](../SquarePeg/JumpWeight.lean) on
   clopens, with [nonzero total](../SquarePeg/RunIndex.lean).
   Select a component such that every clopen neighborhood contains
   a clopen of nonzero weight. This smaller clopen need not contain
   the component. [Compactness](../SquarePeg/ClopenSupport.lean)
   gives supported components, and [compatibility](../SquarePeg/NestedSupport.lean)
   gives a single chain across the exhaustion. Every member lies
   in the active contacts. A supported component retains a
   [nonzero localized turn](../SquarePeg/RunWindow.lean) in
   every clopen neighborhood along every comparison, even when
   the ends move through connected sets avoiding active zeros.

5. [RunGauge](../SquarePeg/RunGauge.lean) takes the maximum over
   [min(a,g),max(b,g)] about the center at parameter a+b−g clipped
   to [a,b]. It is continuous, zero on the diagonal and at least
   |A−B|/2. Near any earlier active hit it depends only on b.
   Indeed g<a and the radius at g is strictly below that at a.
   Take d below the minimum on the fixed comparison. The two
   exterior paths of step 1 lead to another straight comparison
   entirely below d, by continuity along the intervening diagonal
   segment. Interpolation and the [level crossing](../SquarePeg/RunLevel.lean)
   give a compact connected level set joining the two paths.
   All slides on this level toward the diagonal from that crossing
   fit inside one later window by compactness and d>0.

6. If the strict conclusion fails on the supported component at
   level d, every such encounter has both a local radial minimum
   at g and a local maximum at a about B. By the [disk argument](../SquarePeg/RunDisk.lean)
   each horizontal passage then has a weak sign, stable under
   restriction even on zero intervals. [Reroute](../SquarePeg/RunRoute.lean)
   through the level by horizontal slides and segments missing
   the component. This uses the product neighborhoods of step 5
   and preconnectedness. It requires no path in the level itself.
   [Weak sign isolation](../SquarePeg/WeakSigns.lean) kills every
   localized turn in a sufficiently small clopen neighborhood,
   contradicting step 4. [Exact retreat](../SquarePeg/RunSupport.lean)
   follows by perturbing only a failed extremum. Each d uses
   the same nested union.

## Paper refinements and remaining issues

[Two predictions](2026-12-19-c4-jump-record.md) and
[exact levels](2026-12-19-c4-both-shell.md) use a joint bit in
place of the single threshold in Lean. Their gauge interpolates
two maxima. [Compact bands](2026-12-19-c4-both-quant.md)
allow a uniform gain near contacts, with a tolerance on the
contact level. [Nested support](2026-12-19-c4-side-nested.md)
and [separate crossings](2026-12-19-c4-separate-transfer.md)
explain how to keep additional global information. The
[diagonal filter](2026-12-19-c4-diagonal-filter.md) restricts
the other contributions to the selector.

None of these results proves that the required inputs occur in
the general signed balance, or that arbitrary radial returns
contradict square exclusion. Two independent applications cannot
identify the same diagonal. The general C4 and ROOT goals remain open.
