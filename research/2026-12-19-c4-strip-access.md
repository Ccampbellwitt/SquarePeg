# Comparing disjoint projected families at the strip boundary

**Conditional paper argument.** Assume one hypothetical square-free
Jordan curve. Use the strip of lifted ordered pairs s<t<s+1. For
each projection require that the two distinct actual vertices
uniquely specify the third actual vertex by the fixed square
formula. Use connected families of genuine triples, of either
order where indicated. Suppose their projected closures **relative
to the open strip** are disjoint. Four distinct alternating
limiting endpoints on the two edges are then impossible. This is
used for the [two signed bridges](2026-12-19-c4-diagonal-bridge.md).

For instance, in the direct square convention P,C,D,B any CD
projection specifies the second side prediction B as actual and
the first P as missing. A DB projection makes the first actual
and the second missing. Intersecting relative closures would
force a genuine square. For two projections in the same role,
incompatible locally constant labels at genuine points also
exclude intersection when these labels extend to the relative
closures. In each case a limit with the two projected marks
distinct still gives nonzero size. Missing signs persist by
square exclusion.

## Access from the open strip

Both lifted images are bounded by the argument below. Write E and
F for their disjoint relative closures. They are connected.

Use horizontal coordinate s and vertical coordinate y=t−s. At
either boundary line there is the following smallness property.
For each ε>0 some closed collar relative to the open strip has
a finite relatively clopen partition of each image closure in it
into pieces of horizontal diameter <ε. Indeed a small gap to either
boundary forces small physical distance between the two projected
marks, hence uniformly small legs for the triples. Use the finite
clopen partition in [paired-level](2026-12-15-c4-paired-level.md) §5 on the actual triples, then
pull back to the strip. The third actual mark is a continuous
function of the given two, including in the relative closures.
Lift the short parameter arcs of the first mark to real intervals,
splitting by translate, of which only finitely many are needed by
boundedness. This gives the stated partition.

Take bounded open neighborhoods U,V of E,F with disjoint relative
closures in the open strip. Choose them narrow enough that at each
of a sequence of collar depths δ_n decreasing strictly to zero,
the parts of U and V in each closed collar have connected subsets
of horizontal diameter <2^(−n). More explicitly, use the preceding
partitions at diameters <2^(−n−1) and depths δ_n<1/4. The pieces
are relatively closed in the open strip, so give them pairwise
disjoint open neighborhoods of horizontal diameter <2^(−n).
Require U in each closed collar to be in the union of its prescribed
neighborhoods, and likewise V. These open requirements on U,V
intersect to open sets because the collars are locally finite in
the open strip. Retain only the component containing E or F. The
resulting open connected sets are path connected.

For each horizontal seam of height δ_n or 1−δ_n, take the two
compact disjoint traces of the relative closures of U,V. Their
union in the line has finitely many monochromatic runs: group
points of one color whenever there is no point of the other
between them. Distinct nonempty traces have positive separation,
so only finitely many color alternations fit. Add the closed
interval hull of each run to its own color. Such links miss the
opposite open set and its links, also on different seams.

For each prescribed endpoint independently take paths in its color's
open set from a fixed point of that color to successive witnesses
tending to that endpoint. Ignore finitely many initial seams so the
fixed point lies outside the collars. For every fixed seam on the
chosen side, the path eventually has a last hit of the seam, and
the remaining tail is in the corresponding closed collar. By a
diagonal subsequence the run of this last hit stabilizes at each
seam. Now concatenate an initial path to the first stabilized run,
then for each n the segment of one sufficiently late path between
its last hits of seams n and n+1, joining the prescribed endpoints
in the stabilized runs by horizontal links. The last hits occur
in the stated order by continuity. The chosen segments tend
uniformly to the prescribed endpoint: they lie in collar n, have
horizontal distance <2^(−n) from their own witness by the connected
tail property, and we may take that witness within 2^(−n) of the
endpoint. The joining links between these segments also shrink
to the endpoint, since both ends do. Thus the concatenation extends
continuously there. It is disjoint from every construction for the
other color inside the strip.

Joining the two resulting paths of each color at the fixed point
gives paths with exactly the prescribed boundary ends. Place them in
a large closed rectangle with vertical edges beyond the bounded
horizontal range. Alternating distinct ends contradict the planar
crossing lemma.

For two crossings written in bottom, top order as (a,h) and (b,k),
the forbidden pattern for a translate by j is precisely that j
lies strictly between a−b and h−k. For two ends on one edge,
a return with one end on either side of an endpoint of a different
crossing also alternates. No strict restriction follows from
equality at that edge.

## Bounded horizontal lifts

[The global side argument](2026-12-16-c4-exterior-vector.md) §2 gives a real
lift of the actual parameter c on the entire genuine triple space
T by the nonzero global side winding.
For a missing interior corner the normalized side vector is (1,0) and
the same root argument applies separately. The finite partition argument
then gives a uniform oscillation bound over all connected subsets.

Fix λ>0 sufficiently small for the finite clopen partition of
[paired-level](2026-12-15-c4-paired-level.md) §5 on 0<L≤λ, L the leg length. Each piece has c modulo
one in an open interval of length less than one on the circle.
Further split the piece by the disjoint real translates of that
interval containing the actual real lift c. The resulting pieces
are relatively clopen in 0<L≤λ. A piece missing L=λ is clopen in
T itself, since 0<L≤λ is closed in T and that piece lies in L<λ.
Any connected set meeting such a piece therefore has oscillation
of c less than one. Otherwise every point with L≤λ in the connected
set lies in a piece meeting L=λ, so its c value is within one of
the range of c on the compact genuine set L≥λ. This proves the
bound, and the other ordered mark lifts follow by adding gaps.
Any other continuous real lift of the same mark on a connected
family differs by a constant integer.
