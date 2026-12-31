# One-sided exact scalar synchronization of compact continua

**Conditional topology; no new geometric matching is asserted.**
This complements the capped synchronization result. It is
useful when one actual compact configuration continuum has
its entire physical-side range contained in that of another,
rather than when the common capped size is sufficient.

Let X,Y be compact connected subsets of finite-dimensional
configuration spaces, with continuous scalars $s_X,s_Y$.
Suppose

$$s_X(X)\subseteq s_Y(Y)=[c,d].$$

Then the exact equality set contains a compact connected
subset

$$K\subseteq\{(x,y)\in X\times Y:s_X(x)=s_Y(y)\}$$

projecting onto **all of X**. It may project onto only a
part of Y.

If a chosen $x_0\in X$ and $y_0\in Y$ satisfy
$s_X(x_0)=s_Y(y_0)=c$ (the common minimum), K can in
addition be chosen containing $(x_0,y_0)$. The analogous
statement holds at a common maximum. If both extrema are
common and points at both are prescribed, both corresponding
pairs can be retained in one such K. Except at prescribed
common extrema, no arbitrary seed/end pair retention is
asserted.

## 1. Compact scalar component principle

For a compact connected parameter space X and a continuous
real F on $X\times[0,1]$, suppose $F(x,0)<0<F(x,1)$
for every x. Its compact zero space Z has a connected
component projecting onto every x.

Otherwise each component misses some compact fiber over a
parameter x. In compact Hausdorff spaces components equal
quasi-components, so there is a clopen neighborhood of
that component missing the fiber: for a point of the
component and each point of the disjoint fiber choose a
clopen separator, then take finitely many by compactness
of the fiber. Every such separator containing one point
of a component contains the entire component. A finite
clopen cover of Z by these neighborhoods can be refined
to a disjoint clopen partition, each block missing at
least one parameter fiber.

For a clopen block its one-dimensional fiber degree is
locally constant on X. At a fixed parameter the block's
compact zero subset in [0,1] is separated from the other
zero subset and from the endpoints; isolate it in finitely
many intervals with clear ends. Compactness and continuity
preserve that isolation and the endpoint signs at nearby
parameters. Its signed degree is therefore constant on
connected X and is zero since the block misses some fiber.
Additivity would make the total fiber degree zero,
contradicting +1 from the endpoint signs. Thus the claimed
component exists. No transversality or path-connectedness
is used.

## 2. Exact one-sided lift

Work with the compact graph of $s_Y$ embedded in the
product of its configuration coordinates and one scalar
coordinate. If c=d both scalars are constant and the
whole product suffices. Otherwise choose points of the
graph at c and d. By connectedness, for every sufficiently
small eta there is a finite eta-chain of graph vertices
between them (the equivalence classes of finite eta-chain
reachability are clopen). Join this chain piecewise
linearly in the ambient graph-coordinate space. Append
or perturb the first and last scalar endpoints slightly
to c-eta and d+eta, keeping their configuration coordinates
at the chosen extrema. This auxiliary continuous path
$G_\eta(t)=(g_\eta(t),r_\eta(t))$ stays within a distance
tending to zero of the actual compact graph.

Apply 1 to

$$F_\eta(x,t)=r_\eta(t)-s_X(x).$$

The endpoint signs are strict throughout X. There is a
compact connected zero component projecting onto all X.
Take its image under

$$(x,t)\longmapsto (x,g_\eta(t),r_\eta(t)).$$

These are connected compact sets contained in a uniform
shrinking neighborhood of $X$ times the actual graph
of Y. A Hausdorff subsequence converges to a connected
compact subset of that actual product. Since
$r_\eta(t)=s_X(x)$ on all selected points, the limit is
in exact scalar equality. Surjectivity onto X persists:
for each x choose an image point above it and pass to
a convergent subsequence (using the already Hausdorff
convergent sets). Project off the scalar coordinate.

The interpolated chain points are not claimed actual
configurations; only the final compact limit is actual.

## 3. Retain the common extrema

When the common minimum c is prescribed, start the chain
at the graph point of the chosen $y_0$. Ensure it has a
first next vertex within eta (repeat the start vertex if
needed). Give the first scalar endpoint c-eta. In the
remaining intermediate chain vertices raise scalar levels
at or below c by at most eta so that every subsequent
vertex has level strictly above c; the final endpoint
d+eta is also above c. For instance clamp intermediate
levels below c+eta up to c+eta. With piecewise-linear
scalar interpolation the equation $r_\eta(t)=c$ has a
**unique** solution on the first short segment. Its
configuration coordinate tends to $y_0$ as eta tends to
zero. Since the selected zero component projects onto
every x, it contains the pair above each x of side c,
in particular the chosen $x_0$. Its Hausdorff limit
therefore contains $(x_0,y_0)$. Exactly the same
argument with the chain reversed retains a prescribed
common maximum. If both extrema are prescribed, clamp
all intermediate scalar levels into
$[c+\eta,d-\eta]$ for eta<(d-c)/2; the endpoint roots
at c and d are each unique on their respective short
segments. Both prescribed pairs are retained.

For original cap excursions this can provide exact-side
synchronization of a smaller-range compact prefix at
sides at least the starting side d with a larger-range
prefix, retaining both chosen starting seeds when d is
their common minimum (and suitable chosen high endpoints
if the maxima agree). It may analogously pair a smaller
whole cap truncation through a prescribed common-minimum
outer visit, but the fixed interior starting seeds need
not then be paired. It does not synchronize the entire
larger side range or guarantee any common physical pair,
observer, or prediction. Applications must establish
actual components with the needed side-range inclusion
and extrema, not reselect configurations at each level.

Paper topology only; the original joint contact and
unrestricted conjecture remain open.