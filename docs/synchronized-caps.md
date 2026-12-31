# Synchronized selected continuations through a positive-size excursion

**Paper theorem.** Apply to the actual compact continua of
[observer-markers](observer-markers.md#5-empty-wall-cap-without-a-limiting-spiral)
and [all-gap-charge](all-gap-charge.md), not just local model roots.
This strengthens equal-side pairing: initial fixed seeds can be
retained jointly through the large excursion and the two remote
low ends. The two triples need not share any true mark.

## 1. Equal levels for two compact interval sweeps

Suppose continuous f,g:[0,1]→[L,H] have f(0)=g(0)=L and
f(1)=g(1)=H, L<H (the reversing-endpoint version is identical).
The equality set contains a compact connected subset joining
(0,0) to (1,1), even for reversals or plateaus.

Uniformly approximate f,g by piecewise linear functions with
endpoints fixed, all interior breakpoint values strictly between
L,H, and no coincident interior breakpoint values across the
two functions. In the product of their partitions, equality is
a straight line in each cell, never an entire cell. No internal
grid vertex is an equality point. Every crossing of an internal
edge has degree two in the finite segment graph. Only (0,0)
and (1,1) are on the outer boundary, each of degree one.
Hence a chain of segments joins the corners. A Hausdorff
limit is compact connected, contains both corners and lies
in the equality set by uniform convergence. This does not
give a monotone or single-valued parametrization.

## 2. Guarded cap synchronization

Let X_1,X_2 be compact connected subsets of finite dimensional
configuration spaces, with continuous physical sides s_i.
Fix 0<e<d<b. Let U_i be the original open cap condition.
Assume e≤s_i everywhere, s_i≥d on X_i∩U_i, no point of X_i
on the cap wall ∂U_i has s_i≤b, and fixed seeds x_i∈U_i
have s_i(x_i)=d while chosen outer visits y_i∉U_i have s_i(y_i)=e.

Then a compact connected subset of X_1×X_2 joins (x_1,x_2)
to (y_1,y_2) with
\[
              \min(s_1,b)=\min(s_2,b).
\]
Below b the actual sides are equal; otherwise both are at
least b. One cannot collapse while the other remains large.
If D is a common upper side bound and b≤D, then
b s_1≤D s_2 and b s_2≤D s_1.

Proof without path connectedness. Fix d<M<b tending to b.
The sets in X_i of side≤M inside and outside U_i are compact
and separated by positive distance: a limit on the wall is
forbidden. Connectedness gives a finite η-chain of actual
vertices from x_i to y_i for any sufficiently small η (otherwise
η-chain equivalence classes are clopen). For η below the
separation it cannot jump between the two low sets, so a
vertex has s_i≥M. Take the FIRST such vertex. All earlier
vertices belong to U_i, with side≥d. Use the piecewise linear
path through the chain in the Euclidean GRAPH of min(s_i,M),
including that capped coordinate as an additional coordinate.
The path is uniformly close to the actual compact graph as
η→0, but interpolated configurations are NOT asserted genuine.
Its prefix ends at the first high vertex with capped levels
in [d,M] and endpoints d,M; suffix has levels in [e,M] and
endpoints M,e. Apply §1 to the paired prefixes and suffixes.
Their connected equal-level images glue at the same paired
high vertices. Take M↑b and η→0 with η below each separation.
A Hausdorff subsequence gives a compact connected limit inside
the actual graph product with exact capped equality and both
specified endpoint pairs. Project to the configurations.

## 3. Original odd selected-sign pair

Apply §2 to the compact active components of the original
marked and opposite-sign selections. Use the SAME empty-wall
bound b and fixed interior side d from the common odd cell.
Each seed is fixed by the individual nested cap extraction,
not reselected when e decreases. Let K_i(e) be the corresponding
compact selected cap sets. In K_1(e)×K_2(e) keep the closed
capped equality and the component of the original seed pair.
This contains a pair of outer visits at e by §2. These
components are nested as e decreases. Their connected union
has one fixed seed pair, a visit with both sizes≥b, and paired
outer visits at arbitrarily small common positive side.

This applies without a spiral model to the marked exterior-positive
or interior-reverse pairing. With a cyclic gap wall both physical
limits could still be the original point via the alternate gap end.
When nonzero ALL-gap charge is available for each sign in the
same protected cell, use no gap wall; both terminal physical
limits are then outside that cell. A subsequence has simultaneous
limits (not necessarily identical). Each placement has distinct
true marks at positive side, and the extra segment mark is genuine
and distinct. All clearances are positive on compact positive
truncations under square exclusion.

The capped equality is strictly weaker than exact side equality
through the large excursion. For example take two arcs with
sizes rising from d=1 to 3 and 2 respectively, then falling
to e=1/4, with b=3/2. Any connected joint family joining
paired endpoints projects onto the first whole arc, including
size 3; the second never has size 3. Full equality is impossible,
but capped equality holds. This is an abstract counterexample,
not a Jordan-square counterexample.

## 4. Remaining issue

Opposite signs now occur on ONE joint connected family with
synchronization at both ends and comparable positive sizes
throughout the excursion. They remain different configurations.
Continuity does not give a zero between signs of different
predictions. A common ordered base or a genuinely equal
prediction would suffice. Even a common observer and equal
side do not suffice (see [same-observer obstruction](same-observer-180.md)).
No fourth contact or unrestricted proof is claimed.

Lead developed the synchronization; Euclid and Erdős independently
audited low-set separation, graph interpolation, the equality graph,
fixed endpoints and nested components. [CappedPair](../SquarePeg/CappedPair.lean)
checks the scalar clamp and comparison inequalities, awaiting Lean
CI. The continuum theorem remains a paper proof.
