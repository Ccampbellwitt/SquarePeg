# Uniform gains on compact radial bands

**Conditional paper argument.** See [the formal scope](2026-12-19-c4-radial-proof.md)
for the part checked in Lean.

Use [both-shell](2026-12-19-c4-both-shell.md), with its open parameter triangle O, gauge Q and
two opposite bit regions. For any sufficiently small compact band
0<d₀≤d₁, fix a rectangle as there whose low edge lies strictly
below d₀ and high edge strictly above d₁. This uses the construction
only once, choosing the near witnesses at d₀ and using the fixed
positive lower bound at the far join for d₁. Its image is a compact
subset of O. In particular all level crossings can be taken inside
one such compact subset and their two end sets are disjoint compact
subsets off the active set.

Fix an arbitrarily small positive parameter tolerance η. Then some
ε>0 works simultaneously at every d in this band in both-shell's
strict retreat conclusions, replacing √2 by √2+ε but allowing
the final triple to be based near an active contact on a *nearby*
level. More precisely we obtain a genuine active contact at some
d′ with |d′−d|<η and, for an earlier contact, parameters u,v,b₀
with u=g or v=a, |u−g|,|v−a|,|b₀−b|<η, and

    u<v<b₀,       max_{u≤t≤b₀}|γ(t)−γ(b₀)|=d,
    |γ(v)−γ(b₀)| > (√2+ε)|γ(u)−γ(b₀)|.

If the other prediction is interior then we can in addition take
a W as there with v<w<b₀ and |γ(u)−W|>(√2+ε)|γ(u)−γ(b₀)|.
Use reflected statements at later contacts. The chosen active
contact here need not itself fail a local extremum: the strict
violation is within the prescribed tolerance. The constant depends
on this tolerance, the curve, the chart and the band.

Here is a proof. In looking for a uniform gain also in the second
inequality, restrict to an open triangle slightly smaller than O
still containing the fixed compact rectangle image, with closure
inside O. Choose this smaller triangle large enough to contain
all horizontal and vertical slides toward the diagonal starting
from the rectangle image and restricted to Q≥d₀. This is possible
since the outer two edges retain uniform slack along such slides
and continuity and vanishing on the diagonal give a uniform lower
gap throughout Q≥d₀. Denote its closure by K. On K the active
set in a slightly enlarged positive band is compact.
On its interior-other-prediction pieces the W marks of both-shell
are uniformly separated in parameter from a,b, and the strict
second gain is uniform before perturbation. Indeed all the rays
are nondegenerate, W cannot equal Y by square exclusion, and the
closed collection of W marks on the closed arcs allowing λ≥0
is compact and excludes λ=0 and the endpoints. Shrink η once
if necessary, so any first gain with that tolerance also gives a
uniform second gain, preserving the order.

Suppose the first gains fail to be uniform. Choose dₙ in the band
converging to d such that for target level dₙ no nearby active hit in the smaller
open triangle admits the first gain with ε=1/n and this tolerance.
Pass to a subsequence for which the full
compact sets Lₙ=K∩{Q=dₙ} and their connected rectangle crossings
converge in Hausdorff distance to L and T respectively. Then T⊂L
is connected and meets both fixed compact end sets.

At an earlier active point of L in the interior of K, the full
levels near it are horizontal products as Q depends only on b.
The same holds locally for L: approximate any one of its points
by points of the Lₙ and translate them horizontally within the
open product rectangle. However these approximants need not be
active hits. We justify the required radial extrema on L below.

Take any such earlier active point (a,b) of L. Choose approximating
(aₙ,bₙ)∈Lₙ. For every u sufficiently near g, uniformly for all
large n, we have

    max_{u≤t≤bₙ}|γ(t)−γ(bₙ)|=dₙ.

Indeed the lower-limit argument of both-shell applies with any u
in its fixed small interval about g. If either extremum at (a,b)
failed, choose one fixed perturbation u,v of g,a within the stated
tolerances giving strict retreat at center b and level d. Keeping
the actual contact (a,b) on that nearby level, use b₀=bₙ in the
perturbed triple. The last display preserves the exact target dₙ,
and by continuity the fixed strict gain exceeds 1/n above √2 for
all sufficiently late n, a contradiction. Thus both extrema hold.
Use the reflected argument for later hits.

The transfer on the exact level in both-shell now applies to
the points of T. Indeed the slides needed at those points stay in
the interior of K by construction. In the
interior of K, L has the required local horizontal or vertical product
property at every active hit, and these hits have both extrema.
Consequently the assigned bit is locally constant at every point
of T, contradicting its opposite end bits.

This proof yields a strict uniform excess for full radial triples
at each exact d, simultaneously from both ends in the interior
case, close to genuine contacts. It does not give uniform excess
on contacts required to be themselves at the exact d. Nor is any
bound uniform down to the collapsed level asserted.
