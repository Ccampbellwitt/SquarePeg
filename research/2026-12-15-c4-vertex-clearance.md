# C4-G · A separated pair with a mark away from all three vertices

December 15, 2026. Paper proof using the minimum-family input and
[paired level argument](2026-12-15-c4-paired-level.md), §§2–6. C4 and
ROOT remain open.

## Result and scope

Take the family T there, with A,B,C in cyclic order, changing parameter
orientation if needed. The leg L has maximum M, the unrestricted minimum
for an essential triangle family in leg units. Work on a fixed hypothetical
square-free Jordan curve Γ. Write D_d for the directed test in §4 and use
the same test with bound M for D_M. For distances to D_M take its compact
physical image in Γ² with the maximum metric.

For every M/√2 ≤ d < M and every allowed cut partition, the modified
level defined below has a connected sweep of ordered pairs. It contains
a compact connected subfamily with all of the following bounds uniform
in d and the partition.

* Parent length, pair separation and the diameter of the family in the
  physical tuple (A,B,C,X,Y) are bounded below by positive constants.
* After naming the two marks, X has uniformly positive distance from
  each of A,B,C. Throughout this subfamily one of the following holds.
  1. X is on the unmodified level W_d=1/2, so AX and BX cannot both
     belong to D_d.
  2. AX has uniformly positive distance from D_M, and the other mark
     Y is on W_d=1/2.

The level change is confined to a small neighborhood of A. Both marks
are on the modified level, and at least one is always on the unmodified
level on the separated sweep below. In case 1 the second mark might lie
in the modified region. We do not infer two simultaneous original levels
throughout, or positive clearance from D_M in case 1. A lone point near
C failing a length test would be easy to produce. Here the extra mark
belongs to a connected family of simultaneous roots. It still need not
be Q.

## A lower bound on travel

For some b>0 and arbitrarily small choices of ℓ>0, in fact for all
sufficiently small ℓ, the following holds. Suppose a compact connected
family of genuine parents with ℓ≤L≤M contains two members with L≤2ℓ
where the local order of some fixed pair of distinct vertices reverses.
Local order starts after the unique large gap. Then the family reaches
L>0.9M and its A projection has diameter at least b.

Otherwise take ℓ tending to zero and retain the forward offset of
the specified pair, passing to a fixed pair and a Hausdorff limit in
the closed gap model. The limit spans both ends of that offset. The
corresponding phase has no lift zero on collapse on the physical
triangle image, since the pullback would differ from the offset in
turns by a constant integer. At least one of AB, AC is essential
by subtraction. The minimum therefore forces maximum M. Nor can A
be constant. If A=a, the other endpoint of the essential leg ranges
over Γ, since any omitted point gives a branch normalized at a.
The rotation about a by a fixed quarter turn then takes all of Γ into
Γ. Iterating from any other point gives a square. The two conclusions
exclude both a sequence with maximum ≤0.9M and one with A diameter
tending to zero.

## Choosing the two levels

Use the distance-ratio extension w_d from §4 of the paired level note
through length M. Above M interpolate linearly in length from the
distance-ratio function to the constant 1 at length 1.2M, using 1
thereafter. This preserves the binary tests. Use this w_d to form
the unmodified W_d of that note. Uniform omission on the small families
in §6 still holds, because the blending coefficient is fixed continuous
and the lengths of AX and BX differ by at most L.

Fix ℓ small enough for the travel bound and the omitted intervals G_i
and lifts F_t in §6. For ℓ≤L≤2ℓ require that all three vertices and
the whole short parameter arc containing them lie a positive distance
from the assigned G_i. This follows by choosing the compact products
away from equality as there, then reducing ℓ by uniform continuity.
Let H be the common Lipschitz bound on F_t. Use r′ for the difference
of the lifted coordinates of the ordered marks as in §6.

We choose 0<ε<1/4 before choosing the size of the modification. For
parents with L≥ℓ the forward offsets of any two distinct vertices
belong to [m,1−m] for some m>0 by compactness. Take ε<m/4.
For sufficiently small physical neighborhoods of the vertices the
corresponding offsets of marks near distinct vertices lie in
[m/2,1−m/2]. When L≤2ℓ the marks also keep the order of their labels
in the complementary interval of G_i. Thus if r′=ε or 1−ε for marks
near distinct vertices, then L<2ℓ since F_t is the identity above
that threshold. At r′=ε their labels are in increasing local order
and at r′=1−ε in decreasing order. Indeed below 2ℓ the modified
difference is a convex combination of the actual offset with 0 for
increasing order and 1 for decreasing order.

On ε≤r′≤1−ε, both r and 1−r are at least ε/H. Thus the marks have
physical separation at least σ>0 by compactness and injectivity. Choose
δ>0 small enough that neighborhoods of radius 3δ have all the preceding
order properties, 10δ<min(ℓ,σ), and the δ neighborhood of A misses
the assigned G_i on small parents. Also impose two more conditions.

* At L>0.9M every X within 3δ of C has |BX|>1.2M and lies after B
  and before A in cyclic order. This follows from |BC|=√2 L,
  compactness and injectivity. Here W_d=w_d(A,X)−1≤0.
* On every connected family of genuine directed contacts AX of length
  ≤3δ the A diameter is less than b. Square exclusion gives a unique
  continuous choice of third vertex on this set by closed gluing.
  Apply the small-triangle result of §5 and uniform continuity of γ.

Let χ be continuous, one on [0,1/2], zero on [1,∞), linear between.
Let a increase linearly from zero to one on [ℓ/2,ℓ], constant outside.
Take

    W*(t,X) = W_d(t,X) (1 − a(L) χ(|X−A|/δ)).

The end signs, values at B and omission of the G_i are unchanged.
By the paired level proof there is a compact connected sweep with
L≥ℓ and r′ spanning [0,1]. Use [strip crossing](../SquarePeg/StripCrossing.lean)
to take any compact connected crossing K of [ε,1−ε] inside it.
Both marks on K are at least δ/2 from A. At most one mark is within
3δ of A.

## The separated crossing cannot be supported on old vertices

There is a uniform η>0 such that on K either

* some mark has distance ≥2δ from A and ≥η from both B and C, or
* some mark X within 2δ of A has AX at distance ≥η from D_M.

Suppose otherwise, and use counterexamples with η=1/n. For large n
both marks must each lie within 2δ of A, or within 1/n of B or C.
These three closed regions are pairwise disjoint on the protected
parents. Each mark therefore has a fixed label by connectedness,
and the labels differ by σ separation. Their local order reverses at
the ends of K by the choice of ε. The travel bound forces L>0.9M
somewhere, excluding C by the first additional condition on δ.
The labels are therefore A and B.

The A-labeled marks are at least δ/2 from A. Their AX chords have
distance less than 1/n from D_M throughout each crossing. A Hausdorff
limit of these compact connected chord sets is a connected subset
of D_M with lengths in [δ/2,2δ] and A diameter at least b. This
contradicts the second condition on δ.

In the first alternative the stated mark is on W_d=1/2 with a margin
of δ to the modified region. In the second the A-labeled neighborhood
is far from B,C, and the companion is outside the modified region by
σ separation. Both alternatives persist with halved positive margins
in a ball of fixed small radius around the selected physical tuple
within K, by the triangle inequality. In particular in the second
case the distance to the fixed compact D_M remains positive.

Finally, the physical diameter of K has a uniform positive lower
bound. On the compact space L≥ℓ, |X−Y|≥σ the quantity r′ is a fixed
continuous function of the tuple. The actual forward offset is unique
there, and the finitely many lifts used at small L agree at 2ℓ.
Uniform continuity and the variation 1−2ε prove the bound. Apply
connected strip crossing to physical distance from the selected tuple
between zero and a fixed radius smaller than both the persistence
radius and half the diameter bound. This proves the connected
subfamily assertion. Obtaining actual fourth contact from that
subfamily remains open.
