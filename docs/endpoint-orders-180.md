# Three complementary projected pairs constrain 180° remote returns

**Conditional connected-continuation restriction.** Let I and E be
the reverse-interior AQ-marked and reverse-exterior classes of
[finite-all-gap](finite-all-gap.md). At positive side cut at
a support avoided by B and use lifts c'<b<a<c'+1, 0<b<1.
The complementary projections
I_BA/E_AC, I_AC/E_BA, I_CB/E_BC
give the same completed square at any equality of actual
projected pairs (with the same physical marks, including deck
shifts). Square exclusion makes those projected sets disjoint.

Write L(w),U(w) for lower and upper strip endpoints with first
coordinate w. At a shrinking configuration the middle true mark
determines which cyclic gap approaches one:
   
| Middle | BA | AC | CB | BC |
|---|---|---|---|---|
| B | L(w) | U(w) | L(w) | U(w) |
| A | L(w) | L(w) | U(w−1) | L(w) |
| C | U(w) | L(w+1) | L(w) | L(w) |

The protected B lift cannot pass through the supporting cut;
if an endpoint approaches the cut use the corresponding one-sided
lift. The strict table below addresses distinct remote points
w,v,p in the open cut interval. Coincident or cut endpoints
require separate analysis.

## 1. Starting attachments even in a finite chart

The finite cap removes ALL selected configurations with s<d
and B in the central cell. Artificial starting attachments can
therefore follow the exact model's similarity rays from s=d
down to a chosen tiny positive side. Exact complementary
projections of the finitely many fixed-size roots are separated
(no exact model square); uniform approximation gives a
separating neighborhood connecting each approximate selected
seed to its exact ray near d. For comparison paths farther
below d, any interfering actual opposite-class projection
determines the same candidate side from the projected physical
pair. By making the approximation tolerance small relative
to fixed d and taking a compact initial near-d interval first,
the interfering side is <d and reconstructed B lies well
inside the cell. It belongs to the deleted part. The final
closures to the strip edges also have these small-mark,
side<d margins. Thus the exact model rays in signed-radius
parameter coordinates may be clipped at a common small gap
and attached to the edge in their exact normalized order.
This is an artificial attachment argument, not persistence
of actual model configurations below the error scale.

## 2. Alternation of majority B-middle starting seeds

For distinct p (initial cell), w (I remote), v (E remote),
take all three complementary projection pairs and integer deck
translations of E. The column orders are:

| Column | Order |
|---|---|
| 1 | w<v<p |
| 2 | v<w<p |
| 3 | p<w<v |
| 4 | p<v<w |
| 5 | w<p<v |
| 6 | v<p<w |

For majority B-middle I and B-middle E starts, Y means
one pair has strictly alternating endpoint order on the
boundary of a common lifted strip:

| Remote modes I,E | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| B,B | – | – | – | – | – | – |
| B,A | Y | – | – | Y | – | – |
| B,C | Y | – | – | Y | – | – |
| A,B | – | Y | Y | – | – | – |
| A,A | Y | Y | Y | Y | Y | Y |
| A,C | Y | Y | Y | Y | Y | Y |
| C,B | – | Y | Y | – | – | – |
| C,A | Y | Y | Y | Y | – | – |
| C,C | Y | – | Y | Y | Y | Y |

The test [endpoint_orders_180](../tests/test_endpoint_orders_180.py)
checks the finite endpoint combinatorics with exact rational
representatives of the six strict orders. This table is
order-only, not a numerical extrapolation: comparison of
coordinates plus integer shifts depends only on the integer
parts and relative order of p,w,v in (0,1); only finitely
many shifts can interleave their ranges.

For a Y entry, under square exclusion the two original
increasing selected collections must have cross-matched
edge-end limits. Indeed if the E collection has no
limit at the I foot of the indicated projection, the
sufficiently late I low/upper closure there is disjoint
from the entire E collection. Fix the resulting compact
I connection and attachments first, then attach a late
E at its distinct foot avoiding that fixed I. The
alternating strip orders now force actual complementary
intersection (the artificial parts are disjoint by the
clearance and starting attachment construction).
Thus E must also approach the I foot on that edge.
Interchanging roles gives the reciprocal requirement.
This is matching of LIMITS in collections, not equality
of actual positive-side pairs. Different remote limits
on one collection can remain possible.

## 3. Minority seeds and the surviving obstruction

The two minority A-middle I roots have signed sum zero.
Exact interval starting-order comparisons show in
I_AC/E_BA that eight E roots start earlier, signed sum
zero, and the last E starts later with charge +1. In
aligned I_CB/E_BC the E attachment is earlier for all
nine. For minority I and last E both remote B-middle,
the deck-shift table alternates at every strict endpoint
order (see the same exact test for minority rows).
But neither minority I nor that last E is forced active
by the degree alone: signed roots can combine on inactive
components. No geometric nonmixing lemma is established.

Most importantly majority middle-B start and both
remote B-middle still have NO alternating endpoint order,
in any of the three complementary projections or deck
shifts. Capped synchronization, distinct terminal limits,
and even the same protected observer at a fixed positive
side ([polygon obstruction](same-observer-180.md)) do not
exclude that case. Next force a mode switch, restrict
mixing between signed active clusters, or use the actual
geometric passages rather than only endpoint order.

Euclid derived the projection table, artificial starting
attachments and local interval checks; Lead integrated
the result and explicitly retains all unproved clearance
and endpoint conditions. The unrestricted conjecture is open.
