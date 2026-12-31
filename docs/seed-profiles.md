# Beyond the 216-degree seed: exact profiles and the model-free gap

December 30, 2026. **Partial research, not an unrestricted proof.**
The positive 216-degree conditional contradiction in
[carrier-upper](carrier-upper.md) does not extend merely by changing the
opening in its hypotheses. There is both an exact obstruction to that
extension and a replacement signed probe worth pursuing.

## 1. A model-free marking target

Use the notation of [matched-ends](matched-ends.md) and its odd inside
degree selection. On a compact band of gaps or positive physical sizes,
refine the clopen inside classes by their observer integers. For positive
cyclic order write the right-isosceles triple as A,B,C and its predicted
fourth corner as Q, with Q inside. Along the positive arc BC use the
continuous observer difference W_X=arg(A-X)-arg(Q-X), with the original
consistent lifts. In degrees its endpoints are

    W_B = 90 + 360 k_B,       W_C = -90 + 360 k_C.

The integers are locally constant on the selected roots, hence finitely
many on each compact band. The total inside degree is still odd in at
least one refined class in the selected order (with the corresponding
orientation formulas in the other order). Let n_A and q_A be the
windings of the BC arc closed by its chord, about A and Q respectively.
The argument changes on BC about A and Q are 90+360 n_A and
-90+360 q_A, so subtraction gives

    k_C - k_B = 1 + n_A - q_A.

An odd multiple of 180 strictly between the two endpoint lifts has
one-dimensional signed level degree +1 or -1. All its roots are on the
open segment AQ: the two vectors A-X and Q-X are oppositely directed,
and neither vanishes on the BC arc (the order excludes A, and Q is
interior). On a compact positive-size band the level roots miss the
fiber endpoints with a uniform angular margin. Thus a refined class
of nonzero degree with k_B != k_C has an available marked equation
of nonzero degree by the fiber product argument, without a spiral
model. One need not prescribe the 180 level before choosing the class.

There is a missing selection implication. The residues +90 and -90
alone do **not** guarantee any odd multiple of 180 between the actual
lifts. Consider the positively oriented convex pentagon with vertices
(0,0),(1,0),(2,1),(1,2),(0,1). Take A=(0,0), B=(1,0), C=(0,1),
Q=(1,1). Q and all of the open segment AQ are interior. Both windings
of the arc BC closed by its chord are n_A=0 and q_A=1 (the latter
point is on the interior side of BC). Consequently k_C=k_B.
This is a local obstruction only, not a square-free Jordan curve.
In particular the existence of an interior prediction of positive
size does not give the required marker.

A sufficient next target is a nonzero selected inside degree on a
refined class with m=1+n_A-q_A nonzero, or a nonzero aggregate
weighted degree sum d_j m_j over the inside classes, where d_j is the
localized base degree. The latter would imply the former, but may be
stronger than necessary. Even such a result still needs a marked
cap/persistent continuation and the initial order and lift hypotheses
for the later geometric comparisons. The paired inside/outside
degree theorem alone does not supply them. In particular no inference
to the special 270/405 observer labels has been made.

## 2. Two exact starting profiles

The tests in [test_seed_profiles.py](../tests/test_seed_profiles.py)
use the existing integer interval enumeration of all unit-gap roots,
with the certified angle-lift readings. I is the original carrier
(N,H)=((-90,-45,-45),(315,90,270)); exterior E has
N=(270,-405,-45) and exterior Q; the new **interior** probe T has
(N,H)=((270,-405,-45),(-45,90,-90)). R denotes the reverse class
(N,H)=((270,-45,-45),(-45,-270,-90)). N and H are the actual
boundary-observer readings used in the return-class construction.
Use signed radial coordinates (x,y,z) for A,B,C at the cap; the carrier
side reading is z/(x-z) and the probe reading is x/(y-x).

| Opening | All diagonal roots | I roots | I sign sum | E roots | T roots | R roots |
|---|---:|---:|---:|---:|---:|---:|
| 243 | 154 | 11 | -1 | 3 | 17 | 4 |
| 252 | 148 | 11 | -1 | 3 | 13 | 4 |

At both openings all E roots come strictly *after* every I side
root. Their signs in side order are (-,+,-), and B is outgoing
at all three. The distinguished early exterior +1 cap that made the
216-degree side-only construction work is absent. This refutes that
particular extension of the proof, not square existence for these
openings.

T instead satisfies the following exact inequalities and signed counts.

* Every T is lower, with A incoming, C outgoing and order A<B<C.
  T has total +1. Its signed side prefix before **every** I root is
  +1; all other probe classes occur after the I side roots.
  Thus the initial weighted height grouping for T has mass +1 at the
  early height, independent of the individual signed carrier charges
  (there is no assumption that each carrier charge equals 1).
* T splits into 9 incoming-B and 8 outgoing-B roots at 243, or 7
  incoming-B and 6 outgoing-B roots at 252. The outgoing signs are
  (-,+) pairs, and the open side interval of every pair contains no I
  root. Hence outgoing T contributes zero to every initial side-height
  group. This is a signed sum, not a disconnection of continuations.
* On the increasing unit-gap diagonal row from any I root to any T
  root, the **R class alone** contributes -1. The unique incoming-B
  R is before every T; the outgoing R signs in row order are (+,-,+).
  All outgoing T except the last lie before all outgoing R. The last
  T includes exactly the first two outgoing R signs, which cancel.
  This calculation does not establish conservation of this class in
  an actual global comparison.
* The rational separators 1.78 (243) and 1.75 (252) separate the
  incoming R ratio C/|B| from every incoming T ratio. The complementary
  side separators 1.48 and 1.46 separate **all** T ratios C/|A| from the
  incoming R ratio A/|B|. Except for the final outgoing T, C/B>2.7
  while all outgoing R have C/B<2.7.

The test uses outward integer bounds, not rounded numbers. Root
counts and exact strict margins hold for the specified model, not for
an arbitrary limiting germ.

## 3. What the replacement does and does not give

Assuming the same cap persistence and original nonzero side charge
t_P, let h be the baseline of the side reading. The T signed initial
height h has total +1 by the prefix calculation (all its later height
groups have net zero, even when several groups share a height).
Consequently side-height selection of a remote T component is a
candidate in exactly the local-constant lift setting of
[carrier-upper](carrier-upper.md) §1. It does not require that Q be
exterior to define the side reading. This paragraph is a conditional
signed reduction; the global capped T selection must still be checked.

The earlier first-hit diagonal attachment works for an incoming-B
T by the separators above. For an outgoing T with C/B>2.7 a candidate
closure at fixed C towards B=P instead misses all outgoing R roots
in the model. Only the **last outgoing T** fails this uniform ratio
separation. Its ratio lies between the second and third outgoing R
ratios. Its algebraic R reading is still -1, but the cancellation
(+1)+(-1)=0 does not make the two geometric R projections disappear.
The last outgoing T can have the same side height as its negative
partner and that height can meet incoming T components. A signed
aggregate of zero cannot eliminate this case componentwise. In
particular neither the incoming signed sum +1 nor the row charge -1
alone gives the original fixed starting attachments for every admitted
connection.

The later lower-return self comparisons suggest a route not requiring
an I/T side anchor on the right of P: if R excludes simultaneous
c>=w for the two original families, a late T test with c_T>=w can
be compared with a low I visit having c_I<w using the two diagonal
attachments. This remains subject to constructing those attachments,
in particular for the last outgoing T, and retaining the original
components. It is not a completed extension. A useful next task is
to handle the last outgoing attachment, or to find an extra invariant
that isolates a T selection that avoids it, and verify all
cap/reverse/fixed-top hypotheses before porting the contradiction.

## 4. A cutoff comparison for the formal index

The new candidate theorem
[PhysicalSideIndex.Label.index_recut](../SquarePeg/PhysicalSideIndex.lean)
compares two scalar indices with an identical residual, a narrower
physical kept region, labels agreeing by restriction, and zero label
on the portion of the common row discarded by narrowing. The proof
identifies the two row tests by the identity on the root coordinate.
This is a source-level Lean addition subject to CI, not a proof that
the actual geometric selection satisfies the discarded-row hypothesis.
It is useful for recutting a collar without losing marked charge, but
does not prove joint degree transport with a moving physical slice.
The ordinary Brouwer product/excision identification remains a paper
step, and the Jordan chart/collar construction for a general curve is
still missing.

## 5. Independent work and next assignments

Euclid derived the model-free refinement and the convex pentagon
obstruction; Erdős independently enumerated the two new profiles and
checked the exact R prefix for every T, while challenging the diagonal
attachment step; Gauss audited the geometric degree boundary and
proposed the cutoff comparison. Lead integrated the explicit test,
paper reductions and Lean code. The ten research roles were combined
into these four assignments due to concurrency. No paid resources
were used. The next independent audit must check the marked parity
selection, the last outgoing T case, and slice conservation beyond
the common-row recut. No unrestricted square theorem follows yet.

## 6. A model-free replacement selection and remaining wider-model gap

The later [three-arc marked pairing theorem](observer-markers.md)
provides a model-free marked seed in a different sign/type if
necessary. It does not assert the original positive-order inside
diagonal marker or the original phase attachments. For the two wider
models, the upper T branch can be approached without a shared I/T
limit or I/T side anchor: the T_F before R_L margin and R self-side
comparisons are the relevant tools. The exact R charge on every T
starting row survives, including the last outgoing T. An alternative
to a physical diagonal attachment is a signed closing-index
comparison on a low row. In the exact profile the increasing
fixed-C closure from a T hit to near B=C crosses outgoing R with
net +1, even the last T. Local row conservation and isolating
the actual continuation must be checked under folds and cap
deletion. For a right lower limit w with original I upper visits,
the protected rail and complementary comparison can force a reverse
lower limit at w, but a low-row index can escape at w itself:
transport only up to v<w does not exclude a T hit with c>=w.
The wider-model contradiction still needs this and the original
cap persistence audit. No complete 243/252 proof is claimed.


## 7. Extra exterior probe and signed closing row

Erdős found a further exact class X with exterior prediction in the
original missing-A chart, recharting (J,U,V)=(Q,C,B) in enumerator
(A,B,C) coordinates, with winding readings (-90,315,-45). The extended
interval test gives three X roots for each wider opening: an incoming
mixed-arm root of sign -1 after every I and before every T and R, and
two outgoing roots of signs +1,-1 after all T. Strict ratio
separators separate their candidate starting attachments. In
particular incoming Q/|B|>1.07, outgoing C/B<1.79, all incoming
T C/|B|>1.79, outgoing T C/B>1.98 and B/|A|<.66. Independently
replayed integer intervals verify these root-level facts; CI of the
extended Python transcription is pending.

This suggests the following conditional right-lower strategy.
Use X_D=(b,c) against the T_D projections and X_S=(b,q)
against T_V=(a,b); their positive-size coincident ordered pairs
are forbidden by geometry or give a square. The 315° observation
at C is the candidate protected cut. If I has upper visits and
T has a right lower limit w>P, the protected rail and diagonal
comparison can force X either upper or lower at a parameter at
least w. A complementary alternating side comparison with the
low T projection then forces a lower X_S limit at w. Comparing
X to T on the starting row now captures the signed -1 R prefix.
If the actual caps and attachments persist and transport forces
R lower w, the reverse self-side comparison bounds every
admitted R terminal c<w. Then simultaneous T and X late visits
would force another late R. A T late visit paired instead with
a strictly earlier X lower closure gives an alternating side
crossing. The resulting bound c_T<w would enable the
first-outward-radius contradiction to the 270° observer reading.
Each implication uses the original full connected continuations
and requires verification of the recut, protected cap, first-hit
attachments and side-crossing hypotheses; root profiles alone
are insufficient.

For the left-lower case (particularly the final outgoing T avoiding
the old ratio separator), the extended exact test verifies that the
fixed-C closure in increasing B/C from every T hit has R net
charge +1, while the entire R row has charge 0. A candidate
replacement for the diagonal starting attachment is a signed
fixed-C closing-row comparison. To use it away from the exact
germ, one must prove the **uniform zero total charge of the folded
local tiny-gap row** after micro-deletion, transport the +1
closing charge on the original clipped cap, extract a clopen set
excluding remote bottom hits, and locate a connected reverse
target family. A second complementary comparison would then
enable a strict interleaved chain of endpoint marks over a fixed
compact parameter interval; the tangent-disk margin would bound
its length. None of the required uniform folded row, clopen
isolation or full connected-lift steps is proved here. This is
a concrete continuation target, not a proof of the wider models.

These new comparisons were proposed and tested by Erdős; Euclid's
separate [gap-switch obstruction](marker-gap-switch.md) cautions
against substituting local labels for actual attachments. The
unrestricted conjecture remains open.


## 8. Folded closing-row and connected-lift repair (conditional)

The [signed closing-row reduction](wider-left-return.md) supplies
a paper proof of the uniform capped R local tiny-gap sum zero by
compact sector straightening, and the +1 actual fixed-C closing
index by a reference-row wrong-label comparison. It incorporates
the complete capped local row in the retained source, saturates
over actual components, and uses decreasing clopen neighborhoods
and a Hausdorff limit at fixed positive gap. This produces actual
connected R targets over a fixed compact incoming T test family.
The auxiliary-top argument shows these components reach the
original cap top, even when starting in an outgoing-B cluster.
Enlarged first-hit ratio rectangles give the required side
attachment orders for all such admitted clusters. Euclid reviewed
these details independently and corrected several admission and
selection issues. The argument is conditional on the widened
model's full cap, persistence and micro-deletion hypotheses, and
the final second-pass inequality still needs to be integrated.
The extended exact profile test and prior local gap-switch test
passed Python CI. No wider-model or unrestricted theorem is claimed.


## 9. Conditional branch audit

[Wider branch audit](wider-branch-audit.md) records the same-reference
group selection, folded two-leg signed transport with first-hit
rectangles, fixed-gap second complementary pass, finite left
descent, right-lower cases with or without I upper, and upper-only
case. The independently audited replacements avoid assuming a
unique exterior seed, a missing R/T diagonal anchor, or fixed
truncations across iterations. I's local charge is −1. Wider
inner cap constant 10 is needed. The full widened physical-side
marked I degree and cap/persistence/micro-deletion hypotheses
still need to be integrated; this is conditional geometry,
not a theorem for arbitrary Jordan curves.


## 10. Widened starting transfer and review

[Wider starting transfer](wider-start-transfer.md) gives the actual
original I label equivalence, −1 oriented physical base degree
and +1 marker fiber, K=10 empty cap and explicit micro-deletion
disk margins, per-clopen common collar and same-seed T height
group under the inherited model assumptions. The expanded exact
test checks original n/q equivalence and physical orientation.
Erdős and Gauss independently derived/checked the identities,
micro-deletion and cofinal selection, complementing the earlier
branch audit. This is a conditional model-specific paper route
under the inherited sector and connected-selection machinery,
not a Lean-verified or unrestricted theorem.
