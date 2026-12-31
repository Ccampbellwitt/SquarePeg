# Same protected observer and equal side still do not force contact

**Exact polygon obstruction, not a global square-free curve.**
This tests the missing implication suggested by the
[synchronized cap result](synchronized-caps.md). Two exact
right-isosceles triples with the same B, side, and the
degree-carrying reverse 180° labels can have strictly opposite
prediction signs over a connected positive band, yet their
bases differ and neither prediction reaches the curve.

Use B=(0,0), A_i=(24,7)/25, A_e=(12,5)/13, C_j=(1-i)A_j,
Q_j=-iA_j. The side is one. Put P_1=.51 C_e, P_2=.49 C_e,
T=(93,-257)/260. The polygon in positive order is
B,A_i,A_e,(0,3),(-3,0),(0,-3),(3,-3),C_i,C_e,P_1,T,P_2.
Its opposite-arc winding labels are

| Configuration | n | q | Prediction |
|---|---|---|---|
| I | (0,1,0) | (0,1,0) | interior |
| E | (0,1,0) | (-1,1,0) | exterior |

The actual open AQ mark of I on the positive C_i→B arc is
(577,-389)/980 at fraction 107/196 from A_i to Q_i.
The [exact test](../tests/test_same_observer_180.py) checks
simplicity, orientation, true labels, prediction signs and
this marker by rational arithmetic.

Replace each A_j,C_j by its short radial boundary segment
between (1−ε)V and (1+ε)V with ε=1/1000. Insert endpoints
in the displayed order, reversing the C_e segment in traversal
(for every other segment use low then high).
The new polygon is simple positive. Both predicted radial
segments for Q_i,Q_e miss the polygon, with opposite signs
constant. Every s in [999/1000,1001/1000] has the exact
I and E triples sA_j,B,sC_j, identical observer and side.
The unit-size labels persist by continuity and clear predictions.
Moreover the AQ segment of I meets the fixed notch edge T→P_2
transversely: its fraction is affine in 1/s and the edge
coordinate affine in s. Strict interior endpoint tests give
an actual connected extra-marker family over the entire band.

This rules out inferring a square from local same-B/equal-side/
marked-label data even on a compact connected band with positive
size. No claim is made that the polygon is globally square-free
or realizes the original two-ended cap continuations. Those
global order restrictions remain essential. Euclid constructed
and verified this obstruction; Lead incorporated the exact
regression.
