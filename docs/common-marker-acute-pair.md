# A common diagonal mark and acute vertex do not force contact

**Exact rational local obstruction.** The polygon below
is not claimed globally square-free and does not realize the
original two-ended cap continuations.

Normalize the common marker $M=X=Y=0$ and common acute
vertex B=1. Write $M=A+\lambda(Q-A)$, where $0<\lambda<1$
for the interior mark X and $\lambda>1$ for the exterior
beyond-Q mark Y. If $D=B-A$, the right triangle equation
implies

$$
D=\frac{1}{1-\lambda-i\lambda},\quad
A=1-D,\quad C=1+(i-1)D,\quad Q=1+iD.
$$

The inverse of the line $1-\lambda-i\lambda$ is the circle
centered $(1+i)/2$ of radius $1/\sqrt2$ (with the origin
excluded for finite λ). Therefore A traces the circle
centered $(1-i)/2$ of radius $1/\sqrt2$, C traces the
unit circle centered M, and Q traces the circle centered
$(1+i)/2$ of radius $1/\sqrt2$. A true $\lambda=1$ mark
would give $A=1-i$, $C=-i$, and $Q=M=0$. It would be
a positive-size square. But two distinct marks on the
same fixed-pair fiber, one with $\lambda<1$ and one
with $\lambda>1$, do not force the intermediate points
of the circle traces onto the curve.

Choose $\lambda_I=9/10$, $\lambda_E=11/10$. Then

| | A | C | Q |
|---|---|---|---|
| I | (36,-45)/41 | (-9,-40)/41 | (-4,5)/41 |
| E | (66,-55)/61 | (11,-60)/61 | (6,-5)/61 |

Use the polygon in positive order

$$B,A_I,A_E,(3,3),(-3,3),(-3,-3),C_I,C_E,M.$$

The exact rational test establishes simplicity and orientation
with strict side clearances for both predictions. Its refined
labels are:

| Configuration | n | q | Prediction |
|---|---|---|---|
| I | (0,1,0) | (0,1,0) | inside |
| E | (0,1,0) | (-1,1,0) | outside |

Both have the genuine common marker M on the short
positive C-to-B arc, at their stated fractions (the E
mark beyond Q). Both have winding one of the complementary
positive B-to-C arc closed by CB about M. In particular
the exterior true-observer turn at M exceeds 270 degrees.
Neither of the two other lambda=1 candidate corners
$(1,-1),(0,-1)$ belongs to the polygon.

This obstruction persists over an exact connected positive
band. Set epsilon=1/1000, and for any point V write
$V_-=(1-\epsilon)V$, $V_+=(1+\epsilon)V$. Replace the
polygon by

$$
B_+,\, (A_I)_-,(A_I)_+,\,(A_E)_-,(A_E)_+,\,
(3,3),(-3,3),(-3,-3),\,
(C_I)_-,(C_I)_+,\,(C_E)_+,(C_E)_-,\, M.
$$

The rational test verifies simplicity and positive orientation,
with each complete predicted segment from $Q_-$ to $Q_+$
disjoint from the boundary. Both analogous segments traced
by the other lambda=1 corners are also disjoint. For every
$t\in[1-\epsilon,1+\epsilon]$ use the triangles
$(tA_I,tB,tC_I)$ and $(tA_E,tB,tC_E)$. All these points are
on their indicated boundary segments, including tB on
M-to-$B_+$. The common marker M remains on the boundary
and has exactly the same two fractions by similarity.
Predictions have opposite signs throughout. The chord
and true-observer winding labels are constant by continuity:
the relevant nonincidence conditions at true observers
follow by similarity, and Q is clear of the entire polygon.
Thus the marks, same acute vertex, and all labels coexist
on a connected band of positive sizes.

The side for a fixed physical pair of distance L is

$$s(\lambda)=\frac{L}{\sqrt{(1-\lambda)^2+\lambda^2}}.$$

Therefore $s_I>L>s_E$ at any such common pair. This
strict size ordering is not fourth contact.

A useful quantitative consequence under global square exclusion
is the following. On the compact set of boundary pairs
$(M,B)$ of distance at least rho>0, the continuous
function

$$
f(M,B)=\max\{\operatorname{dist}(A_1,\gamma),
                 \operatorname{dist}(C_1,\gamma)\}
$$

has strictly positive minimum, where $A_1,C_1$ are
the two lambda=1 candidate vertices under the similarity
taking (0,1) to (M,B). A zero would be a genuine
positive-size square. The derivative norms of the normalized
A and C traces are bounded by $2\sqrt2$ and 4, respectively,
from the formula for D and $|1-\lambda-i\lambda|^2\ge1/2$.
Writing Dmax for the curve diameter, every genuine candidate
therefore satisfies

$$|\lambda-1|\ge\frac{\min f}{4D_{\max}}>0.$$

In particular the size ratio for a shared interior/exterior
marker-acute pair is uniformly bounded above one on every
compact positive pair-distance band. This can turn a
*separately established* directed cycle of such incidences
into a contradiction, but no such cycle has been forced.

The polygon shows why same-pair projection coincidences
and the actual wide-observer labels alone cannot bridge the
two lambda components. A connected family **within a fixed
pair fiber** spanning them would force the square, but the
full cap continuations and their synchronized product do not
assert such fiber connectivity. Both exact polygon tests were
run locally; this is not a global square-free counterexample
or a Lean proof.
