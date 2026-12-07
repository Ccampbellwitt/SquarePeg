# One-cap graph localization and escape-orbit recurrence (audit)

## Scope

This note records the audited pocket transport deductions following PR169–172.
The Lean module checks scalar implications only. Jordan separation, area
preservation and the integrated-winding bridge are paper-level. No proof of
the unrestricted conjecture is asserted. Earlier speculative curvature and
higher-order offset expansions are not certified by this change.

## 1. Two genuine small-slope graphs meeting at a tip

Let f<g on [0,L), f(L)=g(L), both k-Lipschitz, 0<=k<=1/4.
Let H=g-f, w=H(0)>0. Extend constantly left of 0 and by their common
endpoint right of L. Use the completion map of the graph-flux audit
(PR169); it fixes the lower graph, and sends the upper graph to a graph.
For a starting upper contact with abscissa x and image abscissa t=x+h,
h>0, the two lower contacts a<b satisfy
a>=x-kh, b<=x+(1+k)h, and
(1-k²)h<=H(x). These bounds also hold for the extensions.

Since H(x)<=2k(L-x) for 0<=x<L, b<L follows from
(1-k)(1+k)h<=2k(L-x) and 3k<1. The displacement from x<0
cannot reach t>=2w: there H=w and h<=w/(1-k²)<2w.
For x>=0, H(x)<=w+2kx gives
(1+2k-k²)h<=w+2kt. For t>=2w, this implies
a>=t-(1+k)h>0. If t<L then x<L. Therefore any upper graph
intersection on [2w,L) yields four genuine contacts.

The flux F(t) is continuous, differentiable with derivative
g(t)-g_tilde(t), and satisfies
8 H(t)^2/25 <= F(t) <= 8 H(t)^2/7.
F(L)=0: points in the strip starting with x>=0 have h<=2k(L-x)/(1-k²)
and cannot cross L; if L>2w, the extension x<0 cannot reach L either.
For L<=2w the direct width estimate suffices. If no square,
F' has no zero on (2w,L), hence F decreases there (F>0).
H(2w)<=2w, so 7 H(t)^2<=100w². Before 2w use H<=2w.
Thus max H<=10w/sqrt(7), and area <=10 D w/sqrt(7), D the
pocket diameter. All four contacts are genuine. The same bound sums
over such pockets with disjoint cap intervals.

## 2. Straight base; arbitrary upper Jordan arc

Let Omega be the bounded Jordan domain with boundary consisting of
the base [0,L] x {0}, the entrance [0,w] on x=0, and a simple genuine
arc C joining (0,w) to (L,0), otherwise above y=0, in 0<=x<=L.
The base is genuine. T(x,y)=(x+y,y) preserves area.
An intersection T(C) with C at positive height supplies a square with
two base contacts, both within [0,L]. Assume square-freeness.
The positive-height transported arc misses all of boundary Omega:
it misses C by assumption, the base by height, and the entrance by
positive x displacement. It is connected and has an exterior point:
take the rightmost point of C at any positive height attained by Omega.
Its image is farther right than every point of Omega at that height.
Hence T(C) does not enter Omega.

Set G=T(entrance)={(y,y):0<=y<=w}. Then
boundary(T Omega) intersect Omega is contained in G.
For L<=w the area bound A<=Dw is immediate. Otherwise take a point
inside both domains sufficiently near an interior base point with x>w.
Every path in Omega with x>w starting near this base belongs to T Omega.
Inverse shear therefore transports the entire path back into Omega.

For a vertically visible interval from the base to height y at x>w,
inverse transport first gives y<=x (by approaching the upper endpoint).
If x>2w and the visible height exceeds 2w, choose an integer m>=2 with
w<x/m<2w and choose y slightly larger than x/m, still below 2w, so
x-(m-1)y>w and x-my<0. The first m-1 inverse images of the
vertical path lie entirely in x>w; apply the path rule once more to
obtain an impossible negative x. Thus the visible height is <=2w
for x>w. The visible area is <=3Dw, without any graph regularity.
When C is a continuous graph, the entire domain is visible.
At every height y>w each horizontal section interval has length <y:
if its left endpoint translated by y is inside the interval or at
its right endpoint, T(C) enters Omega or intersects C.
These statements do not bound the area of invisible lobes by themselves.

## 3. Escape crosscuts and exact orbit decomposition

Let E=Omega minus T Omega. The components of G intersect Omega
are disjoint open subsegments g_j with endpoints on C, except the
initial one ending at the origin. (The other endpoint of G is on
T(C) and is not in Omega.) Each is a proper crosscut. Let P_j be
the Jordan subdomain cut off from the chosen base-side reference
point. For a noninitial crosscut its other boundary is the subarc
of C avoiding the base and entrance: the base and entrance form
a connected boundary path disjoint from the crosscut endpoints and
the reference can be chosen near the base with x>w, on that side
of every crosscut. More explicitly, the crosscut cannot reach a
base collar at x>w, and the lower segment connects to the entrance.
For the initial crosscut the cut-off side may include the entrance
in its boundary; keep that full entrance as part of the cap.
The sum of the lengths of the (possibly polygonal initial) caps
is <=(1+sqrt(2))w. All ordinary caps are contained in [0,w]^2.
The union of the P_j covers E away from G: join any escape point
to the reference by a polygonal path in Omega transverse to G.
Membership in T Omega changes; at least one crosscut separates
the endpoints, by the Jordan crosscut theorem and the parity of
the finitely many crossings. G is null.

For e in E define E_n={e in E:T^j e in Omega, 0<=j<=n}.
The sets T^n(E_n) are pairwise disjoint and partition Omega exactly:
every inverse orbit exits the bounded slab, and the first backward
exit determines a unique e and n. Indeed, overlapping two such
images would imply that the later starting point has a predecessor
inside Omega, contrary to membership in E. T preserves height and
area. At e=(x,y) the number of admissible n is at most
1+floor((L-x)/y), hence <=1+L/y. Consequently
 integral_Omega y dA <= integral_E (L+y) dA
 <= 2D sum_j area(P_j).
The bottom-rectangle comparison gives integral_Omega y dA>=A²/(2L).
Therefore A²<=4D² sum_j area(P_j).
In particular a quadratic cap-area bound for all children gives
A<=2 sqrt(K)(1+sqrt(2))Dw. That quadratic bound is not established.

More locally, for h>0, the disjoint orbit decomposition gives
 |Omega intersect {y>=h}| <= (1+L/h) |E intersect {y>=h}|.
Only children of diameter at least h-w can contribute, because
each has a boundary cap contained in [0,w]^2.
The height supremum of Omega equals the height supremum of E,
not merely a bound on their areas. For any y>w attained in Omega,
the backward exit has the same height and lies off G, hence belongs
to a child subpocket at that height.

## 4. NEW: diagonal-cap cone obstruction and height transfer

Write unnormalized diagonal coordinates u=y-x, v=x+y.
For every point of Omega, v>=|u| and v>=y. Every cap point has
v<=2w. Suppose each extracted child, including the exceptional
initial child if present, obeys
 v <= 2w + k |u|, 0<=k<=1/4.
Then v<=2w+kv implies y<=v<=2w/(1-k)<=8w/3.
By height transfer, Omega has height at most 8w/3 and
 A<=8Dw/3.
This cone hypothesis is automatically satisfied by ordinary child
pockets which are two k-Lipschitz graphs over the normal direction
to their diagonal cap, in either direction: in orthonormal
coordinates each graph starts on the cap and deviates from its
starting cap-parallel coordinate by at most k times the normal
coordinate. The exceptional initial cap requires its own cone
hypothesis. No claim that every child has this geometry is made.

More generally, let R_j=sup_{P_j}(x+y-2w)_+. The height transfer
implies sup_Omega y<=2w+sup_j R_j. In particular if A/L>2w, for
any h with 2w<h<A/L some child has genuine boundary points with
x+y>=h: an interior point with y>h exists, a backward exit of
the same height lies in a child, and a maximum of the linear
function x+y on the child closure is on its boundary and cannot
be on its cap. Thus a fat pocket with a tiny cap must produce a
genuine subarc with a cap-parallel excursion comparable to its
diameter. If A>=alpha D² and w/D->0, the excursion is at least
alpha D/2 for sufficiently small w/D. This rules out all uniformly
small-slope normal-to-cap child geometries in that regime.

## 5. Remaining bridge

The extracted child pockets need not retain a straight base. Neither
a quadratic child area bound nor the diagonal cone condition follows
from Jordan nesting alone. The new result localizes the obstruction
to cap-parallel excursions of genuine arcs. It does not rule out such
excursions, derive straight bases from arbitrary Jordan curves, or
prove the unrestricted square peg conjecture. Summation of any linear
D times cap bound over the original disjoint-gap forest would use the
integrated-winding bridge in PR165, with its own paper-level hypotheses.
