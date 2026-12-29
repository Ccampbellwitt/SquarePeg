# Successive bracketing forces two common marks at positive size

## Statement and scope

[Lean theorem](../SquarePeg/NestedDescent.lean) · [One step](../SquarePeg/NestedEntry.lean) · [Earlier transport](2026-12-20-c4-transport.md) · [Roadmap](../docs/proof-roadmap.md)

**Verified conditional implication.** On one curve with the chart data below, an infinite succession of the specified bracketing families forces a square. More precisely, the closures of the two sets of acute mark pairs intersect away from collapse. The existence of this succession on a hypothetical square-free Jordan curve remains open.

Use the same period-one traversal $γ$ throughout, with `ChartData γ` for the turn estimates and `Calibrated a` for the sector readings. Write $h$ for the first acute mark, $x$ for the right vertex and $y$ for the second acute mark. Both $x,y$ lie in $(h,h+1)$. With $A=γ(h), X=γ(x), Y=γ(y)$, the two types satisfy

$$
F: Y=X+i(X-A), \qquad E: Y=X-i(X-A).
$$

The missing corner is $A+Y-X$. A [protected family](../SquarePeg/TransportCover.lean) is compact and connected, consists of genuine triangles of one type, has a positive leg floor and fixed order of $x,y$, and has one strict missing sign. Its floor may depend on the family. Opposite signs alone give no transfer between two families. The argument uses complementary types F and E and works even if the missing signs agree.

For a [step](../SquarePeg/NestedChain.lean) from $K$ to $L$, the types are complementary. There is a real cut $d$ and a choice $e=±1$ such that

1. $e(h-d)≥0$ on both families.
2. At $h=d$ one reading of $K$ lies strictly between two readings of $L$.

This is the precise ordering condition used here. A bend angle by itself is insufficient. In a chain $K_0,K_1,\ldots$ the very same $K_{n+1}$ serves as the outer family of one step and the inner family of the next. The cut and side may change. All projections use compatible real lifts.

Take $P_F,P_E$ to be the unions of the respective families. Let $S_j$ be the set of pairs $(h,g)$ of children in $P_j$, with $g=y-h$. The theorem `common_of_layers` gives $b<c$ with $[b,c]$ the full first-mark projection of $K_1$ and

$$
(t,g)\in \overline{S_F}\cap \overline{S_E},\qquad b≤t≤c,\quad 0<g<1.
$$

The two limit marks $t,t+g$ are distinct modulo one. For $A=γ(t)$ and $Y=γ(t+g)$ the two right vertices are
$A+(1-i)(Y-A)/2$ and $A+(1+i)(Y-A)/2$. Closedness of the image gives both vertices on the curve. This is [CommonMarks.square](../SquarePeg/NestedGap.lean). The match can occur in the closures, so no finite pair of strict-sign children is asserted to have identical endpoints.

## Why the chain forces the match

**One step.** In the plane with coordinates $(e(h-d),y)$ the two projections are disjoint. At a common pair the missing F corner would be the actual E right vertex, contradicting its strict sign. Bracketing on the bounding line therefore gives a shield. [Families.layer](../SquarePeg/NestedEntry.lean) converts the existing conditional selection to one step in one of the two orders. The [original hypotheses](2026-12-20-c4-nesting.md) and possible short-return barrier still matter.

**First bound.** Follow a ray of slope $e$ toward larger first coordinate. Both marks advance by the same signed amount, so $g$ stays fixed. For fixed $0<g<1$ and bounded $h$ the two closed contact sets are compact. Without a square their separation is some $η>0$. If $e$ stays fixed and all anchors stay in $[b,c]$, a chain starting at that gap has at most $(c-b)/η$ steps. See [same_gap](../SquarePeg/NestedGap.lean) and [layer_bound](../SquarePeg/NestedChain.lean). In particular the first outer family has a wall point and a point strictly off the wall. Its first marks span a nontrivial compact interval.

**Changing directions.** Switch to the vertical downward ray. This keeps $h$ fixed and decreases $g$. The key [restricted projection](../SquarePeg/NestedDrop.lean) works over *any* compact connected subset of the current family. First construct the signed separating function and its near and far signs on the **whole** family. The far sign persists by turning the horizontal ray down at a sufficiently large radius. Only then restrict to the retained subset and apply the connected zero-set projection theorem. The resulting compact connected subset of the next family has exactly the same first-mark range. Every one of its points has a predecessor with larger gap. A restriction of the original set need not contain a wall witness.

**Uniform decrease.** Start at $K_1$ and bound its gaps above by $M<1$ using compactness. Suppose there are no common limit marks with first mark in $[b,c]$ and gap in $(0,1)$. For each $δ>0$, two opposite types at the same $h$ and with both gaps in $[δ,M]$ have gap difference at least $η(δ)>0$ by compact separation of the two closures. A point still at gap at least $δ$ after $n$ drops has an ancestry of $n$ such drops. Its gap plus $nη(δ)$ is at most $M$. Thus after finitely many steps **all** gaps in the retained connected family are below $δ$, still spanning $[b,c]$. No compatible infinite choice of individual predecessors is needed.

**Why uniform collapse is impossible.** The [triangle identities](../SquarePeg/NestedDot.lean) and uniform continuity put the right vertex close to the first mark in physical distance. Inverse continuity on the circle puts its lift near $h$ or $h+1$. Connectedness fixes this choice. In the second case subtract one from $x$. The three possible orders are $h<x<y$, $h<y<x$ and $x-1<h<y$. In each order the middle parameter sweeps a fixed smaller interval when the gaps are small. Each triangle angle is nonobtuse, so the lifted turn at the middle mark has absolute value at least a quarter turn. Its sign is constant on the connected family. A positive sign is excluded at a sufficiently small triple centered on an interior disk contact, and a negative one at an exterior disk contact. Both contact types are dense. Choose one of each in the smaller interval before shrinking. This proves [short_sweep](../SquarePeg/NestedTurn.lean) and [small_excluded](../SquarePeg/NestedSmall.lean).

Combining these arguments gives [finite_layers, common_of_layers and square_of_layers](../SquarePeg/NestedDescent.lean). The finite bound fixes the containing contact sets, initial base interval and upper gap bound. The infinite version needs no prescribed interval or uniform scale.

## Why separate bent arcs are insufficient

**Paper counterexample to the weaker local inference.** On $x≥0$ join the origin and the following points in increasing abscissa by straight segments between consecutive nonzero marks, taking the continuous extension at zero. For all integers $k$ use

$$
 (4^k,0),\qquad (2·4^k,(-1)^{k+1}2·4^k).
$$

Write $f$ for this graph. We have $|f(x)|≤x$, slope magnitude at most two and exact similarity under scaling by $1/16$. The graph contains no square. Indeed vertical ties are impossible. The sorted abscissas of a square would be $x,x+p,x+q,x+p+q$ for $0<p<q$. After a vertical reflection if needed, the successive height increments are $q,-(p+q),q$. Let $r$ be the abscissa at the end of the last increasing run met in positive length by the first rising chord. This run ends at a peak of height $r$. The previous trough has height $-r/4$, and the next increasing run starts at $4r$. These ratios hold after reflection as well. Thus $x<r$, $f(x)≥-r/4$ and $f(x+p)≤r$, where $f$ denotes the graph after the chosen reflection. This gives $q≤5r/4$. The final rising chord must meet a later increasing run, since reusing the same run would put the intervening fall inside it. But $x+p+q<r+2q≤7r/2<4r$, a contradiction. Using the end of the first chord in place of the end of the run would be unjustified.

Return to the original unreflected graph. Take $Y=(t,v)$ with $v=f(t)$ and $0<t<1/8$. Put

$$
 s=-(3t+v)/4,\quad w=(v-3t)/4,\quad A_+=(1+s,-s),\quad A_-=(4+w,w).
$$

The two anchors are on the graph. With complex coordinates, $X_±=A_±+(Y-A_±)/(1±i)$ gives

$$
 X_+=(1/2+(v-t)/4,1/2+(v-t)/2),\quad
 X_-=(2-(t+v)/4,-2+(t+v)/2).
$$

These are on the rising segment ending at $1/2$ and the falling segment ending at $2$, respectively. At $t=0$ the two missing points $A_±+Y-X_±$ are $(1/2,-1/2)$ and $(2,2)$, strictly below and above the graph. The signs persist by continuity on a sufficiently short closed interval of positive $t$. Scale this entire matching repeatedly by $1/16$. The two families have genuine triples, a common moving acute mark, strictly ordered distinct other marks and opposite local sides. All shrink together.

This is an arc example. It does not realize the global Jordan hypotheses, the two directed orders of the original wall construction, or successive bracketing. The intervals of first marks change scale. It shows why repeating isolated opposite-sign matches on successively smaller bends does not establish the chain.

## Handoff and review

**Verification.** The full library built with Lean 4.20.0. All eight new modules passed independent replay with `lean4checker`. The 18 public theorems in these modules depend only on `propext`, `Classical.choice` and `Quot.sound`. The piecewise linear example above was checked on paper.

**Next problem.** Starting from an outer family selected at one cut, find a cut supporting that same family and a connected complementary family that brackets one of its wall readings, or use the failure of all such continuations to force a fourth contact. The cut may change side. An independent application of the old selection at the next bend may lose the entire previous first-mark interval. The alternative short-return barrier and general extraction remain open.

The lead integrated the proofs and formalized the gap, separation, chain and limiting arguments. Euclid proposed the fixed-gap move and Turn checked its two orientations. Degree examined the obstacle to transferring a shield. Gauss tested phase winding without transverse intersection. Ramanujan supplied the local graph and Erdős checked it and corrected the increasing-run estimate at final review. Connector formalized the restricted projection. Cusp and Scale developed the turn obstruction and the lifted orders. Euclid and Erdős checked the changing-direction descent independently, including the need to shift a right mark by one period. The team concentrated on the direct proof once the vertical transfer became available. These checks cover the arguments. They do not constitute a separate source review of every declaration.
