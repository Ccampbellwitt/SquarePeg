# C4 · From small legs to a prescribed exchange chord with ordered contacts

**Paper result under square exclusion.** Fix one positively oriented
Jordan curve Γ with no square and **any** exact exchange carrier K of
length e. All points below are on this curve except the predicted
corner A*. Use the notation of the
[carrier calculation, §§1–3](2026-12-16-c4-carrier-marks.md).
In direct similarity coordinates based at Q with unit C−Q set

    Q=0,   C=1,   B=i,   A*=1+i,   L=|CQ| in physical units,
    P(t)=1+it,   D(t)=t(1+i),   0<t<1.

## 1. Result

For every sufficiently small δ>0 there is a compact connected family
with L≥δ which reaches **both** the cut L=δ and the merger Y=X.
The positive cyclic order and conditions throughout are

    Q,C,Y,X,B,     (C,Y)∈K,     X∈P,     j(X)=1.

The merger Y=X is allowed and is the only possible coincidence.
The marks Q,C,X,B are elegant. Here j(X) is the signed elegant
intersection count of the forward suffix X to B with D, in the
convention of [the ordered calculation](2026-12-16-c4-ordered-marks.md).
At the merger, X lies on the missing edge with **(C,X)∈K**, and
L>e. For every 0<L≤e a configuration exists with strict order.

On the same family we can keep **three further actual points**
Z,W,S in that order between X and B, with

    |BZ|=|CS|=L,     |CZ|,|BS|<L,     W∈D,     |CW|=|BW|<L.

See [the lens proof](2026-12-16-c4-lens.md). In particular at
L=e there are eight distinct points in positive cyclic order
Q,C,Y,X,Z,W,S,B, and five distances CY, CS, CQ, BQ, BZ all
equal e. Only CY is required to be in K. We can also require
a single subarc Z to S crossing the open lens at each fixed parent,
with the caveat on family selection in that proof. Each of the
four-point comparisons Q,C,mark,B is elegant separately.

## 2. Continuation with an extra edge variable

Fix 0<δ≤e. In the five-parameter chamber use circular parameters
for Q,C,Y,X,B with forward order as above. Include the face Y=X
by allowing their forward gap to be zero. Put w(U)=(U−Q)/(C−Q)
in physical coordinates. Use the four real residuals

    R=(B−Q−i(C−Q), f(C,Y)),     H=Re w(X)−1,

where f vanishes exactly on K as in the carrier calculation.
Restrict to L≥δ, 0<Im w(X)<1 and elegant Q,C,X,B.
The root set is compact. In a limit, L≥δ keeps Q,C,B distinct
and |CY|=e keeps Y away from C. Hence X cannot tend to C.
The arc C to X contains Y and the complementary arc contains B,Q,
so neither can shrink to a point. X also misses B by its coordinates
and misses A* by square exclusion. A merger Y=B would force X=B
or collapse the complementary arc containing Q,C. The same
two-arc argument excludes Y=Q. The mark comparison is clopen by
[local corrections](2026-12-16-c4-elegant-slit.md#1-normalization-and-marks).
Thus only Y=X is possible. It requires e=|CX|<L, so this face
and L=δ are disjoint on the root set.

The merger face degree modulo two is odd. In fact it is the
elegant CA* degree in the carrier calculation, eliminating the
test parameter by Im w(X). Its proof applies with the elegance
restriction at every stage. The polygons for the open edge are
simple, the square face has the positive square model, and the
smooth cyclic square quotient has an odd number of **elegant**
orbits, as in [the slit proof, §3](2026-12-16-c4-elegant-slit.md#3-odd-selection-and-simultaneous-points).
The correction of the marks uses Q,C,X,B alone even at Y=X.
There is no comparison polygon with coincident vertices.

On every clopen piece of this compact root set the degree on the
merger equals the degree on L=δ modulo two. To treat the possibly
rough L face, take one additional variable u≥0 and impose
L−δ−u=0. Use the relative boundary formula in an isolator,
as in [the carrier calculation, §4](2026-12-16-c4-carrier-marks.md#4-connected-families).
The only contributing faces are the parameter gap zero and u=0,
with no common roots. On the merger face eliminate u. In particular
the full cut degree of (R,H,L−δ) is odd for every such δ.

## 3. Localizing to j(X)=1

At a root with X∈P the forward suffix X to B misses Q and A*,
and its ends miss D including its endpoints. Thus j(X) is an
integer locally constant throughout the compact root set including
Y=X. Indeed the suffix is parametrized continuously on a fixed
interval, the elegant intersections are compactly isolated and
the endpoints are excluded. Local degree invariance gives the
claim, without a choice of isotopies on a connected set.

Now take δ sufficiently small. At the cut L=δ the parent equations
(R,L−δ)=0 have compact roots in the open chamber Q,C,Y,B,
since Y=B would give e=√2 δ. We use δ<e/√2 here.
The Y to B fiber of H has endpoints off the edge for these parents.
Its mod-two degree on elegant X equals the reduction of the signed
count m of the ordered calculation. For an inelegant parent the
fiber is empty, since forgetting X preserves elegance. For an
elegant one, |CY|=e and the small leg give the exterior clipping
hypotheses of that calculation, hence m is zero or one.

In fact the same fiber degree results if we keep only j(X)=1.
To see this, use the transverse approximation of the
[ordered calculation, §3](2026-12-16-c4-ordered-marks.md#3-computing-the-ordered-degrees).
Only the fiber is perturbed, keeping Q,C,B fixed. The label j is
stable on the eligible roots during the perturbation, by the same
endpoint exclusions and local corrections. If the eligible P
hits have signs s₁,…,sₙ, let Nᵢ be their signed sum starting
at i, with Nₙ₊₁=0. Formula (1) there gives

    j(Xᵢ) = max(Nᵢ,Nᵢ₊₁),
    sᵢ [j(Xᵢ)=1] = [Nᵢ≥1] − [Nᵢ₊₁≥1].

The sum is [m≥1]=m. This selects a particular signed suffix
value even in the presence of many cancelling pairs.
The scalar H uses the opposite sign to the signed P count,
which is immaterial modulo two.

Applying the [fiber product calculation](2026-12-15-c4-marked-diagonal-arcs.md#4-two-odd-degrees-and-the-projection-to-triples)
to the compact parent cut proves that the degree on j=1 is
still odd. Specifically, the fiber restrictions extend to isolators
near the base roots, where the two fiber degrees remain equal
modulo two. Approximate the four base residuals by a regular map
with finitely many simple zeros there, freeze the fiber locally at
each and apply the product rule. Perturbation of f itself need not
preserve the carrier during this auxiliary calculation.

Since the j=1 restriction is clopen, §2 gives an odd merger degree
on this restriction as well. A compact connected component meets
both faces. Otherwise compact quasicomponents would separate the
two closed face sets by a clopen partition, leaving an odd degree
on just one face of a part. This proves §1. It also shows why
the cut at a small leg suffices. We never assume that the exterior
clipping disk or the bound on the total edge count persists at
larger legs. The selected suffix count persists.

## 4. Which components of the short chords occur

Trim a crossing to δ≤L≤e by the connected strip argument in
[the carrier calculation, §6](2026-12-16-c4-carrier-marks.md#6-a-second-genuine-mark-on-the-same-triangle)
and take the ordered lens family over it. At positive legs in this
band (C,X), (C,Z), (C,W) are in the component of length <e meeting
gap one. Likewise (W,B), (S,B) are in the component meeting gap
zero. All five inequalities are strict even at L=e. Indeed the
respective distances are less than L. At the small end Y is far,
so the arc from X through B,Q to C shrinks uniformly as δ→0,
by inverse continuity applied to C,X. The first three directed
gaps are therefore near one and the last two near zero. Whole
collars of these two ends lie in different short-chord components.
Use connectedness for each of the five pairs. For a family
trimmed instead to any upper length strictly below e, this
argument includes (C,S) at gap one and (Z,B) at gap zero.

Also |BX| and |QX| each equal e somewhere at a leg in (e/√2,e),
possibly at different configurations, by the strict bounds of the
carrier calculation. For a compact limit down to zero one can
retain all circular parameters and successive forward gaps. At
zero the triangle and the four marks X,Z,W,S collapse together,
with the Y gaps still protected as in that calculation.

**Remaining gap.** The connected family keeps the missing sign
constant as long as L>0. In particular the two equal chords out
of C at L=e do not give the opposite right vertex A*. A second
carrier membership, an opposite missing sign at this same
diagonal, or an obstruction to the small-leg end still needs proof.

## 5. Distinguishing the two end selections

On the truncated band δ≤L≤e the parent can be kept in the
CW-in mark pattern of the [six-family proof](2026-12-16-c4-six-families.md),
forgetting the two leg chambers at e. Indeed at δ the Y count
is zero modulo two if the gap CX is short and one if it is long,
by the endpoint signs of f(C,Y) on C to X. For this projection
we may first exclude a gap-zero collar of CX. The intervening Y
on K keeps the gap bounded below, and the omitted parameters
have zero Y degree. This avoids a spurious compactness assumption
at X=C when eliminating Y. For long CX the
weighted X degree on the earlier half is m by §3. This is
exactly the signed earlier diagonal count. The two half counts
are in {0,1} with sum at most one, so every other mark pattern
has zero contribution. The CW-in mark pattern has odd cut
degree. It is clopen on this band. In the truncated chamber
there is no merger Y=X, so the two leg cuts have equal localized
degree and some component connects them with this pattern.
Reflect and reverse to obtain the distinct WB-in pattern at e.
We do not impose these subcritical chamber tests on the
continuation at L>e to a merger.
