# The original marked degree at the 216° tip

December 30, 2026

**Paper result under the model hypotheses.** Assume the limiting 216° tip of
[the side construction](side-passage.md), its cap separation in §1, and the
[model and persistent cluster conclusions](double-projection.md) in §§2 and 4.
For sufficiently small initial side $d>0$, the same pair of gap windows works
for every truncation $0<e<d$. On **every clopen subset** $V$ of the original
marked space $K_e$, the original initial Brouwer degree satisfies
$$
 D_{d,e}(V)=w_e(V)=\sum_j w_{j,e}(V).
$$
Here $w_e$ is one [Jordan carrier weight](../SquarePeg/JordanCarrier.lean)
for the union of the retained clusters, and $w_{j,e}$ uses just cluster $j$.
Thus even if the positive pieces depend on the neighborhood, the comparison
holds on those very pieces. The equality of Brouwer degree with the weight is
a paper argument. The Lean modules give the local index formulas under their
stated hypotheses.

## 1. Which degree is being compared

Use positive period-one parameters on the Jordan boundary $\gamma$. For
$B=\gamma(b)$ and $C=\gamma(c)$ set
$$
 A=\tfrac12((1-i)B+(1+i)C),\qquad Q=B+C-A,\qquad
 s=|A-C|=|B-C|/\sqrt2 .
$$
Let $X$ move along the positive arc $BC$ with parameter $t$ increasing from
0 to 1. Where $b<c<b+1$, its lifted parameter is $x=b+t(c-b)$. The original
map in the oriented variables $(b,c,t)$ is
$$
 J_d=(F,s-d,H),\qquad H=\det(Q-A,X-A),
$$
where $F$ is the signed distance of $A$ to the curve, positive inside.
This is exactly [windingRho](../SquarePeg/RhoAlphaConstruction.lean) for a
positively calibrated curve. The first two equations are independent of $t$.

Use all the original [side labels](side-passage.md), including the order,
the windings, interior $Q$, $X\in(A,Q)$ and $W_X=180^\circ$. As there,
$K_e$ takes the closure with $s\ge e$ and either $s\ge d$ or $|A-P|\ge5s$.
Write $I_d$ for its capped initial slice $s=d$, $|A-P|<5d$. The degree
$D_{d,e}(V)$ isolates exactly $V\cap I_d$ among the zeros of $J_d$.
Other zeros at $s=d$ need not enter it. Degree of the empty selection is zero.

The sign of $H$ can be checked by taking $A=0,B=s,C=is$. Then
$H(B)=-s^2$ and $H(C)=s^2$. More locally,
$$
 H=-|Q-X|\,|A-X|\sin W_X,\qquad
 W_X=\Theta_X(A)-\Theta_X(Q).
$$
This gives the sign of $W_X-180^\circ$ near the selected roots, with the
sine evaluated in the corresponding angle units. The
[marked seed calculation](angle-seed.md) uses this same convention.
The signed degree on a clopen part of a fiber can be negative or zero.

## 2. Removing seed classes that cannot reach a fixed upper side

Take a small fixed upper side $\beta$ within the cap margins. For
$d\le s\le\beta$, use the capped selected roots of $F=H=0$.
They are clopen in the full zero set in this closed slab. Indeed the cap
wall is empty at the selected limits, $Q$ stays interior there, and the
remaining label tests are locally constant on the eligible solutions.
The open segment test cannot change through $X=A$ by cyclic order or
through $X=Q$ by interiority. The determinant excludes $t=0,1$.

Here are the precise geometric inputs used from the earlier work.

* In the cap all three boundary vertices lie in one small parameter chart
  about $P$, with parameter $r$ at $P$. The nonzero normalized radii have
  a common lower bound after reducing $\beta$. In particular
  $\alpha s\le |C-P|\le 6s$ for a fixed $\alpha>0$. The upper bound follows
  from $|A-P|<5s$. The lower bound uses the lost-mark exclusions of
  [the side construction, §1](side-passage.md) and compactness after
  normalizing to side one.
* Normalization by the model similarities places the triples in disjoint
  neighborhoods of finitely many exact triples. Partition by these
  neighborhoods, arm choices and the real order of the three parameters
  $a,b,c$ about $P$. Each class is clopen. Distinct marks cannot pass one
  another, and the radius bounds keep each mark off $P$.
* A class with connected subsets meeting a sequence of sides tending to
  zero and the fixed side $\beta$ has the exact model order and winding
  labels, by [persistence, §4](double-projection.md). The
  [model checks](../tests/test_double_projection.py) give $b<c<a$ and
  $b,c<r$ for each such carrier. The persistence input applies to the
  projection of a connected set of marked solutions, retaining the base
  labels. It does not require $X$ to be unique.

Retain the carrier clusters with these orders and arm choices. For all
sufficiently small $d$ no component in a discarded class in the slab meets
both faces. Otherwise a sequence $d\downarrow0$ and a fixed discarded class
would contradict the last input. This argument is independent of $e$ and $V$.

A discarded class may still have roots on the initial slice. To compute
their contribution, cover its bottom face by a clopen subset $T$ of that
class missing the top face. Such a subset exists because in a compact
metric space each component is the intersection of its clopen
neighborhoods. Separate each bottom point's component from the compact
top and take a finite union over the compact bottom. The inclusion of the
selected slab into $K_e$ is continuous. Hence $T\cap V$ is clopen in the
full slab zero set. Isolate it by an ambient open neighborhood $O$ whose
closure misses the complementary slab zeros and whose boundary misses
all slab zeros. The selected compact set is in one chart for $(b,c,t)$,
even if the positive arc from $B$ to $C$ wraps around the distant curve.
The chart can use fractional arc parameter $t$ in either order.

For each $d\le\tau\le\beta$, every zero of $(F,s-\tau,H)$ belongs to
the slab. Homotopy invariance on $O$ therefore gives
$$
 \deg(J_d,O,0)=\deg(J_\beta,O,0)=0 .
$$
There is no need to extend $V$ below the initial face. This removes each
discarded contribution separately on **every** clopen $V$, without assuming
that the discarded roots are isolated or that $V$ avoids contacts elsewhere.

## 3. A common collar for the retained classes

Use $c\in[l,r]$ as horizontal coordinate in both
[Jordan windows](../SquarePeg/JordanRows.lean). Denote the two forward
gaps by $h_D=c-b$ and $h_S=a-c$ on the retained classes. Choose upper
gaps $H_D,H_S<1$ positive and sufficiently small that either
$0\le h_D\le H_D$ or $0\le h_S\le H_S$ forces $s<\beta$ in its own
projection. This follows from uniform continuity using respectively
$|\gamma(c)-\gamma(c-h_D)|/\sqrt2$ and $|\gamma(c+h_S)-\gamma(c)|$.

Choose $l<r$ sufficiently close to $r$. For any retained capped configuration
with $0<s\le\beta$ and $l\le c\le r$, the bound $s\le |C-P|/\alpha$ makes $s$
uniformly small as $l\uparrow r$. Both gaps tend uniformly to zero by
inverse continuity in the chart and $b<c<a$. Thus both are strictly below
their upper gaps. The point $c=r$ is excluded by $|C-P|\ge\alpha s$.

At $c=l$ the side is at least $|\gamma(l)-P|/6>0$. Choose positive
lower gaps $\delta_D<H_D$, $\delta_S<H_S$ so small that either gap at
or below its lower value forces the side strictly below this bound.
Now the inner rectangle $0\le h_D\le\delta_D$ has no selected left
or right wall hits. The outer rectangles
$\delta_D\le h_D\le H_D$ and $\delta_S\le h_S\le H_S$ have no selected
upper-gap or right wall hits. At every selected left hit **both** gaps
are strictly inside their respective intervals. These are precisely
the two directions of the clearance condition in
[JordanRows.Collar.ClearFor](../SquarePeg/JordanRows.lean).

Finally take $d$ below the positive minimum side on each closed outer
rectangle, including the common diagonal rim. These minima are positive
by injectivity and compactness. Reduce $d$ so every retained capped hit
at side $d$ has $l<c<r$ and $0<h_D<\delta_D$. This follows uniformly
from the cap and the retained order. All choices work for every smaller
$d>0$ under the threshold in §2.

On either chart choose the same predicate $E(B,c,t)$ specifying the
original selected capped solutions in the retained classes. The inner
base already requires $s\ge d$. Both outer rectangles have $s>d$.
The diagonal and side keys identify the same physical triple when they
overlap. Recover $B=A+i(A-C)$ on the side chart. The calibrated forward
gap in [JordanRows](../SquarePeg/JordanRows.lean) recovers the identical
arc and marker $t$. Consequently the inner and outer selections are
continuous preimages of the clopen slab selection. The same holds
after intersecting with any clopen $V\subset K_e$.

For the carrier tag use the original triple $(B,\gamma(c),t)$ in $K_e$
on selected roots and one fixed point of $K_e$ on other roots. This
is continuous on each root space by clopenness. Identifying boundary
parameters with their points is a homeomorphism. Thus the carrier is the
original truncation with all its components. In particular no components
are joined by passing to the space of unmarked triangles. These data
satisfy [JordanCarrier.Data](../SquarePeg/JordanCarrier.lean). Restricting
$E$ to any one retained class gives the same construction.

## 4. Orientation and the joint Brouwer calculation

On the [inner rectangle](../SquarePeg/JordanSide.lean) use
$u,v\in[0,1]$, $L=r-l$, $c=l+Lu$ and $b=c-\delta_Dv$. Then
$$
 \det\frac{\partial(b,c,t)}{\partial(u,v,t)}=L\delta_D>0,\qquad
 \det\frac{\partial(b,c,x)}{\partial(u,v,t)}=L\delta_D^2v>0
 \quad(v>0).
$$
The collapsed bottom has $s=0<d$. The residual order is $(F,s-d,H)$
throughout. The cycle $(u,v,t)\mapsto(t,u,v)$ in
[JointForm](../SquarePeg/JointForm.lean) is also positive. There is
no minus sign in the comparison.

Fix the clopen restriction and put $R=(f,g)=(F,s-d)$ on the base
square. Use $H$ on the full cube by the determinant formula. Let $b_0$
be any continuous [joint selector](../SquarePeg/JointBoundary.lean)
positive on the chosen joint zeros and negative on all the others.
Such a selector exists by compact disjointness. The open set
$U=\{b_0>0\}\cap(0,1)^3$ isolates the chosen zeros. Its boundary has
no joint zeros by the signs, the walls, the rim, the bottom and the
endpoint tests.

### Straightening the marker without perturbing the base

Combine the last residual and its selector into one complex path
$$
 Z(z,t)=H(z,t)+i b_0(z,t).
$$
It never vanishes for $z\in R^{-1}(0)$, and its endpoint real parts
are $-d^2,d^2$. By compactness there is a relative open neighborhood
$N$ of $R^{-1}(0)$ in the base square on which every path is nonvanishing
and the two endpoint signs persist. Lift its argument continuously from
$\theta(z,0)\in(-3\pi/2,-\pi/2)$. This works on all of $N$ by the
homotopy lifting property of the circle covering. The starting lift is
already specified by the negative real part, so no simple connectivity
of $N$ is required.

Use the branch $\mathcal B$ of
[PhysicalWinding](../SquarePeg/PhysicalWinding.lean), equal to
$\arg(-Z)-\pi$ for nonpositive real part and $\arg Z$ for positive
real part. The integer
$$
 k(z)=\frac{\mathcal B(Z(z,1))-\theta(z,1)}{2\pi}
$$
is continuous on $N$. On $R^{-1}(0)$ it equals the
[marked mass](../SquarePeg/DiagonalFibers.lean). Indeed take the scalar
potential with jump one at selected zeros of $H(z,\cdot)$ and zero at
all other zeros. The selector makes this jump exactly the indicator
of $\operatorname{Im}Z>0$ at zeros of $\operatorname{Re} Z$. The
[edge change formula](../SquarePeg/PhysicalWinding.lean) gives
$$
 \theta(z,1)-\theta(z,0)
 =\mathcal B(Z(z,1))-\mathcal B(Z(z,0))-2\pi\,\mathrm{mass}(z).
$$
Our starting branch makes the initial terms equal. The scalar mass
is also the ordinary one-dimensional degree on the selected part.
Enclose the compact selected zeros in finitely many disjoint intervals
with gate positive and endpoints clear, away from the rejected zeros.
On each interval the potential index and the ordinary degree both give
the final positive-sign indicator minus the initial one. On the
intervening intervals the prescribed jump vanishes. Additivity proves
the assertion even for whole intervals of zeros.

The compact base zero set has finitely many $k$ values. For each such
integer set $Z_k=\{R=0,\ k(z)=k\}$. These compact sets are disjoint.
When $k\ne0$, use the [layer gate](../SquarePeg/PhysicalWinding.lean)
$b_k$ equal to $+1$ on the marked label $L_V=k$ and $-1$ on the other
points of $f=0,\ g\ge0$. Then
$$
 R_k=(f,\min(g,b_k))
$$
has precisely $Z_k$ as its zero set and equals $R$ near $Z_k$. Choose
disjoint relative open isolators $O_k$ of all the layers, with closures
in $N$ where $k(z)=k$. For nonzero layers keep their closures inside both the
base interior and a neighborhood on which $R_k=R$. This is possible since a base boundary zero cannot have
any selected marker. The zero layer may meet the boundary.

On each isolator deform $Z$ to the unit path with angle
$$
 \theta_k^*(t)=-\pi+(\pi-2\pi k)t
$$
by straight interpolation of the two angles and of the modulus to one.
At each time use the real part as the last residual and positivity of
the imaginary part as selector. Keep the base map $R$ fixed. The endpoint
real parts retain their signs, since the lifted endpoints remain in their
respective open half-turn intervals. At a base boundary zero the original
path avoids the entire positive imaginary ray. Its starting lift then
stays in $(-3\pi/2,\pi/2)$ along the whole fiber, forcing $k=0$.
The interpolated lift stays in that same interval there. Thus the moving
selector creates no selected joint zeros on the base boundary.

For precision, the selected homotopy zeros in each closed product
$\overline O_k\times[0,1]$ times the time interval form a compact clopen
part of all homotopy zeros. This follows from nonvanishing of the complex
path and the strict sign of its imaginary part at real-part zeros.
They avoid the product boundary, including the sides of the isolator.
At any fixed time choose an open isolator of the selected slice with
closure disjoint from rejected zeros. By compactness of both parts it
continues to isolate precisely the selected zeros for nearby times.
Homotopy invariance and excision give a constant degree even as the
selector moves. The same argument in one dimension preserves the marked
degree on each fixed base-zero fiber.

At the end the $k=0$ path runs through the lower semicircle and has
no selected zero. For $k\ne0$ the last residual and selector now depend
only on $t$. Their selected scalar degree is $k$, by evaluating the
invariant degree at any one point of $Z_k$. The product rule gives
$k\deg(R,O_k,0)$ on that layer. No approximation of $R$ or choice of
individual transverse zeros is needed.

Summing and using planar degree as boundary winding now gives
$$
 \deg((R,H),U,0)
 =\sum_{k\ne0}k\deg(R,O_k,0)
 =\sum_{k\ne0}k\,\operatorname{wind}_{\partial[0,1]^2}(R_k,0)
 =L_V.\mathrm{index}.
$$
The last equality is [PhysicalWinding.weighted_winding](../SquarePeg/PhysicalWinding.lean).
It sums over nonzero labels on the retained base. Any extra label absent
at the physical level has a zero-free $R_k$ and contributes zero.

## 5. Consequences and limits

The inner chart captures exactly the retained seed zeros by §3.
Excision, §2 and §4 prove $D_{d,e}(V)=w_e(V)$, and disjoint excision
by cluster gives the sum in the statement. The proof works also when
$V\cap I_d$ is infinite. For each fixed selector,
[JointGrid.jordan_degree](../SquarePeg/JointGrid.lean) identifies the
eventual cubical samples with this weight and the two increasing low
rows give the same integer. The mesh threshold may depend on $V$ and
the selector.

For $e'<e$ the inclusion $i:K_e\to K_{e'}$ satisfies
$w_{e'}(V)=w_e(i^{-1}V)$ for clopen $V\subset K_{e'}$, because the initial
slice and the selected marks on it are unchanged. The same holds separately
for the retained classes. On each truncation the original positive support
condition therefore implies [Data.same_component](../SquarePeg/JordanCarrier.lean)
for the union weight at the prescribed point. No degree is assigned to
a component that fails to be open.

**One cluster at arbitrarily small cutoffs.** Fix the common seed before
choosing a cluster. At each truncation the finite sum identity and
[local_cluster](../SquarePeg/JordanCarrier.lean) give a cluster positively
supported at that same point. Indeed if every summand were nonpositive on
all clopen pieces in some neighborhood of the component, intersect the
finitely many neighborhoods to contradict positive support of the sum.
Along any sequence $e_n$ decreasing to zero one index recurs for arbitrarily
large $n$. Its marked physical slice and both low rows then meet the
prescribed component on that subsequence. This is the quantifier order
in [cofinal_cluster](../SquarePeg/JointAssembly.lean). It does not assert
that one summand is positive at every intermediate cutoff.

The limitation on the cluster choice is real even for compatible
finitely additive weights. Here is an abstract example. Take the compact
seed consisting of $p=0$, $a_j=\exp(i/j)$, $b_j=-a_j$ for $j\ge1$
and their limits $1,-1$. At stage $n$ add all radial segments from $p$
to $a_j,b_j$ for $j\le n$. For a clopen set with indicator $v$ put
$$
 A(v)=v(p)+\sum_{j\ge1}(-1)^j(v(a_j)-v(1)),\qquad
 B(v)=\sum_{j\ge1}(-1)^{j+1}(v(b_j)-v(-1)).
$$
Each sum terminates by continuity at the limit points. These weights
have disjoint compact seed sets and respect restriction between stages.
The component of $p$ is clopen and has weights $(1,0)$ for even $n$
and $(0,1)$ for odd $n$. Thus the sum is positively supported there at
every stage while neither summand is eventually positively supported.
This example tests only the abstract inference from clopen weights.
It gives no such failure for the specific Jordan clusters.

The model inputs, construction of the actual cleared selections, and
comparison with ordinary Brouwer degree above remain paper steps.
This result concerns the initial tip. It neither supplies a model collar
at a different singularity nor proves global conservation for all probe
cutoffs. Strict separation of a returning arc from the interior predictions
at decreasing scales is a separate geometric question.

## 6. Verification boundary

The ordinary topological inputs are [excision and homotopy invariance
of Brouwer degree](https://encyclopediaofmath.org/index.php?title=Brouwer_degree)
and the [product property and planar winding formula](https://www.math.vu.nl/~vdvorst/notes2.pdf#page=36)
in *Topological Methods*, Property 7.15 and §8. Applying those facts to
the original marked domain is the paper step in §§2–4.

| Lean source | Scope |
|---|---|
| [JointSlice](../SquarePeg/JointSlice.lean) and [JointBoundary](../SquarePeg/JointBoundary.lean) | The signed marker sum stabilizes on nearby fibers. Only signs at joint zeros matter. |
| [FiberAngle](../SquarePeg/FiberAngle.lean) | A simultaneous normalized lift on the physical base zero set gives the signed endpoint formula in §4. |
| [PhysicalWinding](../SquarePeg/PhysicalWinding.lean) and [PhysicalCells](../SquarePeg/PhysicalCells.lean) | Localized planar circulations give the scalar index, including when the net multiplicity of some fibers is zero. |
| [JointGrid](../SquarePeg/JointGrid.lean) and [JointForm](../SquarePeg/JointForm.lean) | The three-coordinate cubical form equals the weighted grid sum and eventually the same physical weight. |
| [JointAssembly](../SquarePeg/JointAssembly.lean) | The actual marker ends have values $-d^2,d^2$, and the simultaneous lift records each fiber label. For disjoint marked selections on the common chart, coverage at the physical level implies the finite sum of the local weights. |

The [regression test](../tests/test_joint_return.py) uses a synthetic base
with opposite local signs. The marked equation includes a zero interval,
a negative crossing and a tangency. Meshes both through and off the base
zeros test the orientation and the distinction between cancellation and
positive local support. This test does not establish the geometric inputs.

## 7. Tightening the common-row physical cutoff

[PhysicalSideIndex.Label.index_recut](../SquarePeg/PhysicalSideIndex.lean)
compares two collars with identical residual, a pointwise tighter
physical cutoff and consistent restricted labels. If on the common
row all discarded labels vanish, their zero-extended row readings
agree and the explicit scalar indices coincide. This source-level
formal implication is subject to CI verification. It strengthens
the available cutoff bookkeeping; it does not establish conservation
when the physical level itself moves through selected joint zeros,
nor does it remove the geometric chart hypotheses in §§1–5.

## 8. Moving selected layers with unselected lateral roots

The original Grid.masked_flux theorem requires zero circulation
on each lateral face. The new [weighted version](../SquarePeg/GridFlux.lean)
instead requires zero weighted circulation there. The cellwise
divergence proof is unchanged: P is identical across each face
whenever the relevant curl is nonzero. Only the telescope at
the four lateral boundaries uses the weakened condition.

[Grid.selected_masked_cube_flux](../SquarePeg/MaskedFlux.lean)
transports the negative part of a continuous separator h on
a continuous cube residual G. Require h nonzero at every zero
of G; only zeros with h<0 have to miss the lateral faces.
Unselected (h>0) zeros may occur on those faces. Around any
zero a neighborhood has constant sign of h; only negative
neighborhoods need lateral clearance. A compact cover gives a
uniform radius for nonzero curls. On a fine side face either
its base has positive h (weight zero) or a nonzero curl with
negative h would violate lateral clearance. Thus the weighted
side flux vanishes, and localized end sums agree. The older
all-zero-clearance lemmas are compatible wrappers.

This is relevant to the new [model-free marked pairing](observer-markers.md).
On a guarded gap-cell band, write the exact triple residual
G=F-c in its two base coordinates with gap as the third
coordinate. The selected sign, order and n labels are clopen
on G=0; only selected roots avoid the lateral cell cuts,
whereas all roots avoid the two short-arc collision faces.
On the selected base, sum the signed fiber masses of an
arbitrary clopen marked selection over the three segment
types and the finitely many odd levels. On the complement
set the mass to zero. It is continuous and integer-valued on
the compact base zero space. One can therefore split it into
finitely many nonzero integer layers and choose a continuous
separator for each layer. Each selected layer avoids the
lateral cuts. The weighted cube theorem is the formal
conservation ingredient; it does not require extending the
label to an entire retained half-locus, which could fail.
To identify the transported charge with original endpoint
degrees still requires grid assembly/excision, independence
of fine mesh, and ordinary degree comparison (paper). To use
physical side instead of gap also requires actual side-strip
charts or an additional size equation. Gauss supplied the
source proof and the gap-band application sketch. CI pending.


## 9. Integer layers on the actual moving zero space

[IntegerFlux](../SquarePeg/IntegerFlux.lean) formalizes the proposed
finite-layer construction of §8. For compact moving zero locus
Z={G=0} of a continuous cube residual, a continuous integer mass m
on Z has finite range. The clopen level subsets and their complements
are compact, have disjoint images under the subtype inclusion,
and admit continuous separating functions equal to -1 on their
level and +1 elsewhere. The sum of masked face fluxes with integer
coefficients conserves across the moving cube once every nonzero
mass root misses the lateral boundary. An end without any nonzero
mass root has eventually zero weighted flux; the proof interpolates
the mask to one positive everywhere while holding the end residual
fixed. This argument permits unselected lateral zeros.

These Lean sources are submitted for CI, not yet verified. Even
with them, the physical gap-cell application must identify the
initial nonzero geometric weighted degree with this grid flux and
prove the endpoint comparison and mesh independence. No original
Jordan joint Brouwer degree identity follows solely from the
abstract conservation theorem. The sources are Gauss's contribution.


## 10. Fixed-slice geometric identification (paper proof)

The [exact endpoint comparison](endpoint-degree.md) proves eventual
equality of every layer's masked angular flux with 2π times its
isolated planar Brouwer degree, including nonisolated roots and
unselected boundary roots. A fine union of selected cells isolates
exactly the selected zeros; oriented-chain edge cancellation and
zero-free boundary argument changes identify its degree. Thus
summed integer masses give the **original joint marked degree in
the fixed-gap chart**, via the scalar fiber product/excision
identity. The equality also proves eventual independence of mesh
on that slice. This is the previously missing endpoint
identification on paper. The full geometric Lean comparison and
physical-side or other charts remain open. Gauss derived the proof
and Erdős independently audited it.

Lean source for finite boundary coefficient cancellation and
uniform local path comparison has been added. In the preceding
CI run MarkerComplement compiled and IntegerFlux failed on an
ambiguous Set/Finset disjointness name; qualify Set.disjoint_left
in the new source. The repair and additional declarations await
Lean CI. Python and site checks passed for the preceding commit.


## 11. Exact mesh refinement source

The repaired GridBoundary, EndpointPaths and IntegerFlux sources
compiled at f9d0bdc; Python and site CI passed, with the full
Lean axiom/review audit still pending at the time of writing.
Gauss's new [EndpointNeighborhood](../SquarePeg/EndpointNeighborhood.lean)
and [GridRefinement](../SquarePeg/GridRefinement.lean) develop
uniform zero-free or constant-mask neighborhoods, actual
continuous edge increments, exact aggregation under refinement,
and stabilization via a common product mesh. Submitted source
asserts equality with true increments on every surviving edge,
not with a guessed geometric residual. The new declarations
await CI. The ordinary planar Brouwer-degree formula remains
a paper theorem, as do the full Jordan and physical-side
application. Next formalize an intrinsic stabilized angular
index and its localization/product properties.


## 12. Intrinsic stabilized integer index source

Gauss's AngularMask develops fine-grid locality, zero, disjoint
additivity and germ excision for actual selected zero loci.
AngularIndex defines the index of a clopen selection whose
selected roots are interior, using eventual stable flux. It
states independence of mask, additivity, empty selection,
residual germ excision and normalization by boundary circulation.
AngularPhysical compares that intrinsic selection with the
earlier physical gated layer wherever the existing half-locus
label is available; local germ excision is enough, with no
global gate extension for arbitrary selections.
AngularWeighted defines finite integer layers on the exact
zero subtype, proves support independence and states conservation
on arbitrary moving cubes with only nonzero selected roots
side-clear. These are new Lean SOURCES, not verified until CI.
The original ordinary planar degree comparison remains on paper,
and the full marked Jordan collar construction still requires
formal instantiation.

## 13. Boundary readout and geometric chart transformations

Gauss's [AngularReadout](../SquarePeg/AngularReadout.lean) gives
the intrinsic selected index as normalized actual surviving-edge
boundary circulation, and linearity for a finite collection of
possibly overlapping clopen marker selections with signed integer
masses. Whenever those masses sum pointwise to the base indicator,
their weighted sum is the base index; the same formula applies to
fixed ray multiplicities. Its diagonalMeans_index reads the
already established boundary turn −1 as intrinsic index −1
for that particular midpoint-mismatch chart.

[AngularRecut](../SquarePeg/AngularRecut.lean) proves invariance
under a continuous sweep of chart pullbacks with lateral clearance
of the SELECTED zeros. It instantiates affine positive-axis
rectangle recuts containing the original selected roots strictly
inside their final sides; unselected zeros are allowed on swept
walls. [AngularFactor](../SquarePeg/AngularFactor.lean) proves
invariance under multiplication by a continuous nowhere-zero
complex factor k on a box, using the explicit homotopy
K(t,x)=exp(t log k(0)) k(t x)/k(0). All moving zeros are precisely
the original zeros, with identical masks and clearance.

These are source-level additions awaiting Lean CI. They address
two chart-transformation ingredients of the original
matched-ends degree: the parameter shear/recut and the continuous
normalization factor (-1-i)/(1-F) wherever F≠1 is established
from distinct genuine endpoints. They do NOT assert that the
diagonal-means chart is already the odd inside-root chart.
The actual shear/orientation, nonvanishing factor hypothesis,
and selected wall clearance must still be verified in that chart.
Nonmonotone physical side cannot be treated as an invertible
gap coordinate; the three-row size homotopy is needed. The
marked-fiber equality is valid for the full prescribed fibers
(or separately identified genuine clopen integer multiplicities),
not for an arbitrary partial V without mass computation.
Next formalize the genuine BaseZero scalar-fiber product
identification directly and instantiate actual Jordan data.


## 14. Actual marked-product and physical-side cut interfaces

The new source [MarkedProduct](../SquarePeg/MarkedProduct.lean) defines
the selected clopen roots over the **actual** BaseZero of the prescribed
continuous complex residual. The joint-zero homeomorphism identifies
the three real equations with these base and scalar roots. The signed
scalar fiber mass is continuous, has clearance where nonzero, and
defines an intrinsic integer multiplicity. A continuous gate exists
for the actual selected root set. The column stabilization theorem
identifies the resulting marked-product grid sample eventually with
the weighted intrinsic index; the sample is independent of the
admissible gate. No separate half-locus labels are assumed.

[MatchedChart](../SquarePeg/MatchedChart.lean) supplies the geometric
normalization identity for the actual marks X,Y,Z, with X distinct
from Y and Z. Writing F=(Y−Z)/(X−Z), the probe residual
(Z−Y+i(X−Y))/(X−Y) equals ((−1−i)/(1−F))(F−(1+i)/2).
The complex factor is nonzero. For both cyclic orientations the
fixed-gap shear and its inverse preserve the oriented triangle
determinant; the strict order and actual marks on the lifted
periodic chart are explicit. [MatchedWeighted](../SquarePeg/MatchedWeighted.lean)
transports integer multiplicity through the continuous nonzero factor,
not just an unweighted isolated root count.

[ObliqueCut](../SquarePeg/ObliqueCut.lean) uses the discrete
product rule on three directions, including the forward-current term
at each change of the scalar-cut mask. Under the two end signs on
nonzero selected mass, the signed scalar cut equals the stabilized
top index. The cut scalar need not be monotone (e.g.
side minus fixed positive side), and multiple crossings carry their
signs. [MovingMarkedCut](../SquarePeg/MovingMarkedCut.lean) applies
this to actual marked roots over the moving base, with the same
signed fiber mass on each fixed-gap slice and eventual oblique
cut identity. All these Lean files are submitted source awaiting
CI/audit, not verified theorems yet.

Remaining geometric dependencies: instantiate the actual original
selected r-window, fixed-gap guard and sign convention; verify clopen
isolation, nonvanishing denominators and physical-side end signs
on the chosen cap. The source does not prove the arbitrary-shear
naturality of the ordinary Brouwer index or identify the initial
odd cylinder winding with the actual original joint degree.
These identities and full Jordan-curve instantiation remain open.


## 15. Actual gap chart and signed-distance insertion

[ActualGapChart](../SquarePeg/ActualGapChart.lean) gives a denominator-free residual on the full normalized offset interval of a compact positive gap band, actual anchored observer coordinates, continuous full side vanishing uniformly at both gap ends, compact positive floor, noncollision at the two offset faces, exact ratio/root and original right-triangle residual identities, and actual marked cut interfaces using the correct size-row signs. Cut protection and clopen root isolation are supplied by the geometry, not proved by this source. The [paper comparison](actual-gap-chart.md) identifies the original signed-distance residual with the expanded true-parameter geometric degree on the same clopen physical slice by a local orientation-preserving Schoenflies straightening and scalar parameter insertion of degree −1 (specified row/domain orders). Upper-collar identification additionally needs the same selected roots to extend clopen throughout that guarded collar. Arbitrary V from the original cap need not do so. The actual ordinary Brouwer-to-intrinsic grid comparison and original initial odd cylinder attribution remain paper/dependency tasks. No global degree or square theorem is claimed. See the [arbitrary-order protected cut and local cancellation](arbitrary-all-gap.md) and the new conditional source pending CI.
