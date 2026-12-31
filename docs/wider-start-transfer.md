# Widened marked starting construction

**Paper-level reduction for a prescribed positive limiting spiral.**
Let a positive Jordan curve have terminal arms near phases 0
(departure) and d (arrival), d=243° or 252°, in untwisted
coordinate T=θ+ψ(log₂ r) near P. Assume phase tolerance and
|ψ(y)−ψ(x)−360(y−x)|≤ε|y−x| for sufficiently negative x,y,
with a sufficiently small common ε. This is the class of
[ordered-observers §4](ordered-observers.md#4-transfer-of-a-whole-block-through-folds),
not arbitrary Jordan germs. No radial monotonicity assumed.
We supply widened starting inputs for the conditional
[branch audit](wider-branch-audit.md), using the inherited
sector-isotopy, persistence, ordinary degree and compact
continuation lemmas of the original route. Together these
give a conditional model-specific paper contradiction route.
The complete geometric instantiation in Lean and end-to-end
review remain outstanding.

## 1. Same original marked degree

Original I is cyclic A,B,C with Q inside and
N=(−90,−45,−45), H=(315,90,270). These readings are
equivalent to n=(0,0,0), q=(0,0,1), W_B=90,W_C=270.
Indeed N is minus the chord increment (90,45,45)
minus 360n. The three relative-observer endpoint differences
H_C−H_B, H_A−(H_C−N_C), (H_B+N_B)−(H_A−N_A)
equal (180,0,0)+360(n−q), by closing each opposite
arc by its chord. H_B=W_B,H_C=W_C. Thus W_X=180
fiber degree is +1; det(Q−A,X−A)=−|Q−X||A−X|sin W_X
has the sign of W_X−180 locally. Endpoint, order and
open-segment conditions clear all marker collisions.

Exact [tests](../tests/test_seed_profiles.py) compare the
original n/q class with the new readings before selection:
11 I roots at each opening, sum −1. In signed radial
parameters (b,c)=(ry,r(y+1)), y<−1, r>0, the Jacobian
in (y,r) is r>0 and side=rσ(y), σ>0. With α=1−ik,
k=2π/ln2, B',C'=αB/y,αC/(y+1). Put u=(1−i)B,
v=(1+i)C. The phase derivative is the positive factor
1+k² times Im((u/y+v/(y+1))/(u+v)), of sign
−sgn Re(B conj C). The inside-positive F derivative
sign is a_arm·sgn Re(B conj C), a_arm=+1 incoming in
the enumeration. Exact interval dot and side-sign tests
verify this equals the row sign. Since ∂_r s>0 the
oriented physical-side degree is −1; marker adds +1.
Reverse the signed weight consistently, not individual signs.

## 2. Closed cap margins and transfer

K=10 (old 5 is insufficient at 252°). All genuine marks
of ALL exact diagonal roots have squared radius <100s².
Normalize by s and rotate by ψ(log₂s). As phase/slope
tolerance tends to zero, nonzero normalized radii give
the corresponding exact twist. Lost apex or prediction
forces equal-radius phases 90°/270°, lost diagonal endpoint
ratio √2 and untwisted phase 135°/225°, all impossible.
The exact lists therefore supply uniform lost-mark, contact,
and empty [10,200] ratio-wall margins for every genuine
observer in the bounded normalized chart.

Use the inherited sector crosscut straightening of
[side-passage §1](side-passage.md#1-a-conical-portion-of-the-seed)
and ordered-observers §4: untwist, straighten terminal
crosscuts inside slightly widened sectors by boundary-fixed
ambient isotopy of the WHOLE curve incl. reentries, then
interpolate radial twist. Compact isotopy fixes P and
keeps the sufficiently small cap in the model window.
Interior wedge orientation persists. At fixed positive side
the selected joint zeros are compact clopen; contact, order,
cap, and marker endpoints cannot exit by the margins.
Joint disk-chart argument lifts give observer continuity
through the isotopy. Homotopy/excision transfers the degree,
without assigning matching labels to individual folded
model roots. The inherited persistence proof uses slit
strip width d+60<360, first-radius witnesses and angular
extrema, with separated normalized neighborhoods. It
extends to I,T,R,X under these model assumptions.

## 3. Quantitative micro-deletion

At small r choose exterior centers O at phase −30 or d+30.
For phase tolerance<1° and slope 359–361, a .03r ball
changes polar angle<2° and twist<17°, hence stays exterior.
The intended arm reaches the same lifted physical angle
by θ→∞, its radius ratio in 2^{±(30+ε)/(360−ε)}.
Its nearest mark M therefore has distance .03r<δ<.07r.
In a .07r ball phase changes<44°, excluding the other
arm (distance≥78°). All points are within the local window.

If |M|≥200s, extend the shorter target vector radially
to R=√2s, and join on the allowed circle outside the
tangent disk. Its width is at most
180°+2 arcsin(√2·1.07/(400·.03))<195°.
The auxiliary path phase differs from M by <5°, so it
lies in the widened physical strip −8<T<d+8 (width<360).
The actual disk path excluding M also lies in this strip
by absolute smallness and continuity of the fixed disk
chart as endpoints approach P; relative smallness to |M|
is NOT needed. The loop lies in that simply connected strip
missing O, and avoids [M,O] by the exterior disk. Thus
its winding at M equals zero at O and the actual observer
turn is <200°, contrary to 270°,315°,405°. Choose cuts
sufficiently late with |M|<200τ; removal of open uncapped
part r_M>200s below τ is clopen by the cut/ratio-wall
exclusions. This is micro-deletion at the selected observer,
not every projected coordinate.

At a supporting point all directions of closed domain
have branch width≤180°. Two distinct supports away from
P keep the two protected true marks in the same twice-cut
component, supplying upper clearance for I_S/R_L. The
stronger 405° shrinking-limit support exclusion for I/T
uses uniform straight-slit access. R270/X315 only need
positive-size cut avoidance; allow their shrinking t=0
or 1 as endpoint feet in the strip comparisons. Same-point
upper P on admitted classes is excluded separately by
micro-deletion/persistence.

## 4. Every original clopen weight

For each clopen V in an original positive truncation,
not merely the total degree, discard wrong normalized/order
clusters: fix comparison top below uniform walls, separate
the wrong compact bottom hits from top using persistence
and clopen separation, and transport their isolated degree
to an empty top. Intersect with V in the original truncation.
Retained I clusters have b<c<a, b,c<p and
αs≤|C−P|≤11s. The common collar of
[joint-degree](joint-degree.md) uses 11 instead of 6.
Choose upper gaps, left c edge, lower rims, then d,
with left side≥|γ(l)−P|/11 and right c=p excluded by
lost-mark margin. Both charts retain the SAME clopen
predicate and marker tag into original K_e. The paper
comparison D_{d,e}(V)=w_e(V) with cluster weights extends.
Lean's abstract collar modules are parametric, not a
formal construction of this widened geometry.

## 5. Same-carrier T group

Use T N=(270,−405,−45), H=(−45,90,−90). Fix its
collar top, first-hit rectangles, deletion, inner cap face
BEFORE the tinier I side d. Raised reading floors separate
retained probe paths and I collar-top gaps from tiny I
cap. For cofinal compact T truncations take clopen active
I neighborhoods close to the SAME seed component and e
below annulus side minimum. Discard wrong I clusters per V.
Actual first-hit row weights r_j sum to t_P≠0; side-gap
floor homotopy has strict endpoint signs.

Exact T mass before each I is +1; between consecutive I
and after last I the total is 0. Grouping by baseline
h+signed I-prefix gives total +1 at h, even if canceled
blocks join it. Wrong-height transient folded bottom hits
cannot reach fixed reference top by persistence and first-hit
comparison; isolate clopenly and their degree is zero.
The h group has a remote-reaching component. On cofinal
cutoffs take same finite pattern of eligible persistent
clusters and a recurring remote-reaching cluster. Nested
compact seed subsets, clipping at intermediate remote faces
by clopen separation, give ONE seed. Its fixed reference
passage proves the height reading on the cofinal neighborhoods.
No pointwise height of arbitrary transient roots is assumed.

When I upper-clear, SAME V gives S'=h, D=h+t_P as T C
is outgoing. If T lower w were outside I's lower set,
separate w from that set on cofinal I neighborhoods
with upper face clear. Interpolate the vertical tests
on the actual original physical residual & marker fiber;
strict endpoint/label exclusions give equal degrees, contrary
t_P≠0. Thus T lower is common. Do not switch I seed.

## 6. Branch integration and scope

Apply the conditional widened branch comparisons: folded
two-leg transport, enlarged attachments, fixed-gap second
pass and finite left descent, right lower with/without I
upper, and upper-only T. In the right final contradiction
global c_T<w gives 0<a<b<c<w. Choose first incoming
radius r about w with a* between initial a and late lower
a, r<|γ(a_initial)−γ(w)|. Connected a-projection hits a*.
B,C and the actual BC arc are inside the radius-r disk
through A*, tangent there. Their angular branch about A*
has width≤180°, contrary to 270°. This avoids any uniform
tangent disk assertion at arbitrary w.

Erdős derived the widened construction and exact orientation
and label tests; Gauss independently audited the identities,
disk margins, supporting cuts and cofinal height selection.
Euclid and Gauss previously checked the branch comparisons.
The inherited model-isotopy and connected comparisons are
paper inputs; complete end-to-end review and geometric
Lean instantiation still required. No unrestricted proof.
