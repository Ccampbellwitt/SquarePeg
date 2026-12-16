# Three equal consecutive sides with a prescribed fourth chord

**Status.** Paper proof on a hypothetical square-free Jordan curve.
The angular identities, selection of a distance ratio from connected
covers, and recovery of an open sweep from separator tests are
verified in Lean under the hypotheses linked below. Transferring
the smooth degree and constructing the geometric covers remain
paper arguments. C4 and ROOT stay open.

Suppose Γ is a positively parametrized square-free Jordan curve.
A forward gap means positive parameter difference in turns.
A four-mark solution is elegant if there is an isotopy through
Jordan embeddings to the indicated positive polygon fixing all
four marked points. We use the [stability of the marked class](2026-12-15-c4-marked-diagonal-arcs.md)
and the [smooth square orbit count](2026-12-16-c4-elegant-slit.md).
Choose an [exact exchange carrier](2026-12-15-c4-exchange-length.md)
K at length e. We use the [signed separator](../SquarePeg/CarrierCut.lean)
f on the ordered-pair cylinder, zero precisely on K,
negative at gap zero and positive at gap one. The same arguments
allow a prescribed positive forward gap strictly less than one
instead of K, dropping the length statements tied to e.

## 1. A cyclic three-side chain

There are four genuine points Q,C,M,B in positive order on Γ.
Writing L=|QC| and normalizing Q,C to 0,1 by a direct similarity,
their coordinates are

    B=exp(iu),     M=1−exp(−iu),       π/3<u<π/2.

The normalized positions are an isosceles trapezoid with three
equal consecutive sides and a fourth strictly shorter side. In
particular the four points are concyclic, both diagonals coincide
in length, and

    |QC|=|CM|=|BQ|=L,   (M,B)∈K,
    e=|MB|=(1−2 cos u)L < L,
    |QM|=|CB|=2L sin(u/2).

The four-mark class can be required elegant. The ratio e/L is
bounded below by e/diam(Γ), and on the compact set of such
carrier-constrained solutions the angle stays strictly below π/2.

To see this, use four free parameters in the open cyclic chamber
and u as a fifth. Impose the displayed equations for B and M
(two complex residuals in physical coordinates) and f(M,B)=0.
In passing by straight interpolation to the forward gap equation
g_MB−g₀=0 with 0<g₀<1, the gap MB stays in a uniform compact
subinterval of (0,1). Thus |MB| has a positive lower bound and
so does L. At π/3 the two vertices M,B coincide, impossible.
At π/2 there would be a square. The other vertex separations
are clear from the shape. Elegance is clopen throughout, by
the moving-mark comparison used in the marked diagonal paper.

At the fixed gap cut transfer to a late smooth generic approximation
as in the [six-parent argument](2026-12-16-c4-six-families.md).
Take the cluster size less than min(g₀,1−g₀,1/2), possible by
compactness under square exclusion. On that curve take g_MB≥g₀.
At g_MB approaching one the short remaining arc through Q and C
contains the whole configuration. A sufficiently small smooth
graph cannot contain these triangles, since in normalized coordinates
the height of B is at least √3/2 over the unit base. Thus the
equal-vertex end at π/3 is still impossible, either by the gap
or by that small-graph exclusion. The only new boundary consists
of squares at π/2. Every elegant square orbit contributes exactly
once, since the four parameters cluster in a short arc and one
labeling puts the unique long gap at MB. The smooth square
parity and the mod-two boundary formula give odd degree. The
same count works without elegance. This proves the assertion.

In fact any continuous angular path from the equilateral puncture
(π/3,π/3) to (π/2,π/2) within the open angular triangle
u,v>0, u+v<π apart from the final point has odd degree for the
equations

    B=exp(iu),     M=1−exp(−iv),     f(M,B)=0,

now using the path parameter as fifth variable and retaining
positive order alone. Straight homotopy to the preceding path
suffices, since the puncture is excluded by the marker. The
straight comparison polygon need not be simple on a general
path. For example when 2u+v<π and u+2v<π the segments QB and
CM intersect in their interiors.

## 2. An angular sweep through an ordinary trapezoid

Use both angles independently in the closed triangle
u,v≥0, u+v≤π, keeping the same five residuals and positive
order. To check compactness, |MB|≤3L prevents collapse,
and u=0 or v=0 forces nonadjacent coincidences B=C or M=Q.
Such a coincidence in cyclic order would also identify an
intervening point with them, contrary to the three nonzero
equal sides and the protected MB chord. The equilateral
puncture is excluded, as is the square. In the open angular
triangle put δ=π−u−v and

    z=(M−B)/(C−Q)=1−exp(iu)−exp(−iv).

Here the expression on the right is in normalized coordinates.
The identity

    1−|z|²=4 cos((u+v)/2)
      (cos((u−v)/2)−cos((u+v)/2))

shows that |MB|<L except on the rhombus edge δ=0. Thus L≥e
throughout this carrier configuration space.

The [angular calculations](../SquarePeg/ThreeSides.lean) verify
the gap identity, its imaginary part, the real-edge split and the
shorter-side inequality. Use the actual chord lift T of the
[lifted side turns argument](2026-12-15-c4-lifted-side-turns.md),
with the four positive parameter gaps and successive starts
taken in forward order. Put

    θ=T_MB−T_QC−π.

This is single-valued, continuous and exp(iθ)=z/|z| on roots.
At an elegant ordinary symmetric trapezoid θ=0. Indeed the lift
difference varies continuously under the marked isotopy and is
fixed modulo 2π. On the positive convex polygon the lift is
computed by turning the directed chord from QC to CM and then
to MB through the two positive exterior angles. For each such
turn interpolate the two endpoints linearly along successive
sides, making the chord a positive convex combination of the
two side vectors, which never vanishes.

On the interior use the scalar

    ρ=θ/δ².

At a rhombus θ∈2πℤ. If θ≠0 extend ρ to infinity of that sign.
If θ=0 extend to infinity of sign v−u. These are continuous
extensions to the compactified real line on the root space.
Indeed

    Im z=2 sin(δ/2) sin((v−u)/2),

and v≠u at a rhombus by square exclusion. Near a zero-lift
rhombus, θ/δ therefore tends to the nonzero value
sin((v−u)/2). Moreover ρ=0 in the interior forces v=u and
1−2 cos u>0, excluding the crossed symmetric branch.

Localize throughout to the clopen labels

    T_CM−T_QC=π−v,       T_QC+2π−T_BQ=π−u.

Each equality is automatic modulo 2π, and both hold for the
positive convex model. The six-equation degree with ρ=0 in
these labels is odd. To check the extra scalar residual use
the actual lifted chord difference in the ambient parameter
chamber. Near its zeros on the five-equation locus it equals
the principal argument of the displayed shape expression z,
since the appropriate lift is zero there. Localize to the
zero-lift class and replace θ by that principal argument in
the sixth equation by interpolation without changing its value
on the first five equations. Its sign is that of v−u, so by the
same argument use v−u itself and eliminate v. The resulting
ordinary symmetric degree restricted to θ=0 and the two
displayed labels is odd by the proof of §1 using those labels
instead of elegance. Indeed the joint chord lift exists along
the close embedding homotopy on the universal parameter strip,
and on symmetric roots θ∈2πℤ throughout. On the square face
the three tests together say that **all four** turns are π/2.
This is invariant under every rotation of the four square
labels. Its orbit count is odd by the smooth isotopy argument
with the same clopen tests on the free cyclic quotient, since
the unique square orbit on the ellipse has these turns.

For every compact real interval containing zero use ρ minus
the prescribed real target as sixth equation. Its zeros stay
compactly inside the angular triangle, by the extension to
infinities. Thus degree stays odd. The [clopen projection lemma](../SquarePeg/DegreeComponent.lean)
gives a compact connected family covering that interval. Take
Hausdorff limits for intervals [−n,n] in the compact root space.
The limit is connected and projects onto the whole extended
line. It contains an ordinary symmetric trapezoid with the
stated turns and meets both infinite ends on the rhombus edge.
If both reached rhombi have zero lift, their u angles lie on
opposite sides of π/2. Otherwise an attained nonzero multiple
of 2π forces an intermediate lift π or −π, hence a genuine
crossed symmetric configuration u=v<π/3 on this same family.
The order asserted in this case is the order on Γ. The
straight polygon crosses itself.

## 3. Independent movements of the two candidate vertices

There is a higher-dimensional continuation with the same exact
carrier. Normalize by a direct similarity putting B=0 and M=1.
Take any four nonnegative weights a,b,c,d of sum one. Then at
some r>0 both

    Q=−ra−i(1+rb),       C=1+rc−i(1+rd)

are genuine, in the cyclic order Q,C,M,B, with (M,B) in K
and the full four-mark comparison elegant. There is **one compact
connected family covering the whole weight simplex**. Its r values
are bounded away from zero uniformly. The weights may be varied
jointly and the directed carrier chord can change within K.

Indeed the comparison polygon is simple and positive. No column
of possible shapes approaches a collision. A single upper
cutoff r>4 diam(Γ)/e suffices, since some weight is at least
1/4 and either |BQ| or |CM| is at least r times that weight
in normalized coordinates. The lower face r=0 is square-free.
Use the two complex residuals for Q and C and the separator
equation in the four parameters and r. We can first deform to equal horizontal weights and equal
vertical weights by straight interpolation. Next interpolate the two normalized
shifts in the first quadrant to the curve

    x=cos u/(1−2 cos u),     y=sin u/(1−2 cos u),
    Q=−x−iy,                 C=1+x−iy,
    π/3<u≤π/2.

Here x≥0 and y≥1, with strict inequalities x>0,y>1 away
from the square. The inequality for y follows for example
from sin u+2 cos u>1 on the indicated open interval.
Parametrize by r=2(x+y−1), a strictly decreasing function
of u from infinity to zero (differentiate each quotient).
At each r this is just a pair of equal horizontal and equal
vertical weights, so the interpolation stays inside the same
compact bounds. The resulting shape is exactly §1 after
renormalization. The equations merely solve the same two
complex linear residuals for a different pair of vertices. At
every parameter both linear maps are surjective with the same
kernel. The induced change is continuously invertible on
the compact parameter interval. Thus §1 gives odd degree,
which persists for every weight. The clopen degree projection
lemma on the simplex proves the assertion.

For example the simplex includes the configuration of a
long rectangle and also two actual points extending the opposite
square edge beyond its two ends. At the vertices of the simplex
one of the opposite square vertices is **exact** and the other
extends along the prescribed horizontal or vertical ray. These
are simultaneous incidence assertions on one connected family,
with B,M allowed to move. To include a genuine three-equal-side
trapezoid on the same connected family, enlarge the base to the
product of the simplex and the interpolation interval from the
proof. At the final time the weights depend on r and every
solution gives the desired trapezoid. Forgetting the interpolation
parameter and retaining the actual weights yields a connected
cover of the original simplex containing such a trapezoid.

## 4. One missing-sign selection across all directions

Let Q₀=−i and C₀=1−i in the last normalization. Write h_Q,h_C
for the **physical** distances from the respective predictions to
Γ. Their sum is uniformly positive for (M,B) in K. There is a
single compact connected family of elegant solutions in §3
on which the actual two signed distances to the predictions
have fixed weak signs, covering simultaneously all triples

    (α,β,t) ∈ [0,1]² × [0,1].

Here α specifies the outward direction at Q₀, β that at C₀,
and t prescribes their relative distances by the equations

    Q=Q₀−r p (α+i(1−α)),
    C=C₀+r(1−p)(β−i(1−β)),
    h_C/(h_Q+h_C)=t,

with 0≤p≤1 allowed to vary. In particular at each interior t
both signs are strict, both extensions are nonzero, and both
distances are bounded below by min(t,1−t) times the uniform
positive lower bound on their sum. At the ends the corresponding
predicted vertex itself is on Γ. We do not infer equality with
the particular extension mark or any order for this extra point.

Here is the choice in [marked_balance](../SquarePeg/MarkedBalance.lean).
For η>0 on the whole closed target interval put s=h_C/(h_Q+h_C)
and choose

    p=max(0,min(1,s+(s−t)/η)).

The map is continuous. One can define s on the whole closed
pair cylinder by replacing its denominator by the maximum of
the denominator and a fixed positive number smaller than the
lower bound on K. Use these weights in the degree of §3.
Interpolate the weights to constants to remove their
dependence on the two free chord parameters. All compactness bounds persist,
since the first equations still require (M,B) in K, and the
same simplex of shifts applies. The [clopen projection lemma](../SquarePeg/DegreeComponent.lean)
gives a compact connected family over the three-parameter box. The abstract Lean proof uses the
compact space of genuine configurations with all free weights p
and base parameters retained. Continuous prescriptions there can
be extended to a compact isolating neighborhood by Tietze and
clamped. For the displayed formula the explicit extension of s
above suffices.

At a root p=0 would imply h_Q=0, hence s=1 and p=1. Similarly
p=1 would give h_C=0 and p=0. Thus there is no clipping at
a root, s cannot be 0 or 1, and |s−t|=η|p−s|<η. Both distances
are strictly positive. Their signs are constant on the connected
family. Take η decreasing to zero, keeping p and all direction
parameters as coordinates and passing to a subsequence with fixed
sign pair. Compactness, the uniform bounds in §3, and Hausdorff
convergence give the stated family. Equivalently the same conclusion
follows by the connected projection limit with the error enlarged by
the two nonnegative discrepancies from the chosen signs. This gives a genuine connected
transition between the two exact-contact loci on K, with two-sided
extension marks through its interior. Neither the two limiting
chords nor any of their predicted missing vertices are identified
with one another.

One can additionally keep the sign of f(Q,C) fixed weakly,
strictly off the rectangle case. In the approximating box take
α,β≥η. The horizontal difference of the two actual points
is then greater than one in normalized coordinates. Thus
|QC|>e and (Q,C) misses K. Pass to a further fixed-sign
subsequence. In the limit equality of lengths requires
pα=(1−p)β=0 and equal vertical displacements, forcing
p=1/2 and α=β=0.

There is also a separate ordered version. In place of h_Q,h_C
one may use distances to the closed directed subarcs B to C
and Q to M, respectively. These are continuous in the cyclic
chamber and bounded below in sum by the previous bound on K.
At p=0 or p=1 the corresponding zero still follows by order.
Thus the same proof gives the relative-distance prescription,
with the exact endpoint contacts now in the indicated open arcs
(the opposite endpoints have different coordinates). This
variant does not assert strict signs relative to the whole
curve, since the predictions could belong to the complementary
arcs. Taking the respective subarcs to be singletons Q and C
gives instead exact identification of the two terminal marks.

The actual-sign assertion also allows the cutoff to vary on a
compact connected base. Take any continuous family of separators
negative at every gap-zero point and positive at every gap-one
point. Their combined zeros have gap in a compact subinterval
of (0,1), so all protections persist (replace e in the radius
bound by the minimum protected chord length). Each member has
the same degree by interpolation to a fixed gap cut. Taking the
product with the three-parameter box therefore preserves the
connected, single-sign choice. This last statement omits the
additional claim for f(Q,C), which used exact lengths. For
example the base can prescribe the MB gap in any compact
subinterval of (0,1), or require the segment MB to pass through
a prescribed point of a compact connected subset of the interior
domain. For the latter choose a continuous lift of the argument
of (B−z)/(M−z) along the gap starting at zero and subtract π.
The lift ends at 2π before subtraction by positive orientation.
One common sign pair suffices for all such individual prescriptions
by taking increasing compact exhaustions and a constant-sign
subsequence. This does not impose a prescribed gap and an
interior point simultaneously.

## 5. One marked sweep through every separator

In fact there is a single sign pair with the following property.
For each fixed (α,β,t) the preceding actual-sign configurations
have a compact connected continuation between the two MB gap
ends in the closed parameter space. We can even keep a **connected
set of genuine solutions over the whole open gap range**.
On every compact positive
gap band there is a genuine connected family traversing that
band. In particular one such continuation, with the mark data
retained, meets **every** exchange carrier and every test through
an interior point. This does not identify a common chord for
distinct tests.

Use as compact space Z the four parameters in their closed
cyclic gap simplex with one initial point, together with p and
r/(1+r) in closed unit intervals. Only continuations in this
space are asserted at the ends. A separator may be **any**
continuous real function on Z negative at MB gap zero and
positive at gap one. In the proof of §4 evaluate it using the
chosen p and r as well as the parameters. Its zeros still keep
the MB gap uniformly protected, even on any compact family of
separators. Therefore one can interpolate it directly to a
fixed-gap test. In particular the variable weight causes no
compactness issue if we first interpolate just the separator, then
the weights. Equivalently one may use a separate p variable
and the equation identifying it with the weight prescription.

For any finite list of separators, take as connected base their
convex hull. The signed selection then supplies one sign pair
for the entire list and for all triples. Since there are four
pairs, one pair works for every separator and every triple. Any
failure would give a finite list with one counterexample for
each pair. Fix the triple
and take the closure in Z of the corresponding actual solutions
with that weak sign pair and positive MB gap strictly below one,
without any separator equation. This compact set meets every
separator zero set. If no component met both ends, compact
quasicomponents would give a clopen partition separating its two
end sets. Assign opposite unit values on the partition and the
respective whole ends of Z and extend by Tietze. This is a
separator missing the compact set, a contradiction. On the
open gap range the closure adds no spurious solutions by the
compact bounds. In particular elegance persists. The connected
band assertion follows by restricting a continuum between the
ends to a closed intermediate band and using the same clopen
separation argument there. A separation of the band contacts
would extend over the two outside portions to disconnect the continuum.

One can retain connectedness on the entire open gap range. For
each n≥3 take a compact spanning continuum on [1/n,1−1/n].
Inside it successively take spanning subcontinua on the narrower
bands indexed n−1 through 3. For each fixed band pass along
one diagonal sequence to Hausdorff limits of its chosen
subcontinua. Containment survives, so the limiting continua
are nested as the bands increase. Their union is connected,
consists only of genuine configurations and projects onto
the full open gap interval. The [Lean proof](../SquarePeg/SeparatorSweep.lean)
also shows that the connected subset so obtained still meets
every separator, by closure and the intermediate value theorem.

## 6. Two independent extra tests and balanced trapezoids

For every 0<t<1 and 0<λ<1 there is a genuine open-gap sweep
as in §5 with

    h_C=t(h_Q+h_C),     h=min(h_Q,h_C)>0,

and QC **parallel** to MB at physical distance

    |MB| + λ h.

Both ends of QC extend strictly beyond the projections of
B and M, respectively, and the four-mark comparison is elegant.
In particular on any prescribed K this gives longer-base
trapezoids of depth e+λh and base length at least

    e + 2 h sqrt(1−λ²).

For t=1/2 the two predicted square vertices have equal positive
distance from Γ on this entire sweep, with a single fixed pair
of actual strict signs. On K that distance is bounded below by
half the positive minimum of the sum for that carrier.

Here is the simultaneous test. Keep α,β as two additional free
variables. In the notation of §4 write ℓ=|MB| and use

    V_Q = ℓ r p (1−α),       V_C = ℓ r (1−p)(1−β)

for the physical vertical displacements beyond the predictions.
Add the two equations

    V_Q−λh=0,      V_C−λh=0.

To verify the degree first solve the approximate system of §4
with its clamped p. At roots of the old equations both h_Q,h_C
are strictly positive. At α=0 the displacement V_Q is the
distance from Q₀ to the genuine Q, hence at least h_Q≥h. At
α=1 it is zero. Thus the first test has strictly opposite signs
on these two faces even when the second test is ignored. The
same holds separately for β and the second test. Interpolate
the new equations to 1/2−α and 1/2−β, then eliminate the two
variables. The degree is odd. Taking the compact limits of
§§4–5 gives both equalities, since the test functions are
continuous. Each horizontal extension is at least
h sqrt(1−λ²) by Pythagoras and the lower bound on total
displacement to a genuine point.

More generally use any two continuous tests on the variables,
each positive and negative on its respective zero and one
faces at roots of the old equations with h_Q,h_C>0. Only
continuity on the positive gap chamber is needed. These may
couple all the marks. For example prescribe the two vertical
displacements independently as λ_Q h_Q and λ_C h_C with
0<λ_Q,λ_C<1. One may also use horizontal displacements with
the sign of the test reversed. For the same fixed sign pair
to work throughout, include any finite collection of test pairs
and parameter choices in the connected-base argument, varying
t in a compact subinterval of (0,1) and the test pairs in their
convex hull. The strict face checks persist. Constant direction
choices in the open direction square correspond to the linear
tests α₀−α and β₀−β. The finite-sign argument of §5 then
applies. The resulting marked sweep uses a prescribed pair
of tests throughout. Different test pairs need not be realized
on the same sweep.

### Both sides of the predicted line

The displacements can also go **toward** MB. For example in
the section with equal clearances the depth can be ℓ+λh
for any −1<λ<1 with the same lower bound on the longer
base. To see this separately, prescribe λ_Q,λ_C in (−1,1)
and replace the shifts by

    Q=Q₀−r p−i λ_Q h_Q/ℓ,
    C=C₀+r(1−p)−i λ_C h_C/ℓ.

In these coordinates the r parameter now records total
horizontal extension alone. All model heights remain positive
because h_Q,h_C≤ℓ by comparison with B,M. The polygon remains
simple. At p=0 a genuine Q would give h_Q≤|λ_Q| h_Q, hence
h_Q=0. The analogous check holds at p=1. At r=0 both would
vanish, impossible. At least one horizontal shift is at least
r/2, giving uniform truncation as before. Interpolate both λ
to zero to get exactly the horizontal case of §4. This verifies
the same degree with the clamped rule and the same finite-sign
continuation through the interpolation. A compact parameter
interval of depths may also be included in the connected-base
argument with a prescribed K or a prescribed gap, yielding a
single connected family through the predicted line.


## 7. Checks on the scope

These results force the vertices of a trapezoid or their two
extensions on the actual curve. The equal-distance test at t=1/2
keeps a positive clearance from both predictions when the gap
is protected. It cannot by itself turn one of them into a square
vertex. At the two terminal ratios the exact points can lie on
different chords. The two rhombi in §2 need not be joined within
the rhombus locus. The [moving probe](2026-12-16-c4-cyclic-rays.md)
instead uses the ordinary cyclic trapezoid on the same curve and
tracks four true radial distances without selecting first returns.
