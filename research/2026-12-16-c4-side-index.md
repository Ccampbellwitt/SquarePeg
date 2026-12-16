# Relative side angles on a diagonal letter

**Paper theorem.** Let γ be an oriented Jordan parametrization of
period one and suppose there is no inscribed square. Retain the
[half-turn word notation](2026-12-16-c4-diagonal-word.md). At a diagonal crossing we can mark the
letter by another integer from the two legs of the same triangle.
This integer is invariant under the half-turn swap.

## The lift

On the open strip a<b<a+1 put A=γ(a), B=γ(b) and

    S(a,b) = (ρ(A+i(B−A)), ρ(B+i(B−A))).

Choose a continuous argument Θ of this nonzero vector in quarter
turns. Write Θ(a+1,b+1)=Θ(a,b)+4M. At a diagonal contact name the
acute vertices A,Q and the right vertex B, ordered so that

    Q=B+i(B−A),     P=A+i(B−A).

Thus A is the first acute vertex in an H contact, the second in
a G contact. P is the missing corner. Take any a for A and lift
b for B and c for Q so a<b<a+1 and b<c<b+1. In particular c
may exceed a+1. Direct substitution gives

    S(a,b)=(ρ(P),0),        S(b,c)=(0,ρ(P)).
    n = (Θ(b,c)−Θ(a,b)−1)/4 ∈ ℤ.

A different lift of A shifts the three parameters by the same
integer. It adds the same multiple of 4M to both angles. Changing
the angle lift also adds a common constant. The integer n is
therefore well defined. It is locally constant on the contact
set since the three vertices are distinct and the parameter
choices are locally continuous. Reversing the ordered diagonal
and swapping G and H retains the very same ordered triangle,
so it retains n. Hence n modulo two is an admissible refinement
of the half-turn word. Any finite partition of the integers
works. At a single compact slab one may also keep n itself
since only finitely many values occur there.

In particular the signed crossing sum of any such marked G letter
must equal that of the partner H letter, even without computing
a reduced word. This follows from the half-turn symmetry, or
by transporting its localized scalar degree continuously from
h to 1−h and then exchanging the endpoints.

[SideIndex](../SquarePeg/SideIndex.lean) constructs a continuous angle
with a fixed integer increment on the whole strip from the nonzero
side map. It proves the rotation of the two residuals and continuity
of the integer label on any parametrized contact family with continuous
strip coordinates. Lean uses radians. The triangle extraction, global
partner equality and calculations below use paper arguments.

## Local computation when the complement is regular

Suppose a local spiral window is completed to a Jordan curve regular
outside the pivot. For numerical labels use the oriented parametrization
traversing the model in increasing order and the left-positive side.
On a small gap the regular portions contribute no diagonal letters.
For the side angle use two local paths. The first has ordered side
parameters s,s+g and starts in quadrant one, the second has ordered
parameters s,s+1−g and starts in quadrant three. Here g>0 is
sufficiently small. Use an initial s in a fixed regular collar before
the pivot. Normalize Θ so the two initial angles are respectively
in (0,1) and (2+4j,3+4j) for some integer j, independent of g
on this small range. These quadrant protections follow by the local
regular graph argument. The angle shift when passing around the
whole circle on either path is 4M, so the local computation on the
first path determines M. This uses only the hypothetical square
exclusion on the completion.

For a triangle whose three parameters are in the small lifted
window, write a₀,b₀,c₀ for those local parameters in the physical
order A,B,Q just specified. For a leg with local parameters x,y,
use the forward path at gap |y−x| if y>x and the backward path
at that gap otherwise. Let Φ(x,y) be its angle, evaluated at
s=x, with initial values normalized to (0,1) and (2,3) on the
respective paths. Then

    n = (Φ(b₀,c₀)−Φ(a₀,b₀)−1)/4
        + j ([c₀<b₀]−[b₀<a₀]) + M [b₀<a₀].

Indeed b=b₀+[b₀<a₀] for a=a₀. The last term is required even
though adding a period to one parameter does not change a physical
point. The second leg must start at the lift of B reached by
the first. The paths for different local leg gaps are coherent
because of the regular collar. In the homogeneous spiral model
one may thus evaluate each by a positive rescaling to unit gap,
with the normalization set in the regular tail of that path.

Testing n modulo two only requires the two possible parities
of j. If neither admits the partner identity, no regular completion
can avoid a square. The square has to involve points outside the
model arms whenever the diagonal enumeration also excludes a
simultaneous zero there.

## A vertical-offset identity at a regular cut

Use the notation of the relative side angles. Suppose Γ is square-free
and has a regular C¹ parameter neighborhood. Normalize Θ at one fixed
parameter there, so that for all sufficiently small g the initial
angles of S(s,s+g) and S(s,s+1−g) lie respectively in

    (0,1),    (2+4j,3+4j).

Then

    M (1+2j−M) = 0.

In particular the odd side winding under square exclusion forces
j=(M−1)/2. This result does not require the rest of the curve to
have any regular points.

### Count in a short triangle chart

Cut the parameter circle at the regular parameter, using its lift
as the beginning of a unit interval. For a sufficiently short
triangle use the local parameters a,b,c of A,B,Q in that interval,
with Q=B+i(B−A). In this argument keep only missing-positive
triangles. Write ε=sign(b−a), η=sign(c−b), and denote by K₁,K₂
the integers such that the two side angles at the contact are

    Θ(a,b+[ε<0]) = 4K₁,       Θ(b,c+[η<0]) = 1+4K₂.

All these labels are locally constant on the triangles in this
chart. The relative integer is n=K₂−K₁+M[ε<0].

At |b−a|=g fixed small, give a clopen triangle selection weight
ε times its signed scalar crossing degree of the second coordinate
of S(a,b+[ε<0]) as a increases. Equivalently use η times the
first-coordinate degree of S(b,c+[η<0]) as b increases, now
at |c−b|=g, keeping the same selection by labels. In particular
we can sum either weight against K₁, K₂ or n.

Here is the justification of that equivalence. In the three local
parameters take the two real equations represented by

    F = Q−B−i(B−A) = i(A−B−i(Q−B)).

Adjoin one last equation interpolating from |b−a|−g to |c−b|−g.
Fix a chart of triples of span less than a sufficiently small
constant around the parameter diagonal. At zeros of these equations
at least one of the two parameter gaps is at most g. Hence the
corresponding leg is uniformly small, so both legs are small and
all three parameters are close modulo one. Near the regular cut
a common narrow graph excludes every right triangle, so the triples
lie strictly away from the cut and from the chosen outer span
bound for all sufficiently small g. At fixed g no two parameters
can converge together at a limiting root since this would force
collapse of all three and both gaps zero. Thus the selected roots
remain compact in the chart. Square exclusion protects the missing
sign. Each discrete label in use has finite image on the compact
root set of this homotopy and can be localized by excision.

For the first gap use coordinates (a,c,|b−a|), for the second
(b,a,|c−b|). Their Jacobian signs relative to (a,b,c) are −ε
and −η. Eliminating the gap leaves the degree of the difference
between an actual point and a prediction in variables (prediction
parameter, actual parameter), up to an orientation preserving
complex factor. This is the scalar crossing degree. Indeed at
each actual root the second parameter is uniquely determined
by the first. Isolate a compact clopen selection by intervals
of the first parameter with endpoints off the roots, then extend
the second parameter to the full circle by excision within each
interval. Such intervals exist by compact separation, as every
intersection at a sufficiently small first gap belongs to the
short chart. For any given pair of labels one restricts to
neighborhoods retaining exactly that selection. Cutting the
second circle off the short chart, the two cut edges cancel.
The side at the right endpoint is traversed in increasing actual
parameter, so the boundary winding equals the index of Γ at the
right prediction minus the index at the left prediction. This
is the difference of the left-side indicators even if the left
domain is exterior. The two common minus signs cancel on comparing
the three-dimensional degrees. This proves the weight rule.

### The sum

The weighted sum of n is zero. Indeed transport the second
coordinate crossing count with positive first coordinate,
localized by n, on the **whole** circle of starts from gap g
to gap 1−g. There is no simultaneous zero and n is intrinsic
on these contacts even when the triangle is no longer small.
Each clopen degree is unchanged. The two endpoint counts are
exactly those for ε=1 and ε=−1 before their weighting.

It remains to evaluate the three terms of n using their own
convenient cuts. At levels 4k, the positive phase crossing is a
positive crossing of the second residual. At 1+4k it is a
negative crossing of the first residual. Count either in the
lift from the regular seam to that seam one period later. The
signed number at a level is determined by the endpoint values,
regardless of intermediate oscillations. Thus for ε=1 the sum
of K₁ with weights equals M(M+1)/2. For ε=−1 it equals
−M(M+1)/2−jM. For η=1 the weighted sum of K₂ equals
−M(M−1)/2. For η=−1 it equals M(M+1)/2+jM. These formulas
also hold for negative M by reversing the indicated level sums.
Finally the weighted number with ε=−1 is −M. Substitution gives

    0 = (M+jM) − (−jM) − M²,

as claimed.

## Half pitch passes the two word tests

Use the [spiral arms](2026-12-16-c4-spiral-degrees.md) with δ=4π/5 and k log√2=σπ/2, σ=±1.
Each model has no square on the two arms and has signed side jump
−1 at the pivot. Nevertheless both word tests are satisfied, even
recording the missing sign and the three integer arc windings on
every triangle. The calculation concerns the germ. It gives no
square-free Jordan completion. In particular the tests on different
chord representations here are separate, without a label relating
their angle lifts.

Use the [diagonal enumeration](2026-12-16-c4-diagonal-word.md) with z=a exp(i(σπt/2+gδ [h<0])),
a=2^(−t/2), and the new k in T and every polar lift. For a prediction
x=w(u+vz) its derivative is now

    dT(x)/dt = −(σπ/2)(k+1/k) Im(vz conj u) / |u+vz|²,

so the crossing sign convention does not change. For the side
probes at gap ε=±1 write X=γ(s), Y=γ(s+ε). Before putting the larger
endpoint first, the coefficients of X,Y are (1−i,i) and (−i,1+i)
respectively. X is larger exactly for gε<0. At ε=−1 add one to
the starting parameter from the positive unit-gap formula, which
does not change its derivative. The predicted parameter lies strictly
between the endpoints by the same test ha<gj|x|<1. This gives color
r for positive gap and a for negative gap. Outside, the colors are
reversed.

For both side and diagonal tests the limiting phases T(wu) stay
at distance at least π/20 modulo 2π from both arm phases. Indeed
the increments from α,β are π/4−σπ/2, −π/4−σπ/2, and those
from 1±i and ±i are ±π/4+σπ/2 and ±π/2 respectively. With t≥16
one has |vz/u|≤√2/256 and |k|<5, so the perturbation of a phase
lift is at most 6√2/(256−√2)<π/20. This also covers one endpoint
at the pivot. The finite interval check treats ties and checks strict
other signs as before.

For the three windings use the same nearest-integer rule with
geometric (A,B,C) ordered counterclockwise. The right vertex is A.
In the diagonal calculation set (A,B,C)=(x,X,Y) for G and (x,Y,X)
for H. In the side calculation set (A,B,C)=(X,Y,x) for the first
prediction and (Y,x,X) for the second. Here x denotes the actual
hit point. The principal angles are π/2,π/4,π/4 respectively.
Negate the three turns before rounding for GI or HO in the
diagonal calculation and for color r on the side.

For **each** pitch sign the [interval check](../tests/test_spiral_degrees.py)
`test_half_pitch` gives the following counts and based reductions
in the [side word notation](2026-12-16-c4-side-word.md). Every surviving letter has vector (0,0,0).

| probe | crossings | reduced word |
| --- | ---: | --- |
| diagonal, gap +1 | 36 | empty |
| side, gap +1 | 38 | −y+a −x−a +y−a +x+a |
| side, gap −1 | 34 | +y−a +x+a −y+a −x−a |

The complete diagonal enumeration excludes a simultaneous zero,
hence a square anywhere on the arms by rescaling. The two side
words are cyclic rotations. The forward word traverses the four
sign quadrants once clockwise, so J_S=−1. By the [signed window
identity](2026-12-16-c4-window-jump.md) the combined actual-sign degrees are D₋=1, D₊=−1.
The model does not satisfy strict reversal on all incident axes.
For example αE and βE are both left for σ=1.

### Matching the side lifts to the diagonal crossings

Now assume the oriented germ has a square-free Jordan completion
regular away from the pivot. Apply the relative angle label from
the two successive sides. Use X,Y for the diagonal endpoints, B for
the right vertex and (A,Q)=(X,Y) for an H hit, (Y,X) for a G hit.
These letters in this calculation refer to the path A,B,Q, so the
right vertex here is B. Use real parameters a,b,q in the local
window for these points before adding any periods.

The signed crossing totals after imposing even relative label and
negative other residual are as follows. The offset j is measured
in full turns of the backward side lift relative to the forward one.

| σ | j modulo 2 | GO | HI |
| --- | --- | ---: | ---: |
| +1 | 0 | −2 | 0 |
| +1 | 1 | 2 | 0 |
| −1 | 0 | 2 | 0 |
| −1 | 1 | −2 | 0 |

Thus the partner equality already fails at the level of signed
sums with this extra label. Here are the details for computing it.

For each side direction keep the unreduced list, using angle units
of quarter turns. Fix the incoming sector (0,1) for positive gap,
and start the negative gap computation in (2,3), leaving the offset
4j to add later. For a current sector (d,d+1), the lift at a first
coordinate crossing is its odd endpoint, and at a second coordinate
crossing its even endpoint. Move into the adjacent sector. This
uniquely determines every angle and gives net change −4 in both
directions. A common choice of sector at the window's incoming
cut works for every sufficiently short gap of a given direction,
since at that cut the signs are strict uniformly for small gaps.
Dilation identifies the ordered crossing lists with those at gap
+1 or −1, with the quadrant rule unchanged even if the magnitudes
of the signed distances change. The regular complement contributes
no further crossings, so the angle lift gains −4 when its start
advances by one period at fixed gap.

To match one diagonal hit to the two lists, work in unit diagonal
gap, with endpoint parameters s and s+1. If m is the certified
squared modulus of the hit after normalizing the larger endpoint
radius to one, its parameter b in unit gap is

    b = (arm sign) √m / (1−ha₀),

where a₀=2^(−t/2) denotes the smaller endpoint radius in that
normalization. Enclose √m on the integer grid by rounding down at
the lower endpoint and up at the upper, using integer square roots.
For an ordered pair of those parameters v,w, its signed unit side
gap is sign(w−v) and its rescaled start is v/|w−v|. The checker
requires that the gap sign is strict and the interval for the
start intersects exactly one crossing interval in that side list.
Existence follows because A,B has its second prediction at Q
and B,Q has its first at A. The code also
checks these coordinates and the other sign. Write θ,φ for
the two angles read in order before the backward offset is added.

Set b₁=[b<a], b₂=[q<b]. To lift both gaps into (0,1), the start
of the second side must advance by b₁ periods. The relative index
therefore equals

    (φ − 4b₁ − θ − 1)/4 + j(b₂−b₁).

The table sums diagonal crossing exponents with this integer even.
For GO exactly one side is backward, so increasing j by one
interchanges parity. For HI neither side is backward. This also
explains why no estimate on the absolute offset is required.

## Finite mixtures of the two pitches

Here is a common application of the [side word](2026-12-16-c4-side-word.md), the diagonal relative
label and the interval computations. Use the following model names.
In each row allow either sign of k independently at each germ.

| type | absolute pitch times log√2 | opening δ |
| --- | --- | --- |
| M | π | 4π/5 |
| M̄ | π | 6π/5 |
| N | π | π |
| H | π/2 | 4π/5 |
| H̄ | π/2 | 6π/5 |

The letters H and H̄ in the type column refer to models. We use
GO and HI below for the diagonal probes, independently of these
names.

**Corollary.** A Jordan curve regular C¹ except at finitely many
ordinary corners and a nonempty finite mixture of the ten models
has an inscribed square. Use the germ hypotheses of the side
word argument, including its allowed o(|t|) errors with derivative
o(1). Each of the ten parameter choices may vary in a sufficiently
small open neighborhood.

Suppose otherwise. Use signed distance positive on the left.
The regular parts and ordinary corners contribute empty side
words, as in the side computation. In the quotient retaining
only positive missing sign and color a, type H gives the same
pair of words as N, and H̄ gives the identity in both directions.
Indeed H gives precisely the four-letter a block of N, and H̄
precisely its r block, by the reversal rule. Thus the positive
quotient length obstruction still applies to any mixture
containing M. Reversal of the entire parameter and use of the
new left side treats any mixture containing M̄.

In the remaining cases write the four forward and backward
blocks as

    U  = −x+r −y−r +x−r +y+r     V  = −y+a −x−a +y−a +x+a
    U′ = +x−r +y+r −x+r −y−r     V′ = +y−a +x+a −y+a −x−a.

Each N contributes both blocks in some order, H contributes V
and H̄ contributes U, with corresponding primed blocks backward.
All cyclic joins are reduced. If both U and V occur, somewhere a
V is followed by U. Thus **+x+a −x+r** occurs forward, whereas
**+x+a** is always followed by **−y+a** backward. This violates
the cylinder rule.

Only pure H or pure H̄ remains. Reverse the whole parameter if
necessary to get H alone. Let m be the global side winding in
turns, so that the side argument in quarter turns gains 4m per
period. This integer is odd by the [global side winding theorem](2026-12-15-c4-shared-vertices.md)
(Hugelmeyer, Lemma 1).
Reversing the parameter changes its sign and preserves oddness.
The V word gives local winding −1, and the regular portions and
ordinary corners contribute zero. Consequently m=−N₀ where
N₀ is the number of half-pitch germs, which must be odd.

### Coherence on separate windows

For each window use the incoming regular cut to normalize the
forward and backward angle paths into (0,1) and (2,3), in
quarter turns. Relative to these paths the global lift has
offsets 4i and 4(i+j) for some integers i,j. Both offsets are
fixed at this cut for every sufficiently small gap by continuity
and strict regular signs. They can differ between windows. At
an actual diagonal contact, let a,b,q denote the local real
parameters of the ordered path from the first acute vertex
through the right vertex to the second acute vertex. If the
normalized angles of these two legs are θ,φ, write

    b₁=[b<a],    b₂=[q<b].

The second leg must start at b+b₁ in the forward strip. Hence
the relative label is

    (φ−θ−1)/4 + j(b₂−b₁) + m b₁.

The offset i cancels. For parity we can replace m by −1 in
every window simultaneously, even when there are other rough
arcs on the curve. This uses only the odd global winding.
The half-pitch table tests both local parities of j and gives

    signed even-label GO− total − signed even-label HI− total
        = 2 modulo 4

for each H germ, independently of j and of the sign of k.
In this formula the minus following each probe is the sign
of the missing vertex.

For regular compact portions the diagonal probes have opposite
strict signs at short forward gaps. Ordinary corners contribute
zero to the signed difference, including with the relative label.
Indeed deform the two-ray model opening to π. For the whole
deformation there is no square in the two rays and all tests
have regular tail signs on fixed sufficiently distant cuts.
Using the two normalized leg lifts throughout the deformation,
the displayed formula with arbitrary fixed j and odd m assigns
a locally constant integer to every diagonal contact. The
signed count of each of the two indicated classes is therefore
constant by excision and homotopy of the scalar degree. At π
there are no diagonal contacts.

The partner equality on the complete diagonal cylinder forces
the global signed difference to vanish. The local sum instead
equals 2N₀ modulo 4, a contradiction.

### Stability of the relative count

We give the extra details for using asymptotic germs and open
parameter neighborhoods in this last step. On each half-pitch
model the two side paths at gaps ±1 and the diagonal path at
gap 1 have no simultaneous residual zero. For |s|≥100, the
same tail proof as for the side applies to the diagonal. Its
shifts from the first endpoint make angles ±π/4, while the
tangent spread is bounded by 5·11/89<π/4 since |k|<5.
All bounds persist in small neighborhoods of the model
parameters. Ordinary corners use uniform tail cuts during
their compact opening deformation.

On the compact normalized diagonal interval, the contact set
is compact and its three local parameters stay separated.
Indeed a contact cannot coincide with either endpoint and
the endpoints have gap one. Thus the two leg gaps have common
positive lower and finite upper bounds. The same bounds, with
slack, hold at all nearby contacts by compactness, including
for the rescaled asymptotic germs by the inverse bound from
the side proof. Take a compact normalized side interval large
enough to include every possible rescaled leg start, and
increase its left extent to reach the regular tail. The side
path normalized to leg gap one has a unique lift from that
tail in each of the two specified initial quadrants. These
lifts vary continuously with the model parameters. On the
rescaled asymptotic germs the corresponding normalized pairs
converge uniformly on this compact set, also for varying leg
gaps in the indicated bounds. The lift convergence follows
by a small principal-angle correction, with the same initial
quadrants. The regular tail signs between the local cut and
the compact normalized interval prevent any extra turns.
This applies regardless of which parts of the curve lie beyond
the two fixed cuts.

As a result, along any converging sequence of contacts the
angles used in the formula converge and the two inequalities
defining b₁,b₂ stabilize. For fixed parity of j and odd m,
the discrete parity label therefore agrees locally with the
model. The signed degree of each compact class persists by
excision, since the other diagonal residual stays strict at
every contact and no endpoint hit is possible. Equivalently
isolate the finitely many clopen contact classes in disjoint
interval neighborhoods with nonzero boundary values, then use
uniform convergence on their boundaries. This proves the
stability asserted above, without assuming transversality of
the perturbed contacts.

### What survives with arbitrary complementary arcs

An odd number of disjoint H windows on a putative square-free
curve already forces a signed difference congruent to 2 modulo
4 on the complementary paths at every sufficiently small fixed
diagonal gap. Otherwise the partner equality fails. The argument
does not require matching offsets j or regularity away from the
chosen windows. In particular some complementary path carries
a strict passage in one of the two distinct marked classes.
It need not involve the same chord as any of the other tests.

## Relative angle on the side word

The integer n from the two legs of a genuine triangle is also locally
constant on either **side** letter. In fact at a y hit the ordered
path from the first acute vertex through the right vertex to the
second acute vertex is (X,Y,Q). At an x hit it is (P,X,Y). The
other side necessarily gives the complementary letter of that same
triangle. Thus the normalized side paths have the same relative
label formula as before.

Keep only color a and positive missing sign. Use distinct free
generators x₀,x₁,y₀,y₁ according to the vanishing coordinate
and n modulo two. This is again a quotient of a graph as in the
cylinder rule, now with edge neighborhoods separated also by
the parity label.

**Computation.** For either half-pitch sign with δ=4π/5 and
each of the four choices of the parities of the local backward
offset j and global side winding m, the forward based reduced
length is **10** and the backward length is **2**. In all cases
the forward word starts with −y and ends with +x, ignoring
the subscripts at those two letters.

The check uses only the two side lists. For instance at a y hit,
the parameters (a,b,q) are (s,s+ε,t), where ε=±1 and t is the
certified parameter of the hit in the current unit gap. At an x
hit they are (t,s,s+ε). For each of the legs (u,v)=(a,b),(b,q),
identify the unique overlapping crossing interval in the list
of direction sign(v−u) at rescaled start u/|v−u|. Existence is
automatic from the triangle equations and rescaling. The check
requires uniqueness, and verifies the expected coordinate,
color and missing sign. With θ,φ the two angles read from
these lists in quarter turns, decorate by

    (φ−θ−1)/4 + m[b<a] + j([q<b]−[b<a])   modulo 2.

Cancel inverse pairs with the same decorated generator.
The function `side_relative` checks the lengths and end letters
using rational interval arithmetic for all parameter comparisons.
For a sample, at positive pitch with odd m and even j the two
reduced words are

    −y₀ +x₀ −y₀ +y₁ −x₀ +y₁ −x₀ +x₁ −y₀ +x₁
    +x₀ −y₀.

The stability proof for the relative label applies with the
roles of diagonal and side interchanged. On a compact side
interval the other leg gap stays in a compact positive range
at genuine hits, by injectivity, nondegeneracy and the inverse
bound. Both side paths have regular tails. The normalized lifts
therefore persist up to the two common offsets at each window
cut. The finite parity-marked edge classes keep their labels
at nearby hits by compactness. This argument needs no regularity
of the rest of the curve. Ordinary corners give empty decorated
words by the same deformation of the two-ray opening, holding
the two integer offsets fixed.

For a nonempty finite collection of these half-pitch windows the
forward words concatenate without cancellation, including at the
cyclic join. The backward total length is at most two per window.
Consequently there is no square-free regular completion, even
allowing ordinary corners. This proof of the pure half-pitch case
requires no global winding parity theorem. On any putative
square-free completion with arbitrary complementary arcs, at least
one complementary path on one of the two gaps must have a nonempty
decorated word at each sufficiently short span. It supplies a
strict crossing of color a and positive missing sign in one of
the two directions. The conclusion holds for every positive
number of windows and allows independent offsets j.

The mixed-model corollary concerns a rectifiable class, already covered
by existence results. The new constraints used here are the local
crossing counts that must be compensated elsewhere, including when the
complement has uncontrolled radial returns. They do not preclude such
compensation on all Jordan curves.
