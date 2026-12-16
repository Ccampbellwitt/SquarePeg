# A half-turn obstruction on the full diagonal cylinder

**Paper theorem.** Let γ be an oriented Jordan parametrization of
period one and suppose there is no inscribed square. Define, for
s on the parameter circle and 0<h<1,

    B=γ(s),  C=γ(s+h),  A*=B+α(C−B),  Q*=B+β(C−B),
    α=(1+i)/2,  β=(1−i)/2,  G=ρ(A*),  H=ρ(Q*),

with ρ signed distance positive on the left. Give a zero of G or H
the label I if the corresponding right vertex is on the open forward
curve arc from B to C, and O otherwise. Use four letters GI, GO, HI,
HO. The label is locally constant on the zero set in the open cylinder
because the right vertex stays distinct from B,C there. Each letter
may also record the sign of the other residual.

On any fixed gap circle, read the letters in increasing s with exponent
+1 for a change from negative to positive of the designated residual,
−1 for the reverse. Use isolating intervals as below, so no finite
root or transversality hypothesis is imposed. Cancel adjacent inverses
including across the cut. The resulting cyclic word W is independent
of h up to cyclic rotation. Write τ for the involution interchanging
G and H and simultaneously interchanging I and O, retaining the
exponent and any recorded sign. Then

    W is empty or has even length 2m with W[j+m]=τ(W[j]) for all j.

In particular every letter occurs as often as its partner in the
reduced cyclic word, separately for each exponent. The assertion concerns individual occurrences after free reduction.

## Proof

For details of stability use a compact slab of positive gaps bounded
away from one. The zero sets with distinct letters are disjoint
compact sets, by square exclusion and local constancy. Choose pairwise
disjoint open neighborhoods of them in the slab. Choose ε>0 so
the closed ε-band of each residual is contained in the union of
the neighborhoods of its own letters. This is possible by compactness,
and we can use a common ε for both. Map the slab to a bouquet of
oriented circles indexed by the letters. Within the ε-band use the
corresponding circle with angle (residual+ε)/(2ε) in turns, based at
angle zero. Outside use the common base point. These rules give a
continuous map, including at both band edges.

At a fixed gap cut the parameter circle at a point outside both
bands, or shrink ε to allow that. If there is no point off both
zero sets, connectedness forces one residual identically zero with
a single label. Its word is empty since the map to the bouquet is
constant on that row. Otherwise separate the compact root sets on
the cut interval into finitely many disjoint isolating intervals
with nonzero endpoints, each meeting only one label inside its
neighborhood. One construction uses a finite interval cover with
closures in the disjoint neighborhoods, merging touching or overlapping
closures. The endpoints of the merged intervals lie outside the
open cover, hence off the roots. Shrink ε so all bands on this row
are inside the interiors of the resulting intervals. On each interval
the target circle has a real lift supplied by the clipped residual.
Its change in turns is half the difference of the endpoint signs.
This gives precisely the stated word. Shrinking ε through positive
values is a homotopy. The same reasoning applies to different
neighborhood systems by shrinking the bands into the intersections
of corresponding neighborhoods. Thus the free homotopy class of
the loop is intrinsic. It is constant across the slab. Free
homotopy classes in a bouquet are conjugacy classes in the free
group, represented uniquely by cyclically reduced words up to
cyclic rotation.

On h=1/2 advancing s by 1/2 swaps B,C and hence exchanges A*,Q*.
The forward arcs are complementary. Thus the second half reads
τ applied to the first, without reversing traversal or exponent.
One may cut off the bands and use paired isolating intervals
on this row, since an entirely zero row with one label is impossible
under the swap. Equivalently use symmetric neighborhoods on this
row. Thus the unreduced cyclic word is U τ(U). Reduce U internally
first. If the last letter of U cancels the first of τ(U), its
partner cancels at the other junction too. When U has length
one this cannot happen since τ changes the equation. For longer U
the two cancellations remove the two ends of U and their partners.
Repeating proves the assertion, including complete cancellation.

## Using local words

Suppose a Jordan curve has a neighborhood of each of finitely
many marked parameters on which the short-gap words are known
and the two residuals have strict ordinary signs near the ends.
On the compact complement suppose the curve is regular C¹ in
a neighborhood. There all sufficiently short diagonals have
G>0>H by a uniform local graph argument. The global word is obtained
by concatenating the local words in parameter order and reducing
cyclically, retaining the cuts when concatenating. If the symmetry
fails there is a square. The same criterion applies to any fixed
gap with a computed word, whether or not the parametrization has
any regular points.

For localization, if the fixed row has no simultaneous zero, and
its word fails the symmetry, there is a simultaneous zero at some
gap strictly above that row and at most 1/2 whenever the tested gap
is below 1/2. Indeed absence in the intervening closed slab is all
the proof uses. If local square exclusion holds near the marked
points and the rest is regular, every sufficiently small gap is
excluded uniformly, so the forced square cannot collapse.

## Computing the diagonal word at one isolated pivot

Take the exact [spiral arms](2026-12-16-c4-spiral-degrees.md), with
δ=4π/5, k log√2=−π, incoming E and outgoing F. This calculation
uses those arms only. It therefore applies in a sufficiently small
pivot window on any positively oriented completion traversing the arms
in the given order. Use the same local signed side convention as in
the certificate, so that T(z)=arg z+k log|z| modulo 2π belongs to
(0,δ) on the left. This convention is independent of the rest of
the completion. Indeed in a sufficiently small disk the oriented arms
divide the disk into the two open sectors in the untwisted coordinates.

Normalize the acute gap to one on the extended arms, with X=γ(s),
Y=γ(s+1). Positive parameter dilation by λ multiplies the plane by
λ exp(−ik log λ) and preserves T. Thus every normalized configuration
in a fixed bounded parameter range is in the pivot window at every
sufficiently small positive gap. Conversely the normalized enumeration
covers all real s, and the predicted points for actual tests in the
window lie in the local disk after shrinking the window and the upper
bound on gap. We test

    G at βX+αY,    H at αX+βY,     α=(1+i)/2,   β=(1−i)/2.

As in the local degree certificate, apply a second positive parameter
dilation so the larger endpoint radius is one. Write g for the sign
of the corresponding parameter, h=1 for two endpoints on one arm and
h=−1 for different arms. The endpoint parameters become g and gha,
with a=2^(−t/2), t≥0. The normalized positions in this order are
w,wz where

    w=exp(iδ [g<0]),   z=a exp(i(−πt+gδ [h<0])).

The larger endpoint is X exactly for g<0. Thus to test G take
(u,v)=(β,α) for g<0 and (α,β) otherwise. For H interchange
the coefficients. Test the point x=w(u+vz) and use the other
prediction q=w(v+uz). For each candidate arm j=±1 the test is

    T(x)=δ [j<0] modulo 2π.

At a root on arm j the predicted point has normalized parameter
j|x|. Label it I precisely for ha < gj |x| < 1, otherwise O.
Equality at either end is impossible for distinct endpoints. The
original unit-gap parameter and its direction are

    s=−1/(1−ha)  for g<0,    s=1/(1−ha)−1  for g>0,
    sign(dt/ds)=−gh.

For t≥16, |vz/u|≤1/256. The phase T(uw) differs from either arm
phase by at least π/20 modulo 2π, since multiplication by α or β
adds 5π/4 or 3π/4. The perturbation changes a lift of phase by
at most (1+|k|)/255 < 11/255 < π/20 by the logarithm series.
Hence this whole tail and a=0 (one endpoint at the pivot) have
no roots. The case t=0 for h=1 is the limit of coincident normalized
endpoints, corresponding to infinite |s|, and is discarded. For h=−1
it would be a tie between endpoint moduli. The certificate excludes
a root there.

Use the same rational interval operations as in the spiral certificate.
For x nonzero set

    Z=x exp(i((k/2)log|x|²−δ [j<0])).

The [interval recursion](../tests/test_spiral_degrees.py) in `test_diagonal_word` covers 0≤t≤16. Require a strictly positive lower
bound on |x|² before disposing of a cell. If Re Z<0 or Im Z has
strict sign, the cell has no roots. Otherwise, when Re Z>0 and
Im(vz conj u) has strict sign, arg Z in (−π/2,π/2) is strictly
monotone because

    dT(x)/dt = π(k+1/k) Im(vz conj u) / |u+vz|².

Indeed (1+ik)(−iπ+π/k)=π(k+1/k), which is negative real.
The two endpoint signs of Im Z now certify absence or a unique
crossing. On the first cell of h=1, j=g the known trivial root
at zero suffices to certify uniqueness under the same monotonicity
test. At an actual crossing, the sign of the change from right to
left in increasing s is

    j g h sign Im(vz conj u),

since T increasing crosses to the left at the F arm (j=1)
and to the right at the E arm (j=−1). The opposite prediction q
is tested by strict signs. It is on the left if sin T(q)>0 and
sin(T(q)−δ)<0. Either strict reverse inequality puts it on the
right since 0<δ<π.

For each accepted crossing, strict comparisons using squared radii
certify the I or O label. The code requires t strictly positive
there, |q|² strictly positive, and a certified other sign. Cells
with inconclusive tests are subdivided, with an assertion failure
if the depth bound is exceeded. Finally all accepted s intervals
are sorted and checked strictly disjoint, so the order is certified
even between different equations and arms. The finitely many
crossings lie in a bounded range of s. At the ends of the physical
window the residuals have the ordinary strict signs by the regular
graph argument.

There are 164 crossings. Write lowercase for a negative exponent.
Free reduction including the cut gives the following cyclic
representatives, with and without the sign of the other residual.

    HO+ go+ ho- HI- GO+ ho+ go- HO- hi- GO-
    HO go ho HI GO ho go HO hi GO

In particular HO occurs and GI is absent in the second reduced word.
Thus the half-turn symmetry fails even after forgetting the other
sign. This does not force a square on the arms. It forces a square
in any Jordan completion regular away from this one singular pivot,
using points outside the two-arm neighborhood.

**Comparison with ordered counts.** In the second word every single
letter has signed sum zero. For every two distinct letters the sum
of exponent products over ordered occurrences is also zero, as one
checks on these ten letters. But the analogous signed sum over
ordered triples GO, HO, HI is 1, while that for the partner triple
HI, GI, GO is zero. For distinct letters these sums are unchanged
by adjacent inverse cancellation, since terms involving the inserted
letter cancel in pairs. The single sums ensure cyclic invariance of
the pair sums, and the vanishing pair sums ensure cyclic invariance
of these triple sums, by moving one letter through the cut. Thus
in this alphabet using the order alone the new failure is already
visible at triples even though all distinct-letter pair sums vanish.

**An independent obstruction using one winding label.** The same
enumeration also proves that the two arms themselves have no square,
since every square supplies a unit-gap diagonal after positive
dilation, and every tested crossing has a strictly nonzero other
residual. This requires neither an approximation nor a generic choice.

At a genuine hit give the letter the additional label n, the winding
about the right vertex of the positive curve arc between the acute
endpoints avoiding that vertex, closed by its reverse chord. This
label is locally constant by the noncollinear triangle condition and
is unaffected by the half-turn involution, which exchanges the two
acute endpoints without changing the arc or its orientation.
It suffices to remember the sign of the other residual and this one
integer. The exact nonzero signed crossing totals are

| label | n | signed sum |
| --- | ---: | ---: |
| HO− | 0 | −1 |
| HO+ | 0 | 1 |
| HO+ | 1 | −1 |
| HO− | 1 | 1 |

In particular the signed totals of HO+ and its partner GI+ with n=0
differ. Signed totals survive free reduction and cyclic shift. Even
their parities here already preclude a square-free completion regular
off the pivot. This comparison uses extra geometric labels, so the
vanishing pair sums for the coarser alphabet do not apply.

To check n, first complete the sector by the increasing circular arc.
For the two test points X,Y set (B,C)=(X,Y) for G and (Y,X) for H.
Thus the geometric angle from B to C about the right vertex x is
+π/2. Use the base formula of the local degree certificate for
base(x,V), V=B,C. In this normalization θ_V is 0 or δ at the
larger endpoint, and −πt plus 0 or δ at the smaller endpoint,
according to its arm. The actual right-vertex parameter is j|x|.
When |V|<|x| use θ_x+jπ, where θ_x=−k log|x|+δ [j<0],
and when |V|>|x| use θ_V. The code checks these strict comparisons.
For GO or HI the positive arc avoiding x goes from B to C.
Thus n is the nearest integer to

    (base(x,C) − base(x,B) − π/2)/(2π)

for GO or HI, with the negative of that expression for GI or HO.
The certificate checks strict half-integer bounds at every hit.

For another positive completion sharing the oriented germ, the answer
is unchanged on sufficiently small triangles. Only the long arc can
change. The difference of the completions after canceling a common
open subarc about the pivot is a closed chain disjoint from a disk
about the pivot. Its winding is constant in the disk and zero there,
by testing at a point of the common local left side, where both full
curves have winding one. Hence it cannot change n at the nearby hit.

For the structure of a nonempty word that passes this test, see
[simultaneous ordered contacts](2026-12-16-c4-ordered-contacts.md).
The [relative label](2026-12-16-c4-side-index.md) can detect a failure
even when the entire diagonal word cancels with the arc windings retained.
