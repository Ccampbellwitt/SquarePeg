# Local gap switch with identical marked labels

**Status:** exact local-model obstruction and conditional algebraic square criterion;
not an arbitrary-Jordan-curve proof or a constructed connected gap-switch carrier.

The [model-free marked pairing](observer-markers.md) gives an extra genuine
boundary mark on an opposite arc. A surviving lower end can still return
to the same physical point P through the other cyclic gap wall. One might
try to forbid this by the marker's type, odd level, winding labels or
fraction along its segment. The following local example challenges that
argument.

## 1. Two configurations in the same germ

Put P=0 and use signed-radius arms
$$g(s)=|s|\exp(i(\delta\mathbf{1}_{s<0}+K\log|s|)),\qquad K=2\pi/\log2.$$
Take C to have radius 1, B radius $2^{-\tau/2}$, with angle
$-\pi\tau$ plus its arm offset. Take
$A=((1-i)B+(1+i)C)/2$, $Q=B+C-A$.
The ray equation for A is the imaginary part of
$A\exp(-iK\log|A|-i\delta\mathbf{1}_{A\text{ incoming}})$
equal to zero, with strictly positive real part.

The [outward interval test](../tests/test_marker_gap_switch.py) encloses
the following distinct roots. Signed-arm order is the order of signed
radii. The geometric orientation in each case is reverse, and Q is
interior to the local double-arm sector.

| Opening | Tau bracket | Signs A,B,C | Middle signed-radius mark |
|---|---|---|---|
| 144° | (0.80802017,0.80802019) | −,−,− | B |
| 144° | (3.10308434,3.10308436) | +,−,+ | A |
| 180° | (0.26876028,0.26876030) | −,−,− | B |
| 180° | (3.32024761,3.32024763) | +,−,+ | A |

At both ends for each opening the opposite-arc winding vector is
$n=q=(0,1,0)$, so the marker count vector is $(1,0,0)$.
For 180°, both A-segment marks have normalized odd lift level 1/2,
with segment fraction in (0.6070,0.6072) and (0.6517,0.6519)
respectively. In particular both fractions exceed 3/5. The local
square-free 180° germ is treated in [collapse-junction](collapse-junction.md).
Positive dilation combined with the corresponding spiral rotation
puts each configuration at arbitrarily small scale. The normalized
gap approaches opposite ends as appropriate: all three marks are
near P in one cyclic ordering, with different middle roles. The
two local configurations do not by themselves belong to the same
connected global continuation.

Thus neither the retained winding class, the marked segment label,
the odd-level label, nor the inequality lambda>1/2 excludes this
return. Retaining the original degree and connecting the actual
selected trajectories is essential. Euclid independently computed
the strict interval checks. The Python transcription is submitted for
CI verification; it was not run on the disconnected executor.

## 2. Complementary marked fractions

There is a different exact way to complete a square using a paired
A-segment mark X. Suppose two marked configurations have
$(B_1,X_1)=(C_2,X_2)=(U,V)$, with U≠V.
Write $a=A_1-U$, $b=A_2-U$, and let the respective marker fractions
along the open A-to-Q segments be lambda and mu. Their equations are
$$V-U=(1-\lambda(1+i))a=(1-\mu(1-i))b.$$
If additionally lambda+mu=1, the second complex denominator equals i
times the first; the first cannot vanish for real lambda. Hence
$b=-ia$, so $A_2=Q_1$, $B_2=C_1$, and the four vertices
$U,U-ia,U+(1-i)a,U+a$ are genuine and distinct, with nonzero side
because U≠V. The new [Lean algebra](../SquarePeg/MarkerComplement.lean)
states these implications, subject to CI. Finding the required
common pair and complementary fraction on actual positive-size
connected families remains open. A planar projected crossing alone
does not impose the third coordinate lambda+mu=1.


## 3. Stronger marker protection

The [sharp empty-disk bound](diagonal-marker-disk.md) protects
an A-type diagonal mark at small sides even with fractions
arbitrarily close to the ends. It gives further conditional
same-point gap-switch exclusions for reverse interior configurations
with two protected true endpoints, or a protected A and BQ marker.
The exact same-label 180° local pair evades these conditions,
and a side marker has no uniform small-side disk protection.
The previous interval regression passed Python CI and the
complementary-fraction theorem compiled in Lean; the full
axiom audit and new disk declarations remain pending.


## 4. All-gap degree rather than pointwise labels

[All-gap charge](all-gap-charge.md) proves a model-free sufficient
criterion: a nonzero difference between the two small-gap-end
degrees in a protected cell forces a distinct shrinking point,
by a cap with no cyclic gap wall. For an EXACT negative-pitch
180° germ the full interval enumeration gives odd AQ degree in
the fixed q=(0,1,0) class over both gap roles (11 middle B and
2 middle A). Thus the local pair of §1 cannot absorb the whole
charge at the same point. A merely limiting/folded model need
not have this exact charge. The split BQ long-arc criterion is
another sufficient condition, but its two split counts are zero
on all 13 selected middle-B roots in this exact model. New exact
regression passed locally; the scalar Lean consequence awaits CI.
Distinct-point escape is not fourth contact.
