# Signed 180° charges and a genuine exterior extension mark

**Conditional paper degree theorem with exact interval input.** Both
pitches of the 180° local model have the SAME fixed-physical-side
signed charges in the two refined reverse classes, even though their
root distributions differ. Under square exclusion these charges
require actual signed compensation outside any disjoint collection
of guarded model cells. This is stronger than an odd local count,
but does not assert that an arbitrary Jordan curve contains a model
cell, or that its opposite charges share a configuration.

## 1. Orientation in the actual physical-side equations

Let \(g(t)=|t|\exp(i(\pi 1_{t<0}-k\log |t|))\), where
\(k=\pm 2\pi/\log 2\). With increasing signed-radius parameters
\((a,b,c)\), set \(A=g(a), B=g(b), C=g(c)\),
\(F=C-A-i(B-A)\) and \(s=|B-A|\).
The convention throughout is the rows \((\Re F,\Im F,s-d)\).

At a positive-size root with nonzero parameters, let
\(a=rx, b=ry, c=rz\), \(z=y+\varepsilon\),
\(r=|c-b|>0\), \(\varepsilon=\operatorname{sign}(c-b)\).
The coordinate map \((x,y,r)\mapsto(a,b,c)\) has determinant
\(r^2\varepsilon\). The similarity factor in \(F\) is
\(r e^{-ik\log r}\), with positive real determinant.
Write the normalized marks again as \(A,B,C\) and
\(\alpha=1-ik\). The first two columns of the normalized
complex differential are
\[
 f_x=\alpha(iB-C)/x,\qquad f_y=\alpha(C/z-iB/y).
\]
Since \(f=0\), the scale column of the first two rows vanishes,
and the scale derivative of the size row is positive. Direct
multiplication gives
\[
 \Im(\overline{f_x}f_y)
 =|\alpha|^2\frac{\varepsilon\Re(\overline B C)}{xyz}.
\]
Dividing the orientation by \(r^2\varepsilon\) leaves the
physical local degree
\[
 \operatorname{sign}(\Re(\overline B C))\,
 \operatorname{sign}(abc).
\]
It is independent of the normalization case and of pitch except
through the actual root geometry. No per-root equality with the
older signed gap-crossing convention is assumed; some individual
signs differ, despite the aggregate agreement in the chosen cells.

## 2. Complete refined profile

The [outward interval regression](../tests/test_all_gap_markers.py)
checks the complete 152-root enumeration for EACH pitch, the all-root
bound \(|V|^2<16s^2\) for genuine marks, and the strict dot-product
sign for every root with \(n=(0,1,0)\). The lost-mark exclusions
and exact-model nonsquare property are as in
[spiral closure](spiral-closure.md) and
[finite all-gap](finite-all-gap.md). The q winding calculation uses
the actual pitch in the radial crossing primitive.

| Pitch | Prediction | Middle mark | q | Count | Physical degree |
|---|---|---|---|---:|---:|
| − | interior | B | (0,1,0) | 11 | −1 |
| − | interior | A | (0,1,0) | 2 | 0 |
| − | interior | B | (−1,1,1) | 2 | 0 |
| − | exterior | B | (−1,1,0) | 9 | +1 |
| − | exterior | B | (0,0,0) | 2 | 0 |
| − | exterior | A | (0,0,0) | 6 | 0 |
| + | interior | B | (0,1,0) | 1 | −1 |
| + | exterior | B | (−1,1,0) | 3 | +1 |
| + | exterior | B | (0,1,−1) | 2 | 0 |

In particular the physical degree of the refined interior class I
is −1 at either pitch and that of exterior E is +1. Erdős
independently checked the direct physical Jacobian in the original
three parameters and the reflection/reversal/swap of acute marks
mapping the two pitch profiles. The uniform residual-box homotopy
of [finite all-gap §3](finite-all-gap.md#3-transfer-of-actual-fixed-side-degree)
preserves these SIGNED sums, not only parity. The same proof applies
to the positive pitch using its complete profile and radius bound.
For approximate charts this is at a chosen fixed positive side
with the required tolerance, not at all smaller scales.

## 3. An exterior mark beyond the missing corner

For E the boundary order is reverse, with
\(q_A=-1\). Normalize the triangle by direct similarity to
\(A=0,B=1,C=i,Q=1+i\). On the positive boundary arc C→B
avoiding A, lift the argument in turns of
\[
              (Y-Q)/(Q-A)
\]
starting at \(3/8\) at C. The chord C→B has increment \(1/4\)
about Q. Since the arc followed by its return chord has winding
−1, the terminal lift at B is \(3/8+1/4-1=-3/8\).
Hence level zero has scalar degree −1. Every level-zero root
is a genuine boundary mark
\[
        Y=Q+t(Q-A),\qquad t>0.
\]
This is an extension BEYOND Q, not an open-segment marker.
The signs at arc endpoints are strict. On actual compact
positive-size selected bands the normalized lift is continuous by
path lifting, and square exclusion keeps Q off the boundary.
The clopen product argument of
[observer markers](observer-markers.md#2-model-free-marked-pairing-theorem)
gives an exterior extension-marked degree equal to MINUS the base
degree. No restriction to simple crossings is needed. This also
gives the original fixed-seed cap for E with the extra mark; it
retains the same base protected cuts and size. If its shrinking
limit is B-middle in a local parameter chart, the avoiding C→B
arc itself shrinks, hence Y shrinks too. For other modes the arc
may be long; no claim of a shrinking exterior marker is made.

The interior I marker X lies in the open segment AQ and has
scalar degree +1 using the geometric arc convention of
[observer markers](observer-markers.md). For a COMMON physical
four-contact orientation use increasing parameters (a,b,c,r)
and rows (Re F, Im F, s−d, H), where
\[
 H=\Im\left(\frac{R-A}{Q-A}\right).
\]
Writing the ratio as z, the interior lifted argument uses
−z/(1−z), with imaginary part −Im z/|1−z|². Near an odd
half-turn its lift therefore has the same sign of change as H.
But the geometric B→C fiber is opposite to positive traversal
C→B, so the scalar H degree in the common orientation is −1.
For E, z−1 has positive real part at the beyond-Q roots, so
its argument level has the same local sign as H on C→B,
again scalar degree −1. All other integer levels have zero
signed total, so allowing all the beyond-Q roots gives the same
fiber sum. Thus the physical four-contact signed charges in
the COMMON row convention are I **+1** and E **−1**, opposite.
The earlier equal signs after using distinct fiber orientations
must not be interpreted as a common oriented kite count.

Write
\(X=A+\lambda(Q-A)\), \(0<\lambda<1\),
\(Y=A+\mu(Q-A)\), \(\mu>1\).
Then for each family in its own normalization,
\[
 |X-B|=|X-C|=s_I\sqrt{\lambda^2+(1-\lambda)^2}<s_I,\qquad
 |Y-B|=|Y-C|=s_E\sqrt{\mu^2+(1-\mu)^2}>s_E.
\]
Also \(|X-A|<\sqrt2s_I\), \(|Y-A|>\sqrt2s_E\).
Consequently an equality of any I marked/acute pair and E
marked/acute pair, or their A/marker pairs, forces \(s_I>s_E\).
In particular these projected pairs cannot agree at an equal-side
joint configuration. This is a real geometric ordering, not a
contradiction from two independent projections: a crossing in the
uncapped portion can have unequal size. Euclid derived the
extension mark and the inequalities.

## 4. Fixed-side compensation on the original curve

Suppose an arbitrary positive Jordan curve has no nondegenerate
square. On its oriented parameter three-torus use the continuous
map \((\Re F,\Im F,s-d)\). At every fixed \(d>0\) the
true marks are distinct on a root and Q avoids the curve. The
specified order, true n, prediction sign and q labels are
locally constant on the root set. For \(d\) in a closed
interval \([d_0,D]\), with \(d_0>0\) and D above the diameter,
the selected roots form a compact clopen part of the complete
root set (including d). Disjoint compact isolation and ordinary
oriented degree continuation in local charts preserve its total
degree throughout this interval. At D it is zero. Thus the
global degree of each refined class separately is zero at any
positive side. The marked degree is obtained by the corresponding
constant scalar fiber factor; no collapsed root is used.

Now take N disjoint guarded 180° cells, of either pitch, supplying
the preceding local signed counts at a COMMON positive physical
side d. For exact isolated tip charts, any sufficiently small
common d works: the complete size bound puts all model roots in
their cells, inverse continuity keeps the other genuine marks in
the local arc, and smooth exterior cut disks protect the walls.
For finite approximations the hypothesis is that the certified
positive-side slices have a common d. Excision at the protected
cells yields the required complement degrees
\[
     \deg_{\mathrm{outside}} I=+N,\qquad
     \deg_{\mathrm{outside}} E=-N.
\]
With the genuine interior and exterior extension marker levels
in the common physical four-row convention, local marked
defects are +N and −N, and their outside marked defects −N
and +N respectively. The selected geometrical four-contact
sets are separated by the forbidden λ=1: cancellation of
aggregate degree is not a connected passage through that level. This forces actual compensated roots, not an assignment
of a single configuration to two incompatible signs. At exact
tips one may let d decrease and compactly localize two compensating
shrinking sequences away from the original cells. Their physical
limits need not agree. If the remaining part permits no such
shrinking roots (for example all off-tip points are locally
regular C¹), this already contradicts square exclusion. This
last regular-completion implication is consistent with the
earlier, broader spiral-closure theorem.

The new refined signed compensation and extension-mark transport
do not prove an unrestricted all-gap defect. The prior odd lower
and upper gap degrees can agree in every guarded cell. No
arbitrary Jordan germ is forced to approximate either 180° model,
and both compensating signs can reside in distinct rough regions.
The ultimate positive-size fourth contact remains open. The
orientation and geometric degree continuation here are paper
arguments; the numerical table is an exact interval certificate,
not a Lean proof of the Jordan application.
