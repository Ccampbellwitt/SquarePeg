# C4-G · Four open quarter arcs from the exterior degree

This paper-level consequence uses the hypotheses of
[physical opposite-side degree, §§1–2](https://github.com/Ccampbellwitt/SquarePeg/blob/9b6ccc01101b1286f3a0382e9b63e9b8689a0bc0/research/2026-12-14-c4-physical-opposite-degree-and-half-diagonal.md).
It supplies the two genuine far directions in the **opposite-exterior proper-degree branch**.
It need not apply to a minimizing triple continuum or to an arbitrary
exterior-sign family. C4 remains open.

## Hypotheses and ordered labels

Let Γ be the fixed hypothetical square-free Jordan curve with bounded
interior Ω. Assume the compact closure S of a connected oriented open
chord surface U has continuous ordered genuine endpoints A,B. Put

    M = (A+B)/2,   v = (A−B)/2,
    C = M + σ i v,   D = M − σ i v,

with one fixed sign σ. These formulas fix the labels even on the frontier
L = S minus U. A continuous labeling on connected U has constant sign
since v never vanishes there. On U both completions are strictly exterior.
At each noncollapsed point of L exactly one of C,D is genuine, denoted H,
and the other Q is strictly exterior. At collapse all four coincide.
The assignment of H to C or D may vary between frontier pieces.

For each p in Ω, write β(Z) = (Z−p)/|Z−p| and
w(Z) = 1/(1+dist(Z,Γ)). Assume the physical map

    w(C) β(C)^ε + w(D) β(D)^ε

has nonzero integer zero index I on U, where ε = ±1 is the chart sign.
The cited comparison obtains this from odd exterior degree. Only
nonvanishing is needed here. All phase directions exist since C,D are
outside Ω. The argument does not require a smooth frontier.

The same nonzero index holds when p is any continuous function of
the configuration on S with values in Ω. Contract it to a constant
in a disk chart of Ω. Throughout, the strict difference of weights
on the noncollapsed frontier prevents a zero there. At collapse the
two equal weighted directions add to a nonzero vector. Compactness
gives uniform isolation for the homotopy. A prescription only on L
also suffices, since its chart image lies in a smaller closed disk.
Extend the two coordinates by Tietze and project radially back to
that closed disk. In this version every distance below uses p at its
own witness. For a common bound one may take the minimum interior
clearance of the compact prescribed image.

## Twisting one ordered completion

Fix k = ±1 and γ = k i. Multiply only the D term by τ = γ^ε.
Rotate its coefficient from 1 to τ along the short unit arc. No boundary
zero occurs. At noncollapse the weights differ and at collapse the two
directions coincide while the coefficient never equals −1. Compactness
of S therefore keeps the zero set of the homotopy in a compact part of
U, so the index remains I.

Keep the twist and interpolate the weights linearly, separately to
|Z−p| and to 1/|Z−p|. Put z = C−p and u = D−p. For ε = 1 the two final
maps are

    z + γu,      1/conj(z) + γ/conj(u) = γ conj((z+γu)/(zu)).

For ε = −1 the two maps are their conjugates. The common zero condition
would be

    p = (C+γD)/(1+γ) = M + σ k v.

This is A for k = σ and B for k = −σ, impossible for an interior p.
Thus both final maps have index zero. Each interpolation must have
a frontier zero, since otherwise compactness and homotopy invariance
would preserve the nonzero index. Such a zero occurs strictly between
the endpoint times and cannot be collapsed.

At either frontier zero the directions obey β(C)/β(D) = −γ. The initial
weight of H exceeds that of Q. For the two interpolated weights to agree
at an interior time, the final weight of H must be strictly smaller.
Consequently the interpolation to distance forces |H−p| < |Q−p|,
and the one to reciprocal distance forces |Q−p| < |H−p|. These conclusions
are independent of which ordered completion is genuine.

## Which quarter is covered

The directions to C and D are perpendicular, so p lies on the original
circumcircle with diameter CD. The signed ratio β(C)/β(D) is constant
on each open semicircle cut out by C,D. Its value at A is −σ i and
at B is σ i, by direct substitution. Thus k = σ chooses the semicircle
through A and k = −σ the one through B. The chosen genuine endpoint
bisects its semicircle, and the nearer of C,D identifies the open quarter
containing p. The inequality is strict, excluding the bisector point.

For each p the four choices therefore give actual boundary triples in L
whose open minor arcs contain p, as follows.

| Ordered twist k | Distance weights | Reciprocal weights |
|---|---|---|
| σ | A to H | A to Q |
| −σ | B to H | B to Q |

Each column uses the genuine or missing status of the individual
witness. No common choice H=C on L is needed. For each of the four
arc types the union over L covers Ω. This is pointwise coverage and
does not select a continuous branch or impose a finite fiber count.

## Two far genuine rays in the missing-near cases

Use either reciprocal-weight witness. Denote its chosen endpoint by
X (A or B), the opposite genuine endpoint by Y, and put
x = |X−p|, y = |Q−p|, r = dist(p,Γ). Then x ≥ r and
y ≥ r + dist(Q,Γ), by a crossing of Γ along the segment from p to Q.
For circumradius R, rotate or reflect about the center so that X,Q,Y,H
have angles 0,π/2,π,3π/2. Write the angle of p as 2s with 0<s<π/4.
The chord lengths give

    x = 2R sin s,        y = 2R sin(π/4−s),
    |Y−p| = 2R cos s = x + √2 y,
    |H−p| = 2R sin(π/4+s) = √2 x + y.

The two rays to Y and H are separated by exactly π/4 by the inscribed
angle theorem. In particular for X=A the two far genuine points are
B,H, and for X=B they are A,H. The original square side obeys
|X−Q|² = x² + y² + √2 xy ≥ (2+√2)r². Let μ be the minimum missing
vertex clearance over all genuine triples on Γ with side at least
√(2+√2) r. The class is nonempty by this witness and compact by the
side cutoff, and square-freeness gives μ>0. Thus simultaneously

    |Y−p| ≥ (1+√2)r + √2 μ,       |H−p| ≥ (1+√2)r + μ.

A point p lacking such a pair rules out this proper exterior branch.
There is no uniform clearance as r tends to zero. The two witnesses
do not supply a fourth genuine contact. In particular the
[local cusp example](2026-12-14-c4-aligned-obstructions.md) concerns
an avoiding-loop obstruction and does not supply the proper exterior
index assumed here.
