#!/usr/bin/env python3
"""Pass 25 exact computational verification (rational arithmetic).

Chart bundle for the pass-23 polygon: the Reading.gap field is
false for this polygon.  With P = 1+i, R = 195/197 + 28i/197,
PR = (167/197, 223/197), the cross product
cross P (P*R) z = (z-P) * conj(z-P*R) has real part
(z-P).(z-P*R), a convex quadratic on each polygon segment.
Exact segmentwise minimization over the 30 segments of the
pass-23 polygon gives min Re cross = 67/349281 > 0, attained
at vertex B6.  Hence cross never vanishes on the curve and
its argument stays in (-pi/2, pi/2); since cross(R) =
cross(i) exactly, any continuous phase lift phi has
phi(r) = phi(c), contradicting Reading.gap (Lean:
SquarePeg/ChartBundle.lean, no_reading_of_re_pos).
Geometrically the curve never crosses segment P--P*R.
This is a computation on an explicit polygon, not a Lean
proof of the polygon data.
"""
from fractions import Fraction as F

Aprof = [(-4, -2), (-3, -1), (-1, -2), (0, 0), (1, 1), (3, 2),
         (F(1, 2), 3), (-2, 5), (-4, 5), (-2, 4)]
Bprof = [(3, -1), (1, -1), (-1, -2), (-2, 0), (0, 0), (-1, 1),
         (-3, 2), (F(1, 2), 3), (-2, 2), (0, 1)]
K = F(591, 2); eps = F(56, 197); diag = F(7, 591)
A = [(1 - F(a) / K, eps * F(p)) for p, a in Aprof]
B = [(-eps * F(p), 1 - F(h) / K) for p, h in Bprof]
verts = []
def add(th, pt, label): verts.append((F(th), (F(pt[0]), F(pt[1])), label))
add(0, (0, 0), 'd'); add(F(1, 100), (diag, -diag), 'diag+')
add(F(2, 100), (F(1, 2), F(-5, 4)), 'C1a')
add(F(3, 100), (F(51, 100), F(-1, 2)), 'C1c')
add(F(4, 100), (F(99, 100), F(43, 50)), 'C1d')
add(F(45, 1000), (F(101, 100), F(41, 50)), 'C1e')
for i in range(9): add(F(5, 100) + F(i, 30), A[i], f'A{i}')
add(F(41, 100), (F(11, 5), F(-13, 10)), 'C2a')
add(F(46, 100), (F(11, 5), F(11, 5)), 'C2b')
add(F(51, 100), (F(-6, 5), F(11, 5)), 'C2c')
for i in range(8): add(F(55, 100) + F(i, 30), B[i], f'B{i}')
add(F(82, 100), (F(1, 2), F(19, 20)), 'C3a')
add(F(86, 100), (F(1, 10), F(1, 2)), 'C3b')
add(F(90, 100), (F(-1, 2), F(-1, 2)), 'C3c')
add(F(96, 100), (-diag, diag), 'diag-')
assert len(verts) == 30

P = (F(1), F(1))
R = (F(195, 197), F(28, 197))
PR = (F(167, 197), F(223, 197))  # (1+i) * R

def cross(z):
    a = (z[0] - P[0], z[1] - P[1])
    b = (z[0] - PR[0], z[1] - PR[1])
    return (a[0] * b[0] + a[1] * b[1], a[1] * b[0] - a[0] * b[1])

print('cross(R) =', cross(R))
print('cross(i) =', cross((F(0), F(1))))
assert cross(R) == cross((F(0), F(1))) == (F(167, 197), F(-26, 197))

# Exact segmentwise minimum of Re cross(z) = (z-P).(z-PR),
# convex quadratic with unconstrained minimizer at midpoint
# of P and PR; project onto each segment, clamp to [0,1].
mid = ((P[0] + PR[0]) / 2, (P[1] + PR[1]) / 2)
verts2 = verts + [(F(1), (F(0), F(0)), 'd+1')]
best = None
for i in range(len(verts)):
    th0, p0, l0 = verts[i]
    th1, p1, l1 = verts2[i + 1]
    d = (p1[0] - p0[0], p1[1] - p0[1])
    dd = d[0] * d[0] + d[1] * d[1]
    t = ((mid[0] - p0[0]) * d[0] + (mid[1] - p0[1]) * d[1]) / dd
    t = max(F(0), min(F(1), t))
    z = (p0[0] + t * d[0], p0[1] + t * d[1])
    val = cross(z)[0]
    if best is None or val < best[0]:
        best = (val, l0, l1, t, z)
print('min Re cross =', best[0], '=', float(best[0]),
      'on segment', best[1], '->', best[2], 'at t =', best[3],
      'point', best[4])
assert best[0] == F(67, 349281) and best[0] > 0
assert best[2] == 'B6' and best[3] == 1
print('Re cross > 0 on whole polygon: Reading.gap is false '
      'for this polygon (phi(r) = phi(c) for any phase lift).')
