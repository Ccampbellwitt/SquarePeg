"""Exact Z[sqrt(3)] certificates for the split-lobe PL polygon (pass 49).

Mirrors the `decide` certificates in SquarePeg/SplitLobe.lean:
supporting-line separation of nonadjacent segments, adjacent
determinants, prediction avoidance, cross-product imaginary signs,
and segment resultants.  All arithmetic is exact integer arithmetic
in Z[sqrt(3)]; no floating point is used for any check.
"""
from fractions import Fraction

# Scaled-by-20 vertices as ((a, b), (c, d)) meaning
# ((a + b*sqrt3)/20, (c + d*sqrt3)/20).
VZ = [
    ((0, 0), (0, 0)), ((-5, 0), (0, 5)), ((20, 0), (0, 0)),
    ((0, 5), (5, 0)), ((10, 0), (0, 10)), ((11, 0), (23, 0)),
    ((-2, 0), (36, 0)), ((-17, 0), (24, 0)), ((0, 0), (20, 0)),
    ((0, -10), (10, 0)), ((-30, 0), (16, 0)), ((-30, 0), (-10, 0)),
    ((-14, 0), (-7, 0)), ((12, 0), (-16, 0)), ((32, 0), (-7, 0)),
    ((32, 0), (32, 0)), ((15, 0), (32, 0)), ((12, 0), (22, 0)),
    ((18, 0), (11, 0)), ((25, 0), (2, 0)), ((25, 0), (-9, 0)),
    ((0, 0), (0, 0)),
]
TAU = [Fraction(0), Fraction(3, 20), Fraction(3, 10), Fraction(2, 5),
       Fraction(1, 2), Fraction(53, 100), Fraction(14, 25),
       Fraction(29, 50), Fraction(3, 5), Fraction(7, 10),
       Fraction(37, 50), Fraction(39, 50), Fraction(41, 50),
       Fraction(21, 25), Fraction(43, 50), Fraction(89, 100),
       Fraction(23, 25), Fraction(47, 50), Fraction(24, 25),
       Fraction(97, 100), Fraction(49, 50), Fraction(1)]


def zadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def zsub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def zmul(a, b):
    return (a[0] * b[0] + 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def zsign(q):
    a, b = q
    if a == 0 and b == 0:
        return 0
    if b == 0:
        return 1 if a > 0 else -1
    if a == 0:
        return 1 if b > 0 else -1
    if (a > 0) == (b > 0):
        return 1 if a > 0 else -1
    # Opposite signs: compare a^2 with 3 b^2.
    if a * a == 3 * b * b:
        return 0
    return (1 if a > 0 else -1) if a * a > 3 * b * b else (1 if b > 0 else -1)


def psub(p, q):
    return (zsub(p[0], q[0]), zsub(p[1], q[1]))


def det_z(u, v):
    return zsub(zmul(u[0], v[1]), zmul(u[1], v[0]))


def sep_ok(i, j):
    s1 = zsign(det_z(psub(VZ[i + 1], VZ[i]), psub(VZ[j], VZ[i])))
    s2 = zsign(det_z(psub(VZ[i + 1], VZ[i]), psub(VZ[j + 1], VZ[i])))
    s3 = zsign(det_z(psub(VZ[j + 1], VZ[j]), psub(VZ[i], VZ[j])))
    s4 = zsign(det_z(psub(VZ[j + 1], VZ[j]), psub(VZ[i + 1], VZ[j])))
    return (s1 == s2 and s1 != 0) or (s3 == s4 and s3 != 0)


def im_z(p):
    return (-p[0][0] + 3 * p[0][1] + p[1][0] + 3 * p[1][1],
            p[0][0] - p[0][1] + p[1][0] + p[1][1] - 40)


def re_z(p):
    return zadd(zmul(zsub(p[0], (20, 0)), zsub(p[0], (10, -10))),
                zmul(zsub(p[1], (20, 0)), zsub(p[1], (10, 10))))


def re_polar_z(p, q):
    return zadd(
        zsub(zmul(p[0], q[0]), zmul((15, -5), zadd(p[0], q[0]))),
        zsub(zmul(p[1], q[1]), zmul((15, 5), zadd(p[1], q[1]))))


def resultant_z(i):
    l0, l1 = im_z(VZ[i]), im_z(VZ[i + 1])
    q0, q1 = re_z(VZ[i]), re_z(VZ[i + 1])
    q01 = zadd(re_polar_z(VZ[i], VZ[i + 1]), (400, 0))
    return zsub(zadd(zmul(zmul(l1, l1), q0), zmul(zmul(l0, l0), q1)),
                zmul((2, 0), zmul(zmul(l0, l1), q01)))


def main():
    assert all(TAU[i] < TAU[i + 1] for i in range(21))
    # Marks: V4 = R, V8 = i, V0 = V21 = 0 (scaled coordinates).
    assert VZ[4] == ((10, 0), (0, 10)) and VZ[8] == ((0, 0), (20, 0))
    assert VZ[0] == VZ[21] == ((0, 0), (0, 0))
    assert TAU[4] == Fraction(1, 2) and TAU[8] == Fraction(3, 5)
    # Nonadjacent segment separation.
    bad = [(i, j) for i in range(21) for j in range(21)
           if j > i + 1 and not (i == 0 and j == 20) and not sep_ok(i, j)]
    assert not bad, bad
    # Adjacent determinants nonzero; wrap determinant nonzero.
    for i in range(19):
        assert zsign(det_z(psub(VZ[i + 1], VZ[i]),
                           psub(VZ[i + 2], VZ[i]))) != 0
    assert zsign(det_z(psub(VZ[21], VZ[20]), psub(VZ[1], VZ[20]))) != 0
    # Segment endpoints distinct.
    for i in range(21):
        assert VZ[i] != VZ[i + 1]
    # Predictions P = (1,1), P*R avoid every segment supporting line.
    for p in [((20, 0), (20, 0)), ((10, -10), (10, 10))]:
        for i in range(21):
            assert zsign(det_z(psub(VZ[i + 1], VZ[i]),
                               psub(p, VZ[i]))) != 0
    # Cross imaginary signs at vertices 0..20.
    signs = [zsign(im_z(VZ[i])) for i in range(21)]
    assert signs == [-1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1,
                     -1, -1, -1, -1, 1, 1, -1, -1, -1, -1], signs
    # Resultant signs at the four imaginary-zero segments.
    assert zsign(resultant_z(4)) == -1   # gap contact, re < 0
    assert zsign(resultant_z(6)) == 1    # gap arc zero, re > 0
    assert zsign(resultant_z(14)) == 1   # far arc zero, re > 0
    assert zsign(resultant_z(16)) == -1  # far contact, re < 0
    print("split-lobe PL certificates: all exact checks passed")
    print("vertex imCross signs:", signs)
    print("resultant signs seg 4/6/14/16:",
          [zsign(resultant_z(i)) for i in (4, 6, 14, 16)])


if __name__ == "__main__":
    main()
