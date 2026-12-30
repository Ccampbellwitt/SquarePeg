"""Integer interval checks for the diagonal and side projections of R and the probes.

The probe uses only the opposite windings and order. Both signs at Q count.
"""
from spiral_intervals import ONE, S, add, cis, mul
from test_angle_lifts import around_q, prediction, theta
from test_quarter_rise import DEG
from test_spiral_closure import triangle_data
from test_spiral_degrees import roots

PROBE = (-1, 1, 0)
ZERO = (0, 0, 0)
R_Q = (0, 0, 1)


def reflected(v):
    return v[0], v[2], v[1]


def side_sign(a, b, c, opening, probe):
    # In the signed radial parameter all velocities share the same complex
    # factor 1-ik. The remaining factor is the signed unit direction.
    def velocity(p):
        x, y = cis(DEG*theta(p, opening))
        return x.scale(-p[1]), y.scale(-p[1])

    va, vb, vc = velocity(a), velocity(b), velocity(c)
    if probe:
        # Project to A,B and predict C=(1-i)A+iB.
        x, y = vc
        u, v = add(mul((ONE, -ONE), va), (-vb[1], vb[0]))
    else:
        # Project to C,A and predict B=(1+i)A-iC.
        x, y = vb
        u, v = add(mul((ONE, ONE), va), (vc[1], -vc[0]))
    return (x*v-y*u).sign()


def separated(intervals):
    ordered = sorted(intervals, key=lambda x: x.a)
    assert all(x.b < y.a for x, y in zip(ordered, ordered[1:]))


def check_model(num, opening, expected):
    anchors, lower, upper = [], [], []
    count = 0
    for start, j, inside, other, sign, b, a, c, hit in roots(num, 1, "diagonal"):
        count += 1
        # Check the three squared radii before any selection.
        assert min(a[0].a, b[0].a, c[0].a) > 0
        separated([a[0], b[0], c[0]])
        if bool(j) == inside:
            continue
        v, mid = triangle_data(start, j, inside, b, a, c, hit)
        n = tuple(int(i == mid)-k for i, k in enumerate(v))
        # Reversal gives the signed radial coordinates of A, B, C.
        x, y, z = -hit, -start-ONE.scale(j), -start-ONE.scale(1-j)
        # Reflection with reversed traversal sends (x,y,z) to (-x,-z,-y)
        # and swaps the last entries of both winding vectors.
        assert reflected(n) != PROBE or x.b < z.a
        if n == PROBE:
            assert x.b < y.a
            side = x * (y-x).inv()
            side_crossing = side_sign(a, b, c, opening, True)
            if j:
                assert x.b < y.a and y.b < z.a and z.a > 0
                assert side_crossing == sign
                lower.append((y * (z-y).inv(), side, sign))
            else:
                # At an upper diagonal hit the short gap is reversed.
                assert z.b < x.a and x.b < y.a
                assert side_crossing == -sign
                upper.append((z * (y-z).inv(), side, sign))
        elif n == ZERO and not other:
            angle, q2 = prediction(b, c, opening)
            q = (around_q(b, c, -90, angle, q2, opening),
                 around_q(c, a, 45, angle, q2, opening),
                 around_q(a, b, 45, angle, q2, opening))
            assert reflected(q) != R_Q
            if q != R_Q:
                continue
            assert j == 1 and y.b < z.a and z.b < x.a and z.b < 0
            assert b[1] == c[1] == 1
            assert a[0].b < c[0].a and c[0].b < b[0].a and b[0].b < q2.a
            turn = theta(c, opening)-theta(b, opening)
            assert 30*S < turn.a <= turn.b < 150*S
            assert side_sign(a, b, c, opening, False) == sign
            anchors.append((y * (z-y).inv(), z * (x-z).inv(), sign))

    assert (count, len(anchors), len(lower), len(upper)) == expected
    assert sum(k for _, _, k in anchors) == (1 if opening == 216 else -1)
    assert sum(k for _, _, k in lower) == sum(k for _, _, k in upper) == 0
    separated([d for d, _, _ in anchors + lower])
    separated([d for d, _, _ in upper])
    separated([s for _, s, _ in anchors + lower + upper])
    for diagonal, side, _ in anchors:
        assert all(diagonal.b < d.a for d, _, _ in lower)
        assert sum(k for _, s, k in lower if s.b < side.a) == 1
    print(opening, expected, "diagonal prefix 0, side prefix 1")


def test_double_projection():
    check_model(4, 216, (164, 9, 26, 2))
    check_model(13, 243, (154, 11, 22, 2))
    check_model(3, 252, (148, 11, 18, 2))


if __name__ == "__main__":
    test_double_projection()
