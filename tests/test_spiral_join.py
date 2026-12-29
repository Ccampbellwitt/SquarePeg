"""A 216-degree spiral tip with unrestricted Jordan joining arc in a radius 3/2 cap.

The supporting proof uses only the integer interval bounds below.  The two
tests certify the forbidden rays and a continuous family of right triangles
with one vertex free on the joining arc.  Units are normalized by the
common terminal radius of the arms.
"""
from spiral_intervals import HALF_K, LOG2, ONE, PI, R, S, add, cis, mul, norm, phase, radius

DELTA = PI.scale(6, 5)
DEG = PI.scale(1, 180)


def triangle(a, alpha, theta):
    """A at radius exp(-a) with phase alpha, B at unit radius and angle theta."""
    A = mul((radius(a.scale(2) * LOG2.inv()), R(0)), cis(alpha + a * HALF_K.scale(2)))
    B = cis(theta)
    leg = add(B, (-A[0], -A[1]))
    rotated = -leg[1], leg[0]
    return A, add(A, rotated), add(B, rotated), leg


def in_arc(v, lo, hi):
    """Argument of nonzero v strictly between lo and hi degrees, span < 180."""
    assert 0 < hi - lo < 180
    assert mul(v, cis(DEG.scale(-lo)))[1].a > 0
    assert mul(v, cis(DEG.scale(-hi)))[1].b < 0


def test_joining_rays():
    for center, alpha, lo, hi in [
            (441913583210, R(0), -28, -27),
            (726279356445, DELTA, 2, 3)]:
        a = ONE.scale(center, 10**12) + R(-S//10**9, S//10**9)

        def rotated_phase(t):
            C = triangle(t, alpha, DELTA)[1]
            return mul(phase(C, 1), cis(-DELTA))

        assert rotated_phase(R(a.a))[1].sign() * rotated_phase(R(a.b))[1].sign() == -1
        assert rotated_phase(a)[0].a > 0
        A, C, Q, leg = triangle(a, alpha, DELTA)
        assert norm(A).b < S and norm(C).b < S
        # Strict derivative at the two ray roots allows angle continuation.
        assert mul(mul((ONE, -ONE), A), (C[0], -C[1]))[1].b < 0
        assert 25 * norm(Q).a > 36 * S and norm(Q).b < 4 * S
        assert 25 * norm(leg).a > 4 * S
        in_arc(phase(Q, 1), lo, hi)


def check_branch(deg):
    theta = DEG * deg
    mid = ONE.scale(14871, 10000) + deg.scale(251, 100000)
    h = ONE.scale(24, 10000)
    a = mid + R(-h.b, h.b)
    assert phase(triangle(mid - h, DELTA, theta)[1], 1)[1].a > 0
    assert phase(triangle(mid + h, DELTA, theta)[1], 1)[1].b < 0
    A, C, _, _ = triangle(a, DELTA, theta)
    assert phase(C, 1)[0].a > 0
    # dT(C)/da = -(1+k^2) Im((1-i) A conj(C)) / |C|^2.
    assert mul(mul((ONE, -ONE), A), (C[0], -C[1]))[1].a > 0
    assert norm(A).b * 36 < S * 25

    def bounds(box):
        _, c, q, leg = triangle(box, DELTA, theta)
        if phase(c, 1)[1].sign():
            return
        m, n = norm(c), norm(q)
        v = phase(q, 1)
        if (9 * m.b < 4 * n.a and 16 * n.a > 25 * S
                and norm(leg).a > S and m.b < S
                and mul(v, cis(DEG.scale(-156)))[1].a > 0
                and mul(v, cis(DEG.scale(-183)))[1].b < 0):
            return
        assert box.b - box.a > 10**13
        m0 = (box.a + box.b) // 2
        bounds(R(box.a, m0))
        bounds(R(m0, box.b))

    bounds(a)
    if deg.a <= 0 <= deg.b:
        # At B=1 the triangle gives an interior completion ray.
        q = triangle(ONE.scale(14871, 10000) + R(-h.b, h.b), DELTA, R(0))[2]
        in_arc(phase(q, 1), 100, 210)


def test_joining_branch():
    for j in range(256):
        deg = ONE.scale(-28) + R(S*31*j//256, -(-S*31*(j+1)//256))
        check_branch(deg)


def test_round_join_sweep():
    """On a circular join, cover every opening from 85 to 100 degrees."""
    for j in range(512):
        deg = ONE.scale(85) + R(S*15*j//512, -(-S*15*(j+1)//512))
        rot = cis(deg * DEG)
        mid = ONE.scale(148708, 100000) + (deg - ONE.scale(90)).scale(123, 100000)
        h = ONE.scale(3, 10000)

        def points(a):
            x = mul((radius(a.scale(2)*LOG2.inv()), R(0)), cis(DELTA+a*HALF_K.scale(2)))
            leg = ONE-x[0], -x[1]
            v = mul(rot, leg)
            return x, add(x, v), add((ONE, R(0)), v), leg

        assert phase(points(mid-h)[1], 1)[1].a > 0
        assert phase(points(mid+h)[1], 1)[1].b < 0
        A, C, Q, leg = points(mid + R(-h.b, h.b))
        assert phase(C, 1)[0].a > 0
        da = mul((ONE-rot[0], -rot[1]), A)
        assert mul(da, (C[0], -C[1]))[1].a > 0
        assert norm(A).b < norm(C).a and norm(C).b < S < norm(Q).a
        in_arc(phase(Q, 1), 85, 215)
        assert 16 * norm(leg).a > 9 * norm(Q).b
        if deg.a <= 90*S <= deg.b:
            # Strict enclosure of the square side from a thinner interval.
            low = ONE.scale(148707998, 100000000)
            high = ONE.scale(148708001, 100000000)
            assert phase(triangle(low, DELTA, R(0))[1], 1)[1].a > 0
            assert phase(triangle(high, DELTA, R(0))[1], 1)[1].b < 0
            _, _, q, edge = triangle(R(low.a, high.b), DELTA, R(0))
            assert 10**10 * norm(edge).a > 81241**2 * norm(q).b
            assert 10**10 * norm(edge).b < 81243**2 * norm(q).a


if __name__ == '__main__':
    test_joining_rays()
    test_joining_branch()
    test_round_join_sweep()
