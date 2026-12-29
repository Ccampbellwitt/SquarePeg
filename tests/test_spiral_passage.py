"""Bound the entire first passage of a joining arc up to radius 1.65."""
from spiral_intervals import HALF_K, LOG2, ONE, R, S, add, cis, mul, norm, phase, radius
from test_spiral_join import DEG, DELTA, triangle

STEPS = [(100, 0, 0), (109, -7, 3), (118, -13, 3), (126, -18, 3),
         (137, -22, 12), (149, -25, 19), (162, -27, 26), (165, -29, 32)]


def clockwise(a, hi, B):
    alpha = DELTA if hi else R(0)
    A = mul((radius(a.scale(2) * LOG2.inv()), R(0)), cis(alpha + a * HALF_K.scale(2)))
    leg = add(B, (-A[0], -A[1]))
    rotated = leg[1], -leg[0]
    return A, add(A, rotated), add(B, rotated), leg


def check(deg, hi):
    B = cis(DEG * deg)
    coeff = ([101062348000, 242968478, 340076, 4883, 75] if hi else
             [85170918000, 160400778, -73408, -321])
    mid = R(0)
    for c in reversed(coeff):
        mid = mid * deg + ONE.scale(c, 10**11)
    h = ONE.scale(25, 10000)
    a = mid + R(-h.b, h.b)
    left = phase(clockwise(mid-h, hi, B)[1], 1)[1]
    right = phase(clockwise(mid+h, hi, B)[1], 1)[1]
    assert left.sign() == (1 if hi else -1) and right.sign() == -left.sign(), (deg.a/S, hi)
    A, C, _, _ = clockwise(a, hi, B)
    assert phase(C, 1)[0].a > 0
    assert mul(mul((ONE, ONE), A), (C[0], -C[1]))[1].sign() == left.sign()
    assert 4*norm(A).b < S
    targets = [(r, t, l, u) for (r, low, high), (t, l, u) in zip(STEPS, STEPS[1:])
               if low*S <= deg.b and high*S >= deg.a and (not hi or t > 126)]
    assert targets
    lo = (-40 if hi else max(l for _, _, l, _ in targets))
    up = (min(u for _, _, _, u in targets) if hi else 40)
    if deg.a <= 0 <= deg.b:
        if hi:
            lo = 0
        else:
            up = 0

    def bounds(box):
        _, c, q, leg = clockwise(box, hi, B)
        if phase(c, 1)[1].sign():
            return True
        m, n = norm(c), norm(q)
        v = phase(q, 1)
        if (25 * norm(leg).a > 9 * S and 100 * m.b < 49 * S
                and 10000 * n.b < 114**2 * S
                and all(n.a * r*r > S * t*t and n.a * 10000 > m.b*t*t
                        for r, t, _, _ in targets)
                and mul(v, cis(DEG.scale(-lo)))[1].a > 0
                and mul(v, cis(DEG.scale(-up)))[1].b < 0):
            return True
        if box.b - box.a < 10**15:
            return False
        center = (box.a + box.b)//2
        return bounds(R(box.a, center)) and bounds(R(center, box.b))

    if not bounds(a):
        assert deg.b-deg.a > 10**15, (deg.a/S, hi)
        center = (deg.a + deg.b)//2
        check(R(deg.a, center), hi)
        check(R(center, deg.b), hi)


def test_spiral_first_passage():
    # Supplement the second fixed ray from test_joining_rays.
    a = ONE.scale(726279356445, 10**12) + R(-S//10**9, S//10**9)
    assert norm(triangle(a, DELTA, DELTA)[2]).a*100**2 > S*126**2
    for hi in [False, True]:
        for j in range(-27*16, 26*16):
            check(R(j*S//16, (j+1)*S//16), hi)


if __name__ == '__main__':
    test_spiral_first_passage()
