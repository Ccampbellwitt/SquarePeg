"""Local degree mod two from the winding about a missing fourth corner.

See docs/collapse-junction.md section 5.  Uses the existing certified
triangle enumeration. The integer winding calculation avoids any need
to isolate the individual ray intersections.
"""

from test_spiral_degrees import roots
from test_junction_spiral import signed_radius
from spiral_intervals import HALF_K, ONE, PI, R, S, add, cis, log, mul, norm


def polar(p):
    return mul((signed_radius(p[0], 1), R(0)), cis(p[2]))


def arg_box(q):
    a = R(0)
    for j in range(15):
        sign = mul(q, cis(-a))[1].sign()
        if not sign:
            break
        a = a + PI.scale(sign, 2**(j+1))
    # Certify a short arc about a directly by positive projection
    # and opposite oriented signs, independently of how a was chosen.
    for i in range(15, 1, -1):
        d = PI.scale(1, 2**i)
        x = mul(q, cis(-a))
        if (x[0].a > 0 and mul(q, cis(d-a))[1].a > 0
                and mul(q, cis(-d-a))[1].b < 0):
            return a + R(-d.b, d.b)
    raise AssertionError('argument indeterminate')


def fourth_winding(num, pitch, a, b, c, leg=None):
    A = polar(a)
    q = add(add(polar(b), polar(c)), (-A[0], -A[1]))
    m = norm(q)
    alpha = arg_box(q) + PI

    def reference(p):
        if p[0].b < m.a:
            return alpha
        assert p[0].a > m.b
        beta = (HALF_K * log(m)).scale(-pitch)
        if p[1] < 0:
            beta = beta + PI.scale(num, 5)
        turns = (alpha - beta) * PI.inv().scale(1, 2)
        j = (turns.a + S//2)//S
        assert (2*j-1)*S < 2*turns.a <= 2*turns.b < (2*j+1)*S
        return p[2] + PI.scale(2*j)

    # In a direct similarity with A=0, B=1, C=i, Q=1+i, the endpoint
    # changes B->C, A->B, A->C about Q are -pi/2, +pi/4, -pi/4.
    if leg is None:
        change = reference(c) - reference(b) + PI.scale(1, 2)
    elif leg == "AB":
        change = reference(b) - reference(a) - PI.scale(1, 4)
    else:
        assert leg == "AC"
        change = reference(c) - reference(a) + PI.scale(1, 4)
    turns = change * PI.inv().scale(1, 2)
    n = (turns.a + S//2)//S
    assert (2*n-1)*S < 2*turns.a <= 2*turns.b < (2*n+1)*S
    return n


def local_counts(num, pitch):
    rows = [[], []]
    for _, order, inside, _, _, a, b, c, _ in roots(num, pitch):
        assert inside
        rows[order].append(fourth_winding(num, pitch, a, b, c))
    return rows


def test_orientation_windings():
    for num, pitch, expected in [
            (4, -1, ((22, 8), (34, 21))),
            (4, 1, ((20, 2), (30, 3))),
            (5, -1, ((24, 11), (24, 11))),
            (5, 1, ((22, 3), (22, 3)))]:
        rows = local_counts(num, pitch)
        assert tuple((len(row), sum(row)) for row in rows) == expected
