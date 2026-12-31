"""Outward integer checks of the connected upper-face example.

See docs/quarter-rise-example.md for the geometric argument. Run as a
standalone script or through pytest. All angles and their derivatives
are in degrees. Complex numbers are pairs of closed intervals.
"""
from spiral_intervals import LOG2, ONE, PI, R, S, add, cis, log, mul, norm, odd, radius

DEG = PI.scale(1, 180)
ZERO = R(0)
CELLS = 2000


def angle(z):
    """Enclose the principal argument, including a check of the branch."""
    for n in range(-180, 91, 15):
        a, b = mul(z, cis(DEG.scale(-n)))
        if a.a > 0 and 3 * max(abs(b.a), abs(b.b)) < a.a:
            value = ONE.scale(n) + odd(b * a.inv(), True) * DEG.inv()
            assert -180*S < value.a <= value.b < 180*S
            return value
    raise AssertionError("No certified angle enclosure")


def germ(x):
    return mul((radius(x.scale(1, 180)), ZERO), cis(DEG*x))


def velocity(point, dx):
    """Derivative of G(x(t)), given G(x) and x'."""
    return mul(point, (-LOG2.scale(1, 360)*dx, DEG*dx))


def dot(z, y):
    return z[0]*y[0] + z[1]*y[1]


def det(z, y):
    return z[0]*y[1] - z[1]*y[0]


def anchor(a, c):
    return add(mul((ONE, ONE), a), (c[1], -c[0]))


def partner(a, b, c):
    return add(add(b, c), (-a[0], -a[1]))


def predicted_c(a):
    return add(mul((ONE, -ONE), germ(a)), (ZERO, ONE))


def phase_degrees(z):
    return angle(z) + LOG2.inv()*log(norm(z)).scale(180)


def starting_box():
    a0 = R(37720786*S//100000, 37720787*S//100000)
    assert phase_degrees(predicted_c(R(a0.a))).b < 0
    assert phase_degrees(predicted_c(R(a0.b))).a > 0
    c0 = angle(predicted_c(a0))
    assert 4837684*S < 100000*c0.a <= 100000*c0.b < 4837687*S
    return a0, c0


def test_quarter_rise_model():
    a0, _ = starting_box()
    assert 4*norm(germ(a0)).b < S
    q0 = partner(germ(a0), (ONE, ZERO), predicted_c(a0))
    assert 25*S < angle(q0).a <= angle(q0).b < 26*S
    assert 100*norm(q0).b < 161*S
    phase = phase_degrees(q0)
    assert 146*S < phase.a <= phase.b < 147*S
    scale = radius(ONE.scale(164, 180))
    assert 161*(scale*scale).b < 100*S
    assert 101*radius(ONE.scale(30, 180)).b < 100*S


def check_cell(a0, c0, t):
    # First motion and its velocity.
    y = c0*(ONE-t)
    x = a0*(ONE-t) + t.scale(250)
    a1, c1 = germ(x), germ(y)
    b1 = anchor(a1, c1)
    db1 = anchor(velocity(a1, ONE.scale(250)-a0), velocity(c1, -c0))
    q1 = partner(a1, b1, c1)
    w, psi = angle(b1), angle(q1)
    assert det(b1, db1).b < 0 < dot(b1, db1).a
    assert -80*S < w.a and 100*norm(b1).b < 361*S
    assert 0 < (y-w).a <= (y-w).b < 180*S
    assert 135*S < (x-w).a <= (x-w).b < 495*S
    assert 4*norm((a1[0]-b1[0], a1[1]-b1[1])).a > S
    assert 10000*norm(q1).a > 11025*norm(b1).b
    assert w.b < psi.a and -130*S < psi.a <= psi.b < 30*S
    assert norm(q1).b < 5*S

    # Second motion. Here C_2(t) is the same point as B_1(t).
    u = w + ONE.scale(250) + t.scale(155)
    du = ONE.scale(155) + det(b1, db1)*norm(b1).inv()*DEG.inv()
    assert du.a > 0
    a2 = germ(u)
    b2 = anchor(a2, b1)
    db2 = anchor(velocity(a2, du), db1)
    q2 = partner(a2, b2, b1)
    v, psi = angle(b2), angle(q2)
    assert det(b2, db2).b < 0
    assert -170*S < v.a and 0 < (w-v).a <= (w-v).b < 180*S
    assert 100*S < 100*norm(b2).a <= 100*norm(b2).b < 361*S
    assert 4*norm((a2[0]-b2[0], a2[1]-b2[1])).a > S
    assert 37249*S < 10000*norm(q2).a <= 10000*norm(q2).b < 50000*S
    assert -130*S < psi.a <= psi.b < 30*S


def test_quarter_rise_motion():
    a0, c0 = starting_box()
    for i in range(CELLS):
        check_cell(a0, c0, R(i*S//CELLS, (i+1)*S//CELLS))


def test_quarter_rise_exit():
    c = anchor(germ(ONE.scale(250)), (ONE, ZERO))
    b = anchor(germ(angle(c)+ONE.scale(405)), c)
    assert 100*norm(b).b < 144*S
    assert -170*S < angle(b).a <= angle(b).b < -168*S
    assert 100*norm(c).a > 324*S


if __name__ == "__main__":
    test_quarter_rise_model()
    test_quarter_rise_motion()
    test_quarter_rise_exit()
    print(f"Upper-face certificate passed on {CELLS} closed intervals.")
