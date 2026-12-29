"""The two initial roots and the threshold for the wide window."""
from spiral_intervals import LOG2, ONE, PI, R, S, add, cis, mul, norm, phase, radius


def test_initial_wide_roots():
    # The analytic proof gives at most two roots. These brackets supply both.
    for lo, hi, interior in ((26700, 26900, False), (37720, 37722, True)):
        def marks(a):
            r = radius(a.scale(1, 180))
            z = mul((r, ONE.scale(0)), cis(a*PI.scale(1, 180)))
            v = z[1], ONE-z[0]
            return add(z, v), (ONE+v[0], v[1])
        c0, _ = marks(ONE.scale(lo, 100))
        c1, _ = marks(ONE.scale(hi, 100))
        assert phase(c0, 1)[1].sign()*phase(c1, 1)[1].sign() == -1
        c, q = marks(R(lo*S//100, hi*S//100))
        assert phase(c, 1)[0].a > 0 and 4*norm(c).a > S and norm(c).b < S
        t = mul(phase(q, 1), cis(PI.scale(6, 5)))
        if interior:
            assert t[1].a > 0
        else:
            assert t[1].b < 0 and phase(q, 1)[1].a > 0


def test_decay_constant():
    def decay(t):
        return radius(t.scale(2)*LOG2.inv())
    def total(m):
        return decay(m*PI.scale(1, 2)) + radius(ONE).inv()*decay(m*PI.scale(7, 4))
    lo, hi = ONE.scale(261151, 10**6), ONE.scale(261152, 10**6)
    assert total(lo).a > S and total(hi).b < S
    assert decay(hi*PI.scale(2)).a*10**4 > 1938*S
    assert (ONE+hi*hi).b < norm((decay(lo*PI.scale(1, 4)).inv(), ONE.scale(0))).a
    print("0.261151 < critical decay < 0.261152")


def test_sustained_decay():
    # Uniform lower bound for the case C before the end, A after it.
    # 2 r^2 exp(2mc) = (exp(mc) cos c)^2 + (s exp(mc) - exp(mc) sin c)^2.
    n = 2048
    m0 = ONE.scale(261151, 10**6)
    for i in range(n):
        c = PI*R(i*S//n, (i+1)*S//n)
        x, y = cis(c)
        h = radius((c*m0*LOG2.inv()).scale(2)).inv()
        l = max(0, (h*y).a-S)
        value = (h*h*x*x).a*S+l*l
        assert 10000*value > 2*34**2*S*S
    print("Radial loss factor 0.34 on", n, "intervals")


if __name__ == "__main__":
    test_initial_wide_roots()
    test_decay_constant()
    test_sustained_decay()
