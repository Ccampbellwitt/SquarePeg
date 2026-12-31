"""Continuation on four degrees of the radius-64 cap, including the notch.

Integer boxes only. Each face test proves existence, and each derivative
test proves uniqueness throughout a common fixed parameter window.
"""
from spiral_intervals import (R, ONE, PI, S, LOG2, HALF_K, cis, add, mul,
                              norm, log, odd)

K = HALF_K.scale(2)
DEG = PI.scale(1, 180)
# Radius of B, then parallel-side ratio. Endpoints in thousandths.
WINDOW = [(505, 511, 775, 845), (381, 386, 970, 1040), (506, 514, 920, 970)]


def box(l, h):
    return R(l*S//1000, h*S//1000)


def sub(z, w):
    return z[0]-w[0], z[1]-w[1]


def conj(z):
    return z[0], -z[1]


def residual(z):
    # Continuous phase with the incoming trace at -144 degrees.
    for n in (15, 30, 75, -15, -30, -60, -75):
        x, y = mul(z, cis(DEG.scale(-n)))
        if x.a > 0 and max(abs(y.a), abs(y.b))*3 < x.a:
            return (ONE.scale(n+144) + odd(y*x.inv(), True)*DEG.inv()
                    + (log(norm(z))*LOG2.inv()).scale(180))
    raise AssertionError("split the angular box")


def marks(c, r, j):
    phase = (R(0) if j == 0 else DEG.scale(216))-K*log(r)
    b = mul((r, R(0)), cis(phase))
    a = mul(add(add(b, c), mul((R(0), ONE), sub(c, b))), (ONE.scale(1, 2), R(0)))
    return a, b, sub(c, a)


def trap(f, w, steps):
    # The derivative has been checked on the full window.
    left, right = f(R(w.a)).sign(), f(R(w.b)).sign()
    assert left*right == -1
    # Two bisections bound the whole root graph even for interval input.
    bounds = []
    for side in (left, right):
        l, h = w.a, w.b
        for _ in range(steps):
            m = (l+h)//2
            if (f(R(m)).sign() == side) == (side == left):
                l = m
            else:
                h = m
        bounds.append(l if side == left else h)
    return R(*bounds)


def slab(angle, j, steps=10):
    c = cis(angle*DEG)
    lo, hi, p, q = WINDOW[j]
    window = box(lo, hi)
    a, b, v = marks(c, window, j)
    # dF/d log r has the sign of Im((1-i) B * conjugate(A)).
    assert mul(mul((ONE, -ONE), b), conj(a))[1].sign()
    assert a[0].a > 0
    r = trap(lambda t: residual(marks(c, t, j)[0]), window, steps)
    a, b, v = marks(c, r, j)
    d = lambda u: add(b, mul((u, R(0)), v))
    w = box(p, q)
    x, y = mul(v, conj(d(w)))
    # dG/du has the sign of Im(V * conjugate(D)) + k Re(V * conjugate(D)).
    assert d(w)[0].a > 0 and (y + K*x).sign()
    u = trap(lambda t: residual(d(t)), w, steps)
    ra, rb, rd = norm(a), r*r, norm(d(u))
    assert S < 10*rb.a and rb.b < ra.a and ra.b < rd.a and rd.b < S
    return ra, u, norm(v), rd


def test_cap_motion():
    # All inequalities hold uniformly on closed slabs, endpoints included.
    n = 256
    for i in range(n):
        t = R(4*i*S//n, 4*(i+1)*S//n)
        x, y, z = [slab(t, j) for j in range(3)]
        assert x[0].a > y[0].b and y[0].a > z[0].b
        assert 25*y[3].b < 16*S
    print("Strict motion on", n, "cap intervals")


def test_middle_square():
    def middle(t):
        return slab(t, 1, 25)
    assert middle(R(0))[1].a*1000 > 1015*S
    assert middle(ONE.scale(4))[1].b*1000 < 992*S
    assert middle(ONE.scale(2614, 1000))[1].a > S
    assert middle(ONE.scale(2616, 1000))[1].b < S
    narrow = middle(box(2614, 2616))
    assert 791**2*S < narrow[3].a*1000000 <= narrow[3].b*1000000 < 792**2*S
    side_squared = narrow[2].scale(64**2)
    assert 2819**2*S < side_squared.a*10000 <= side_squared.b*10000 < 2821**2*S
    print("Square at 2.614 to 2.616 degrees, side 28.19 to 28.21")
