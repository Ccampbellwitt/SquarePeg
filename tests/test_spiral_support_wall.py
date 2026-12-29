"""Outward integer enclosures for support projections of an incoming arc."""
from functools import lru_cache
from spiral_intervals import (LOG2, ONE, PI, R, S, add, cis, mul, norm, phase,
                              radius)


DEG = PI.scale(1, 180)
ZERO = R(0)
STEP = cis(DEG.scale(10))
G = ONE.scale(21, 100)


def interval(a, b):
    return R(a*S, b*S)


def meet(x, y):
    l, h = max(x.a, y.a), min(x.b, y.b)
    return R(l, h) if l <= h else None


@lru_cache(None)
def extent(l, h, exact):
    t = R(l, h)
    if exact == "tip":
        return radius(t.scale(1, 180))
    if exact == "band":
        return radius((t+interval(-12, 12)).scale(1, 180))
    return radius(t*DEG*R(8*S//100, S//8)*LOG2.inv().scale(2))


def possible(a, c, j, exact, g=G, shift=STEP):
    ua, uc = cis(a*DEG), cis(c*DEG)
    x, y = mul((ONE, ONE.scale(-j)), ua)
    r, s = extent(a.a, a.b, exact), extent(c.a, c.b, exact)
    dx, dy = uc
    e = ONE.scale(j)
    if ((r*x-s*dx).sign() or (r*y+e-s*dy).sign()
            or (ONE+(r*r).scale(2)+(r*y*e).scale(2)-s*s).sign()):
        return False
    # s*uc = r*(x+iy) + i*j. Intersect with the exact determinant formulas.
    f = (x*dy-y*dx).scale(j)
    if f.sign():
        inv = f.inv() if f.a > 0 else -(-f).inv()
        r, s = meet(r, dx*inv), meet(s, x*inv)
        if r is None or s is None:
            return False
    gap = a-c
    if gap.a >= 10*S:
        ratio = extent(gap.a, gap.b, exact)
        r = meet(r, s*ratio)
        if r is None:
            return False
    A = (r*ua[0], r*ua[1])
    q = ONE+e*A[1], e*(ONE-A[0])
    if exact == "tip":
        # 216 + twist(q) in (0,216) modulo a full turn.
        if norm(q).a > 0:
            z = mul(phase(q, 1), cis(DEG.scale(216)))
            if z[1].a > 0 or mul(z, cis(DEG.scale(-216)))[1].b < 0:
                return False
        return True
    if exact == "band":
        shift = (ONE, ZERO)
        g = ONE.scale(23,100)
    if j == 1:
        return not (q[1].a > 0 and (q[0]-g*q[1]).a > S)
    Q = mul(q, shift)
    if exact == "band":
        return not (Q[1].b < 0 and (Q[0]-g*Q[1]).a > S)
    return not (Q[1].b < 0 and ((Q[0]-g*Q[1])*extent(10*S, 10*S, exact)).a > S)


def cover(j, exact, **kw):
    def verify(a, c, n):
        if not possible(a, c, j, exact, **kw):
            return 1
        assert n < 40, (j, exact, a.a/S, c.a/S, n)
        if a.b-a.a >= c.b-c.a:
            k = (a.a+a.b)//2
            return verify(R(a.a, k), c, n+1) + verify(R(k, a.b), c, n+1)
        k = (c.a+c.b)//2
        return verify(a, R(c.a, k), n+1) + verify(a, R(k, c.b), n+1)
    return verify(interval(360, 405), interval(18, 72) if j == 1
                  else interval(265, 345), 0)


def test_faces():
    for a, b, low, high in [(360, 405, 39, 63), (18, 72, 80, 110),
                            (265, 345, 45, 70)]:
        t = extent(a*S, b*S, "band")
        assert low*S < t.a*100 <= t.b*100 < high*S
        r = extent(a*S, b*S, "slope")
        assert low*S < r.a*100 <= r.b*100 < high*S
    assert 2*70**2 < 100**2 and 2*63**2 < 100**2
    assert 2*39**2 > 55**2 and 100**2 + 2*39**2 > 110**2
    assert max(r*r+(100-r)**2 for r in (39, 63)) < 80**2
    for j in (1, -1):
        l, h = (18, 72) if j == 1 else (265, 345)
        for k in range(720, 810):
            for m in range(39, 63):
                A = mul((R(m*S//100, (m+1)*S//100), ZERO), cis(interval(k, k+1).scale(1, 2)*DEG))
                C = add(mul((ONE, ONE.scale(-j)), A), (ZERO, ONE.scale(j)))
                assert mul(C, cis(DEG.scale(-l)))[1].a > 0, (k,m,j)
                assert mul(C, cis(DEG.scale(-h)))[1].b < 0


def test_support_projection():
    for j in (1, -1):
        print("Start and terminal boxes", j, cover(j, "tip"), cover(j, "slope"), cover(j, "band"))


if __name__ == "__main__":
    test_support_projection()
    test_faces()
