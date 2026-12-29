"""A pointwise two-sign sweep with no pivot exit.

Floating point locates candidate brackets only. All accepted cells use
outward integer bounds. See the argument accompanying this module.
"""
import cmath
from math import log2, radians, degrees
from spiral_intervals import ONE, PI, LOG2, R, S, odd, norm, cis, mul, log, radius

DEG = PI.scale(1, 180)
LOGF = LOG2.inv().scale(1, 2)
E = R(-S//10000, S//10000)


def angle(x, y):
    """Principal angle in degrees for a box strictly below the real axis."""
    if y.b >= 0:
        return None
    for n in (-30, -60, -90, -120, -150, -180, 0):
        a, b = mul((x, y), cis(DEG.scale(-n)))
        if a.a > 0 and 3 * max(abs(b.a), abs(b.b)) < a.a:
            return ONE.scale(n) + odd(b * a.inv(), True) * DEG.inv()
    return None


def estimates(v, th, p):
    """p in degrees, v in degrees per octave, th the offset on the cap."""
    assert 0 < p.a <= p.b < 2000*S and v.a >= 360*S
    d = ONE.scale(396) - v.scale(1, 2)
    b = radius((p * v.inv()).scale(2))
    x, y = cis((p + E) * DEG)
    x, y = b*x, b*y
    z = ONE-y, x-ONE
    q = x-y, x+y-ONE
    if norm(q).a <= S or norm(z).a <= norm(q).b or norm(z).b >= 9*S:
        return None
    if 9*norm(z).a <= 16*S:
        return None
    if z[0].a <= 0 or mul(z, (q[0], -q[1]))[1].a <= 0:
        return None
    a, c = angle(*z), angle(*q)
    if a is None or c is None:
        return None
    u = v * (LOGF * log(norm(z)))
    f = d + a + u - th - ONE.scale(360) + E
    g = d + c + v * (LOGF * log(norm(q))) + E
    return f, g, d, u


def suggest(v, th, seed):
    # This helper has no authority to accept any cell.
    speed = (v.a+v.b)/(2*S)
    offset = (th.a+th.b)/(2*S)

    def fun(p):
        w = 2**(-p/speed) * cmath.exp(1j*radians(p))
        z = 1+1j*(w-1)
        return speed*log2(abs(z))+degrees(cmath.phase(z))+36-speed/2-offset

    a, b = seed-20., seed+20.
    for _ in range(18):
        m = (a+b)/2
        if fun(a)*fun(m) <= 0:
            b = m
        else:
            a = m
    return ONE.scale(round(10000*m), 10000)


def verify(v, th, plus, seed, cap):
    p = suggest(v, th, seed)
    d = ONE.scale(396) - v.scale(1, 2)
    for den in (2, 5, 10, 20, 50, 100):
        r = ONE.scale(1, den)
        l, h = estimates(v, th, p-r), estimates(v, th, p+r)
        if l is None or h is None or l[0].sign()*h[0].sign() != -1:
            continue
        y = estimates(v, th, R((p-r).a, (p+r).b))
        if y is None:
            continue
        _, g, _, u = y
        if cap and u.a <= 360*S:
            continue
        box = R((p-r).a, (p+r).b)
        t = radius((box * v.inv()).scale(2))
        c,s = cis((box + E) * DEG)
        z2 = norm((ONE-t*s,t*c-ONE))
        if plus:
            if 3*t.b >= S or 10**6*z2.b >= 1473**2*S:
                continue
        elif 3*t.a <= 2*S or 10**6*z2.a <= 1473**2*S or 25*z2.b >= 64*S:
            continue
        proper = 0 < g.a and g.b < d.a - S//10000 if plus else d.b + S//10000 < g.a and g.b < 360*S
        if proper:
            return 1
    x = th if cap else v
    assert x.b - x.a > S//10000, (x.a/S, x.b/S, seed)
    m = (x.a+x.b)//2
    return sum(verify(v if cap else i, i if cap else th, plus, seed, cap)
               for i in (R(x.a, m),R(m, x.b)))


def test_all_sweep_cells():
    counts = []
    for a,b,s,plus in [(360,480,865,True), (480,738,1220,True),
                       (360,738,127,False)]:
        counts.append(verify(R(a*S,b*S),R(0),plus,s,False))
    for a,b,s in [(0,8,1214),(8,14,1398),(14,19,1582),(19,24,1750),
                  (24,27,1952),(0,27,127)]:
        counts.append(verify(ONE.scale(738),R(a*S,b*S),s!=127,s,True))
    print('Checked cells per tube', counts)




def cap_exclusion(p, theta):
    """Rule out n_B=1 cap representations with partner strictly inside."""
    t = radius(p.scale(2, 738))
    x, y = cis(p * DEG)
    x, y = x*t, y*t
    z = ONE-y, x-ONE
    q = x-y, x+y-ONE
    if 2*norm(z).b <= 3*S:
        return True
    if norm(z).a <= 0:
        return False
    a = angle(*z)
    if a is None:
        return False
    f = a + (LOGF*log(norm(z))).scale(738)-ONE.scale(333)-theta
    if f.sign():
        return True
    if norm(q).a <= S or norm(q).b >= norm(z).a:
        return False
    b = angle(*q)
    if b is None:
        return False
    g = b + (LOGF*log(norm(q))).scale(738)+ONE.scale(27)
    return (-333*S < g.a and g.b < 0) or (27*S < g.a and g.b < 360*S)


def exclude_cap(a, b, theta):
    if cap_exclusion(R(a,b), theta):
        return 1
    assert b-a > S//1000000, (a/S, b/S)
    m = (a+b)//2
    return exclude_cap(a,m,theta) + exclude_cap(m,b,theta)


def test_disconnected_cap():
    print("Cap exclusion cells", exclude_cap(1300*S,5904*S,R(0)),
          exclude_cap(0,1300*S,ONE.scale(24)))
    assert cap_exclusion(ONE.scale(1300), R(0,24*S))


if __name__ == "__main__":
    test_all_sweep_cells()
    test_disconnected_cap()
