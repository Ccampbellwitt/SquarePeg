"""Coordinate checks for selected-visits.md and the local obstruction."""
from cmath import rect, phase
from itertools import combinations
from math import atan, degrees, isclose, radians, sqrt

from test_record_return import det, meets, turn


def marks(t):
    d = 3 - t / 200
    return -1+(t-d)*1j, -2+t*1j, -1+(t+d)*1j, -1-d+t*1j, t*1j, -1+d+t*1j


def test_marked_interval():
    bl, xl, cl, al, _, _ = marks(-2.9)
    bh, xh, ch, ah, _, _ = marks(2.9)
    vertices = [bl, bh, xl, xh, cl, ch, al, ah, -15+12j, 12j,
                -9j, 4-9j, 4+14j, -16+14j, -16-10j, -1-10j, bl]
    edges = list(zip(vertices, vertices[1:]))
    for i, j in combinations(range(len(edges)), 2):
        if j-i not in (1, len(edges)-1):
            assert not meets(*edges[i], *edges[j]), (i, j)
    for n in range(-144, 145):
        t = n/50
        b, x, c, a, y, q = marks(t)
        d = 3-t/200
        bc = [b, bh, xl, x, xh, cl, c]
        ca = [c, ch, al, a]
        ay = [a, ah, -15+12j, 12j, y]
        ab = ay + vertices[10:] + [b]
        assert isclose(turn(q, vertices), 360)
        assert abs(c-a-1j*(b-a)) < 1e-12 and abs(q-(b+c-a)) < 1e-12
        for arc, opposite, target in [(ab, c, 360), (bc, a, 0), (ca, b, 0)]:
            loop = arc + [arc[0]]
            assert abs(turn(opposite, loop)) < 1e-9
            assert abs(turn(q, loop)-target) < 1e-9
        eta = degrees(atan((d+1)/(d-1)))
        assert isclose(turn(c, ay), eta-360)
        assert isclose(turn(b, ay), -eta)
        assert isclose(turn(x, ay), -180)
        assert isclose(turn(y, bc), -2*(135-eta))
        assert isclose(turn(y, ca), 135-eta)
        assert abs(b-c)**2-2*abs(b-y)**2 > 15
        assert abs(q-y) > 1.98
        top = -(12-t)/d+12j
        assert -15 < top.real < 0 and abs(det(top-y, c-y)) < 1e-10
        assert isclose(turn(y, ay[:3]+[top]), eta-135)
        assert isclose(turn(c, ay[:3]+[top]), eta-180)
        for sign in (-1, 1):
            r = (t+sign*sqrt(d*d-1))*1j
            assert isclose(abs(c-r)**2+abs(b-r)**2, abs(b-c)**2)
            assert sign*(abs(b-r)**2-abs(c-r)**2) > 0
            assert isclose(turn(r, [q, c if sign > 0 else b]) % 360,
                           225 if sign > 0 else 135)
            if abs(n) == 144:
                assert (1 if n > 0 else -1)*r.imag > .03
        if abs(n) == 144:
            for z in (-.03-t, .03-t):
                g = 180+degrees(atan(z/2)+atan(z/(d-1)))
                assert g > 270 if n < 0 else g < 90


def test_local_sign():
    # Physical increasing boundary coordinates on the three edges.
    h = 1/200
    for t in (-2.88, 0, 2.88):
        b, x, c, a, _, _ = marks(t)
        d = 3-t/200

        def joint(u, v, w):
            p, r, m = b+1j*u, c+1j*v, x+1j*w
            apex = ((1-1j)*p+(1+1j)*r)/2
            F = (-(apex-a).real+h*(apex-a).imag)/sqrt(1+h*h)
            return F, abs(p-r)/sqrt(2)-sqrt(2)*d, det(p+r-2*apex, m-apex)

        def col(j):
            dx = [0., 0., 0.]
            step = 1e-5
            dx[j] = step
            plus = joint(*dx)
            dx[j] = -step
            return [(p-m)/(2*step) for p, m in zip(plus, joint(*dx))]

        fb, sb, _ = col(0)
        fc, sc, _ = col(1)
        fx, sx, hx = col(2)
        assert fx == sx == 0
        jac = (fb*sc-fc*sb)*hx
        assert isclose(jac, 2*d*h/sqrt(2*(1+h*h)), rel_tol=1e-7)


def test_observer_geometry():
    a, b, c, q = 1, 1+1j, 0, 1j
    for j in (1, 3, 10, 15, 19):
        ell = j/20
        x = a + ell*(q-a)
        bp, cp = b+ell*(c-a), c+ell*(b-a)
        for ang in range(-180, -45, 3):
            for radius in (1e-3, .3, 1, 4, 1000):
                mark = rect(radius, radians(ang))
                h = degrees(phase(x))-ang
                d = degrees(phase(1-x/mark))
                assert min(0, h-180)-1e-8 <= d <= max(0, h-180)+1e-8
                v = 360 + degrees(phase((c-mark)/(q-mark)))
                g = degrees(phase((x-mark)/(q-mark))) % 360
                assert 270 < g < 360 and 270 < v < 450
                assert isclose(g, v+d)
        for ang in range(90, 271, 5):
            for scale in (.01, .2, 1, 5, 100):
                ratio = rect(scale, radians(ang))
                r = (x-ratio*q)/(1-ratio)
                assert abs(2*r-x-q) <= abs(q-x)+1e-10
                lhs = complex((1-ell)**2-abs(bp-r)**2, (1-ell)**2-abs(cp-r)**2)
                assert abs(lhs-(1+1j)*(r-x)*(q-r).conjugate()) < 1e-10
                if 135 <= ang <= 225:
                    assert min(lhs.real, lhs.imag) >= -1e-10
                    assert max(abs(b-r), abs(c-r)) < 1
    for ang in range(1, 90):
        for sign in (1, -1):
            r = (b+c)/2 + rect(1/sqrt(2), radians(135 + sign*ang))
            delta = abs(b-r)**2-abs(c-r)**2
            assert isclose(abs(delta), 2*abs(r-a)*abs(r-q))
            assert sign*delta > 0 and abs(r-a) >= 1
