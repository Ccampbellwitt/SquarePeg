"""Integer interval checks for the diagonal and side projections of R and the probes.

The probe uses only the opposite windings and order. Both signs at Q count.
"""
from spiral_intervals import LOG2, ONE, S, add, cis, log, mul, norm, phase
from test_angle_lifts import around_q, prediction, theta, vertex
from test_quarter_rise import DEG, angle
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


def exterior_turns(a, b, c):
    """216 degree model. The two small-radius references agree outside."""
    half = ONE.scale(1, 2)
    q = add(mul((half, half), vertex(b)), mul((half, -half), vertex(c)))
    q2 = norm(q)
    t = angle(mul(phase(q, 1), cis(DEG.scale(-288)))) + ONE.scale(288)
    assert 216*S < t.a <= t.b < 360*S
    q_angle = t - (log(q2)*LOG2.inv()).scale(180)

    def ref(p):
        if p[0].a > q2.b:
            return theta(p)
        assert p[0].b < q2.a
        return q_angle - ONE.scale(180)

    for p, r, turn in [(b, c, -90), (c, a, 45), (a, b, 45)]:
        # The corrections at the two endpoints are each strictly acute.
        diff = ref(r)-ref(p)-ONE.scale(turn)
        assert -180*S < diff.a <= diff.b < 180*S


def exterior_order(anchors, exterior):
    ordered = sorted(exterior, key=lambda p: p[0].a)
    assert [sign for _, sign in ordered] == [1, 1, -1, 1, -1]
    for (side, _), lower in zip(ordered, [-4589, -591, -490, 2036, 7865]):
        assert lower*S < side.a*1000 <= side.b*1000 < (lower+1)*S
    # A side position -k below -1 means both marks are incoming.
    # The far/near ratio k/(k-1) is below 1.3 on the first probe
    # and above 1.8 on every incoming carrier. Use integer bounds.
    first = ordered[0][0]
    assert -first.a >= -first.b > S
    assert 3*(-first.b) > 13*S
    for _, side, _ in anchors:
        assert side.b < -S or side.a > -S
        if side.b < -S:
            assert 4*(-side.a) < 9*S
        assert -2132*S < 1000*side.a <= 1000*side.b < -664*S
        assert ordered[0][0].b < side.a and side.b < ordered[1][0].a


def check_model(num, opening, expected):
    anchors, lower, upper = [], [], []
    exterior = []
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
            if opening == 216 and other:
                assert j
                exterior_turns(a, b, c)
                exterior.append((side, sign))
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
    if opening == 216:
        exterior_order(anchors, exterior)
    print(opening, expected, "diagonal prefix 0, side prefix 1")


def test_double_projection():
    check_model(4, 216, (164, 9, 26, 2))
    check_model(13, 243, (154, 11, 22, 2))
    check_model(3, 252, (148, 11, 18, 2))


if __name__ == "__main__":
    test_double_projection()


def test_coupled_geometry():
    from cmath import phase, rect
    from math import atan, degrees, isclose, radians, sqrt

    for b in (225, 244, 279, 307, 355, 360):
        B = rect(2, radians(b))
        for t in (.001, .25, 1, 1.5, 20, 1000):
            C = -t*B
            A = ((1-1j)*B+(1+1j)*C)/2
            a = degrees(phase(A)) % 360
            assert b-135 < a < b-45
            assert isclose(2*abs(A)**2, abs(B)**2+abs(C)**2)
            assert abs(A) >= max(abs(B), abs(C))/sqrt(2)-1e-9
    for P in (0, .01+.01j, .001-.0001j, 1j):
        for v in (1, 10+.1j, 1-2j, -1+1j):
            K, C = P+v, P+1j*v
            Q = K+1j*v
            for H in (K, P+2j, P-1, P+1j*v):
                pred = P+1j*(H-P)
                assert abs((pred-C)-1j*(H-K)) < 1e-12
            for u in (.001, .2, .5, .95, .9999):
                R = K+u*(Q-K)
                assert isclose(abs(Q-R)/abs(v), 1-u, abs_tol=1e-12)
                angle_r = degrees(phase((R-P)/(K-P)))
                assert isclose(angle_r, degrees(atan(u)), abs_tol=1e-10)
                cost = max(0, R.real-R.imag)+(1+u)*max(0, K.imag)
                assert P.real+u*P.imag+(1-u)*v.real <= cost+1e-10
    for k in range(-6, 7):
        U, V, W = -45+360*k, -270+360*k, -450+360*k
        assert (U < 360 and W > -360) == (k == 1)
        for theta in (1, 22, 44.9):
            h = theta+360*k
            assert (h > -360 and 450+h < 360) == (k == -1)


def test_radius_transfer():
    # Integer grid and half-integer corners. All products are exact.
    points = [complex(x, y) for x in range(-3, 4) for y in range(-3, 4)]
    seen = set()
    for B in points:
        for C in points:
            if B == C:
                continue
            A = ((1-1j)*B + (1+1j)*C)/2
            Q = B+C-A
            assert C-A == 1j*(B-A)
            b2, c2 = (B*B.conjugate()).real, (C*C.conjugate()).real
            s2 = ((B-C)*(B-C).conjugate()).real/2
            g, f = (b2+c2)/2-s2, (c2-b2)/2
            assert A*Q.conjugate() == complex(g, f)
            if f == 0 and g == 0:
                assert (A == 0) != (Q == 0)
                seen.add('apex' if A == 0 else 'prediction')
            if B == 0 or C == 0:
                assert g == 0 and f != 0
    assert seen == {'apex', 'prediction'}

    # Follow the actual lifted representatives through both axis joins.
    for bi, ci, be, ce in ((45, -45, 90, -270), (155, -130, 255, -245)):
        def loop(i_start, i_end, e_start, e_end):
            return i_end-i_start + be-bi + e_start-e_end + ci-ce

        assert loop(ci+45, bi-45, ce+405, be-45) == 360
        assert loop(ci-45, bi-315, ce+315, be+45) == 0


def test_reverse_passage():
    # Lift residues subject to the actual bounds at the three faces.
    from itertools import product

    reverse, later = set(), set()
    for k, m, n in product(range(-6, 7), repeat=3):
        d, u, v = 270+360*k, -45+360*m, -45+360*n
        if d+u+v == 180 and d > 0 and u > -360 and v > -360:
            reverse.add((d, u, v))
        if d+u+v == 180 and v == 315 and -360 < u < 360:
            later.add((d, u, v))
    assert reverse == {(270, -45, -45)}
    assert later == {(-90, -45, 315), (-450, 315, 315)}

    for inside in range(-6, 7):
        for shift in (0, 1):
            outside = inside + shift
            assert (int(outside >= 1) - int(inside >= 1)
                    == int(shift == 1 and inside == 0))

    # The moving cut from the observer to C isolates the middle order.
    for r, t, c in product(range(-4, 5), range(-4, 5), range(5)):
        p = -1j * (r+1j*t) * (r+1j*(t-c)).conjugate()
        assert p == complex(c*r, t*(c-t)-r*r)
        assert (p.real == 0 and p.imag > 0) == (r == 0 and 0 < t < c)
        assert (p == 0) == (r == 0 and t in (0, c))
