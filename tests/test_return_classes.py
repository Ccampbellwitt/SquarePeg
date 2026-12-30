"""Integer enclosures for the marked indices between the two starting clusters."""
from collections import Counter

from spiral_intervals import LOG2, ONE, S, add, cis, log, mul, norm, phase
from test_angle_lifts import prediction, theta, vertex
from test_double_projection import PROBE, R_Q, ZERO, around_q
from test_quarter_rise import DEG, angle
from test_spiral_closure import triangle_data
from test_spiral_degrees import roots


def reading(observer, first, second, residue):
    # At a smaller radius, the inward direction has the opposite
    # half-turn corrections at the incoming and outgoing edges.
    def reference(p):
        if p[0].a > observer[0].b:
            return theta(p) if len(p) == 3 else p[1]
        assert p[0].b < observer[0].a
        return theta(observer) - ONE.scale(180*observer[1])

    diff = reference(first) - reference(second) - ONE.scale(residue)
    k = (diff.a + 180*S) // (360*S)
    assert (360*k-180)*S < diff.a <= diff.b < (360*k+180)*S
    return residue + 360*k


def exterior_arc(b, c):
    # The enumerator has exchanged B,C at a Q hit. The positive short
    # arc is from c to b, and its observer is the missing apex.
    half = ONE.scale(1, 2)
    a = add(mul((half, half), vertex(b)), mul((half, -half), vertex(c)))
    a2 = norm(a)
    t = angle(mul(phase(a, 1), cis(DEG.scale(-288)))) + ONE.scale(288)
    assert 216*S < t.a <= t.b < 360*S
    theta_a = t - (log(a2)*LOG2.inv()).scale(180)

    def reference(p):
        if p[0].a > a2.b:
            return theta(p)
        assert p[0].b < a2.a
        return theta_a - ONE.scale(180)

    diff = reference(b) - reference(c)
    assert -450*S < diff.a <= diff.b < -90*S


def test_return_classes():
    anchors, probes, rows = [], [], []
    clusters = [[], []]
    for start, j, middle, exterior, sign, b, a, c, hit in roots(4, 1, "diagonal"):
        # Position of the first mark B in the reversed unit-gap row.
        pos = -start-ONE
        if pos.a > 0:
            continue
        assert pos.b < 0
        w = (pos+ONE) * (-pos).inv()
        assert not (100*w.a <= -93*S <= 100*w.b)
        assert not (100*w.a <= 205*S <= 100*w.b)
        if -93*S < 100*w.a and 100*w.b < 205*S:
            clusters[j].append(w)
        if j and not middle:
            wind, mid = triangle_data(start, j, middle, b, a, c, hit)
            n = tuple(int(i == mid)-k for i, k in enumerate(wind))
            if n == PROBE and exterior:
                side = -hit * (pos+hit).inv()
                if side.b < -4*S:
                    probes.append(w)
            if n == ZERO and not exterior:
                ang, q2 = prediction(b, c)
                labels = (around_q(b, c, -90, ang, q2),
                          around_q(c, a, 45, ang, q2),
                          around_q(a, b, 45, ang, q2))
                if labels == R_Q:
                    anchors.append(w)
            continue
        # Select reverse A hits or all Q hits. The latter have the
        # two hypotenuse endpoints exchanged by the enumerator.
        rows.append((w, j, middle, exterior, sign, b, a, c, -hit, pos))
    assert len(anchors) == 9 and len(probes) == 1
    assert all(-920*S < 1000*w.a <= 1000*w.b < -785*S for w in anchors)
    assert 1950*S < 1000*probes[0].a <= 1000*probes[0].b < 1960*S
    for group in clusters:
        group.sort(key=lambda pair: pair.a)
        assert all(x.b < y.a for x, y in zip(group, group[1:]))
    selected, earlier = Counter(), []
    for w, j, middle, exterior, sign, b, a, c, x, pos in rows:
        if w.b < min(y.a for y in anchors) or w.a > probes[0].b:
            continue
        assert w.a > max(y.b for y in anchors) and w.b < probes[0].a
        d = reading(a, b, c, -90)
        u = reading(b, c, a, -45)
        v = reading(c, a, b, -45)
        if j:
            kind = "reverse"
        elif middle:
            kind = "middle"
        else:
            kind = "outside"
            if x.b < pos.a:
                earlier.append((sign, exterior))
                assert (d, u, v) == (-90, -45, 315)
                if exterior:
                    exterior_arc(b, c)
            else:
                assert x.a > pos.b + S
                assert (d, u, v) != (-90, -45, 315)
        if exterior:
            label = (kind, d, u, v, "exterior")
        else:
            arg, r2 = prediction(b, c)
            q = (r2, arg)
            label = (kind, d, u, v, reading(a, b, q, -45),
                     reading(b, a, q, 90), reading(c, a, q, -90))
        selected[label] += sign
    assert sorted(earlier) == [(-1, True), (1, False)]
    assert {k: n for k, n in selected.items() if n} == {
        ("outside", -90, 315, -45, -45, -270, -90): -1,
        ("outside", -90, -45, 315, -45, 90, 270): 1,
        ("outside", -90, -45, 315, "exterior"): -1,
        ("reverse", 270, -45, -45, -45, -270, -90): -1,
    }


def test_return_sides():
    """All possible persistent reverse triples, including the other gap order."""
    count = 0
    signs = []
    for start, j, middle, exterior, sign, b, a, c, hit in roots(4, 1, "diagonal"):
        count += 1
        if exterior:
            continue
        n = (reading(a, b, c, -90), reading(b, c, a, -45), reading(c, a, b, -45))
        if n != (270, -45, -45):
            continue
        arg, r2 = prediction(b, c)
        q = (r2, arg)
        h = (reading(a, b, q, -45), reading(b, a, q, 90), reading(c, a, q, -90))
        if h != (-45, -270, -90):
            continue
        assert j and middle
        y, x, z = -start-ONE, -hit, -start
        assert 0 < x.a and x.b < z.a and 100*z.b < 117*x.a
        if y.b < 0:
            assert 100*z.b < 115*x.a
            assert 5*x.a > 4*(-y).b
        else:
            assert y.a > 0 and 100*x.a > 121*y.b
        signs.append((y.b < 0, sign))
    assert count == 164
    assert sorted(signs) == [(False, -1), (False, 1), (False, 1), (True, -1)]


def test_return_iteration():
    """Check both first-hit rectangles before varying the remote endpoints."""
    starts = []
    for start, j, middle, exterior, sign, b, a, c, hit in roots(4, 1, "diagonal"):
        n = (reading(a, b, c, -90), reading(b, c, a, -45), reading(c, a, b, -45))
        y, x, z = -start-ONE.scale(j), -hit, -start-ONE.scale(1-j)
        if n == (-90, -45, -45) and not exterior:
            ang, r2 = prediction(b, c)
            q = (r2, ang)
            h = (reading(a, b, q, -45), reading(b, a, q, 90), reading(c, a, q, -90))
            if h == (315, 90, 270):
                assert j and not middle and y.b < 0
                assert 100*max(abs(x.a), abs(x.b)) < 54*(-y).a
                starts.append("carrier")
        if n == (270, -405, -45) and exterior:
            assert j and not middle and x.b < y.a and y.b < z.a and z.a > 0
            if y.b < 0:
                assert x.b < 0 and 100*z.a > 195*(-y).b
                starts.append("incoming E")
            else:
                assert y.a > 0
                if x.a > 0:
                    assert z.a > 2*x.b
                else:
                    assert x.b < 0
                starts.append("outgoing B")
        if n != (270, -45, -45) or exterior:
            continue
        ang, r2 = prediction(b, c)
        q = (r2, ang)
        h = (reading(a, b, q, -45), reading(b, a, q, 90), reading(c, a, q, -90))
        if h == (-45, -270, -90) and y.b < 0:
            assert j and middle and x.a > 0 and x.b < z.a
            assert 100*z.b < 185*(-y).a
            # R_L ratio exceeds the distinguished E_F ratio (< 1.527).
            assert 100*x.a > 155*(-y).b
            starts.append("incoming R")
    assert Counter(starts) == {
        "carrier": 9, "incoming E": 1, "outgoing B": 4, "incoming R": 1,
    }


def test_auxiliary_x_anchors():
    """Exact roots and margins for auxiliary side and diagonal anchors."""
    signs, e = [], []
    for start, j, middle, exterior, sign, b, a, c, hit in roots(4, 1, "diagonal"):
        n = (reading(a, b, c, -90), reading(b, c, a, -45), reading(c, a, b, -45))
        y, x, z = -start-ONE.scale(j), -hit, -start-ONE.scale(1-j)
        if j and exterior and n == (270, -405, -45) and y.b < 0:
            assert x.b < 0
            assert 152610*(-x).b < 100000*z.a
            assert 100000*z.b < 152612*(-x).a
            e.append(sign)
        if exterior or n != (-90, 315, -45):
            continue
        arg, r2 = prediction(b, c)
        q = (r2, arg)
        h = (reading(a, b, q, -45), reading(b, a, q, 90), reading(c, a, q, -90))
        if h != (-45, -270, -90):
            continue
        assert not j and not middle and z.b < 0 and x.a > y.b
        if y.b < 0:
            assert 150861*(-y).b < 100000*x.a
            assert 100000*x.b < 150863*(-y).a
        else:
            assert y.a > 0 and 100*y.b < 150*(-z).a
            assert 100*x.b < 117*y.a
        signs.append((y.b < 0, sign))
    assert len(e) == 1
    assert sorted(signs) == [(False, -1), (False, 1), (True, -1)]
