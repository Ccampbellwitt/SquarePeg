"""Outward integer enclosures for the 216 degree tip. See docs/angle-passage.md."""
from math import isqrt

from spiral_intervals import ONE, S, R, LOG2, add, cis, log, mul, norm, phase
from test_quarter_rise import angle, DEG
from test_spiral_degrees import roots
from test_spiral_closure import triangle_data


def theta(p, opening=216):
    # After parameter reversal and rotation the old + arm is incoming.
    return ONE.scale(opening if p[1] > 0 else 0) - (log(p[0])*LOG2.inv()).scale(180)


def vertex(p, opening=216):
    m = p[0]
    radius = R(isqrt(S*m.a), isqrt(S*m.b)+1)
    return mul((radius, R(0)), cis(DEG*theta(p, opening)))


def prediction(b, c, opening=216):
    plus = ONE.scale(1, 2)
    q = add(mul((plus, plus), vertex(b, opening)), mul((plus, -plus), vertex(c, opening)))
    size = norm(q)
    shift = 108 if opening == 216 else 162
    t = angle(mul(phase(q, 1, 1), cis(DEG.scale(-shift)))) + ONE.scale(shift)
    assert 0 < t.a <= t.b < opening*S
    return t - (log(size)*LOG2.inv()).scale(180), size


def around_q(p, r, turn, y, q2, opening=216):
    def ref(x):
        if x[0].a > q2.b:
            return theta(x, opening)
        assert x[0].b < q2.a
        return y + ONE.scale(180*x[1])
    if p[1] != r[1]:
        crosses = p[1] == 1
    else:
        diff = (p[0]-r[0]).scale(p[1])
        assert diff.sign()
        crosses = diff.sign() < 0
    change = ref(r)-ref(p)+ONE.scale(360*int(crosses)-turn)
    n = (change.a+180*S)//(360*S)
    assert (360*n-180)*S < change.a <= change.b < (360*n+180)*S
    return n


def test_angle_lifts():
    total, interior, ordered, flat = 0, 0, 0, 0
    table = []
    for start, j, inside, positive, sign, b, a, c, hit in roots(4, 1, "diagonal"):
        # Test the side cutoff before filtering by order or by Q.
        vb, va = vertex(b), vertex(a)
        side_sq = norm((vb[0]-va[0], vb[1]-va[1]))
        assert a[0].b < 25*side_sq.a
        total += 1
        if positive:
            continue
        interior += 1
        y, q2 = prediction(b, c)
        w = theta(a)-y
        # Every interior root stays strictly off the opposite ray, including
        # the new lower face at -180 degrees and every shifted observer face.
        lower = 180*S + ((w.a - 180*S) // (360*S)) * 360*S
        assert 1000 * min(w.a - lower, lower + 360*S - w.b) > 328*S
        if bool(j) == inside:
            continue
        ordered += 1
        triple, middle = triangle_data(start, j, inside, b, a, c, hit)
        labels = tuple(int(i == middle)-n for i, n in enumerate(triple))
        if labels != (0, 0, 0):
            continue
        flat += 1
        qlabels = (around_q(b, c, -90, y, q2), around_q(c, a, 45, y, q2),
                   around_q(a, b, 45, y, q2))
        if qlabels != (0, 0, 1):
            assert w.b < 175*S
            continue
        u, v = theta(b)-y, theta(c)-y
        assert b[1] == c[1] == 1 and j == 1 and not inside
        assert 300*S < u.a <= u.b < 335*S
        assert 383*S < v.a <= v.b < 425*S
        assert 563*S < w.a <= w.b < 1385*S
        assert b[0].b < q2.a and c[0].b < q2.a and a[0].b < q2.a
        # Radial and angular margins used for the two diagonal marks.
        # The first coordinate of each model point encloses squared radius.
        assert 48*S < (v-u).a <= (v-u).b < 125*S
        assert 10000*a[0].b < 54**2*c[0].a
        assert c[0].b < b[0].a
        assert w.a//S == w.b//S
        table.append((w.a//S, sign, a[1]))
    print("All, interior, cyclic, zero opposite windings:", total, interior, ordered, flat)
    print("Floor of lift, degree sign and A-arm sign:", sorted(table))
    assert (total, interior, ordered, flat) == (164, 122, 68, 37)
    assert sorted(table) == [
        (563, 1, -1), (704, -1, -1), (712, 1, 1), (928, -1, 1), (941, 1, -1),
        (1042, -1, -1), (1058, 1, 1), (1316, -1, 1), (1384, 1, 1)]
    assert sum(row[1] for row in table) == 1


if __name__ == "__main__":
    test_angle_lifts()
