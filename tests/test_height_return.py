"""Integer enclosures for real lifts, weak triples and fourth contacts."""
from itertools import combinations, product
from spiral_intervals import LOG2, ONE, PI, R, S, cis, log, mul, norm, radius
from test_nested_transport import local_rows
from test_spiral_degrees import roots
from test_spiral_closure import triangle_data


def rad(t):
    assert t.sign()
    return -t if t.b < 0 else t


def angle(t):
    base = ONE.scale(216) if t.b < 0 else R(0)
    return base - (log(rad(t)) * LOG2.inv()).scale(360)


def point(t):
    return mul((rad(t), R(0)), cis(PI.scale(1, 180)*angle(t)))


def chord_seed(x, y):
    assert x.b < y.a
    if rad(x).a > rad(y).b:
        return angle(x)-ONE.scale(180)
    assert rad(y).a > rad(x).b
    return angle(y)


def weak_rows():
    rows = local_rows()
    for i, j in combinations(range(len(rows)), 2):
        assert (rows[i][0] - rows[j][0]).sign()
        assert (rows[i][1] - rows[j][1]).sign()

    def inside(i, j):
        return i == j or (rows[i][0].b < rows[j][0].a and
                          rows[j][1].b < rows[i][1].a)

    weak = [(i, j, k) for i, j, k in product(range(len(rows)), repeat=3)
            if rows[i][1].a > 0 and rows[k][1].b < 0 and
            inside(i, j) and inside(j, k)]
    strict = [(i, j, k) for i, j, k in weak
              if rows[i][2]+rows[j][2]+rows[k][2] == "-+-"]
    assert len(weak) == 405 and len(strict) == 19
    used = {i for t in weak for i in t}
    assert used == {i for t in strict for i in t}
    assert len(used) == 21
    return rows, strict, used


def test_chord_lifts():
    rows, strict, used = weak_rows()
    assert len({(i, k) for i, j, k in strict}) == 1
    assert all(rows[i][3] == rows[k][3] == 1 for i, j, k in strict)
    assert sum(rows[j][3] for i, j, k in strict) == -1
    for triple in strict:
        for i, j in combinations(triple, 2):
            x, y = rows[i][:2]
            a, b = rows[j][:2]
            delta = chord_seed(b, y) - chord_seed(x, a)
            assert 138*S < delta.a <= delta.b < 188*S
    a, b = rows[strict[0][2]][:2]
    p = angle(b) - angle(a)
    assert -S < a.a <= a.b < b.a <= b.b < -S//2
    assert 127*S < p.a <= p.b < 128*S
    base = radius(ONE.scale(1, 4)).inv() + radius(ONE.scale(9, 4))
    threshold = (LOG2.inv() * log(base * radius(ONE))).scale(360)
    assert 4728*S < 100*threshold.a <= 100*threshold.b < 4729*S
    print(len(used), "rows in 405 weak triples, 57 real chord lifts, 19 strict starts")


def check_ray(a, b, side):
    A = point(a)
    B = point(b)
    V = ONE-A[0], -A[1]
    end = B[0]+V[0].scale(101, 100), B[1]+V[1].scale(101, 100)
    assert norm(end).b < S and norm(B).b < S
    assert rad(b).b < rad(a).a and 100*rad(a).a > 65*S

    def check(r, level=0):
        D = point(-r)
        x, y = D[0]-B[0], D[1]-B[1]
        if (y*V[0]-x*V[1]).sign():
            return 1
        u = (x*V[0]+y*V[1])*norm(V).inv()
        if u.b < 0 or 100*u.a > 101*S:
            return 1
        if side == "-" and 100*u.b < 95*S:
            return 1
        assert level < 24
        m = (r.a+r.b)//2
        return check(R(r.a, m), level+1) + check(R(m, r.b), level+1)
    return check(R(rad(a).a, S))


def test_ray_gap():
    rows, strict, used = weak_rows()
    assert len([i for i in used if rows[i][2] == "-"]) == 2
    assert 65**20*2**13 > 100**20
    print("Height exclusion boxes", sum(check_ray(*rows[i][:3]) for i in used))


def test_no_incoming_upper_mark():
    seen = 0
    for s, j, inside, pos, d, b, a, c, hit in roots(4, 1, "diagonal"):
        v, m = triangle_data(s, j, inside, b, a, c, hit)
        if tuple(int(i == m)-w for i, w in enumerate(v)) != (-1, 1, 0):
            continue
        if m == 1:
            assert j == 1 and not inside
        else:
            assert m == 0 and inside and j == 0
            assert s.b < 0 and b[1] == -1
            seen += 1
    assert seen == 2


def test_inner_pivot_winding():
    g = radius(ONE.scale(5, 4)) + radius(ONE.scale(3, 2))
    other = (LOG2.inv() * log(g)).scale(360)
    threshold = ONE.scale(225) - other
    assert 11200*S < 100*threshold.a <= 100*threshold.b < 11202*S
    assert threshold.b < other.a <= other.b < 113*S
