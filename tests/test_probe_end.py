"""Integer checks for the two auxiliary triangles and the last reverse test.

All radii are normalized at one positive limiting 216-degree tip.
The diagonal enumerator is used in both orders, including for the
comparison in which the input pair is a side.
"""
from collections import Counter

from spiral_intervals import HALF_K, ONE, PI, R, S, add, cis, log, mul, phase
from test_angle_lifts import prediction
from test_return_classes import reading
from test_spiral_degrees import roots


def inside(x, lo, hi):
    """Strict inclusion in a window given in thousandths."""
    if lo*S < 1000*x.a and 1000*x.b < hi*S:
        return True
    assert 1000*x.b < lo*S or hi*S < 1000*x.a
    return False


def test_probe_and_reverse():
    counts = Counter()
    for st, bit, mid, out, sign, b, a, c, hit in roots(4, 1, "diagonal"):
        counts["all"] += 1
        # In slots (U,A,V) the right mark is A and V-A=i(U-A).
        u, d, v = -st-ONE.scale(bit), -hit, -st-ONE.scale(1-bit)
        assert all(t.sign() for t in (u, d, v))
        n = reading(a, b, c, -90), reading(b, c, a, -45), reading(c, a, b, -45)
        if out and n == (270, -405, -45):
            counts["E"] += 1
            if d.b < 0:
                counts["incoming E"] += 1
                assert v.a > 0 and 1000*v.b < 1557*(-d).a

        # Identify the raw boxes BEFORE imposing any labels.
        if v.b < 0 and not bit:
            w = u * (-v).inv()
            if inside(w, 1350, 1370) or inside(w, 1900, 1950):
                counts["raw Y"] += 1
                assert not mid and n[2] == 315
                assert inside(w, 1900, 1950) == out
        if bit and u.b < 0:
            w = v * (-u).inv()
            if inside(w, 1815, 1830):
                counts["raw R"] += 1
                assert mid and not out and sign == -1 and n == (270, -45, -45)
                ang, q2 = prediction(b, c)
                q = q2, ang
                assert (reading(a, b, q, -45), reading(b, a, q, 90),
                        reading(c, a, q, -90)) == (-45, -270, -90)
        if d.b < 0 and inside((-u) * (-d).inv(), 1615, 1625):
            counts["raw L"] += 1
            assert mid and not out and n[0] == 270
            ang, q2 = prediction(b, c)
            assert reading(c, a, (q2, ang), -90) == 270

        # Y is tested on the short forward arc BC with B incoming.
        # Slots are now (C,J,B), so the B reading is the third entry.
        if not bit and not mid and v.b < 0 and n[2] == 315:
            counts["Y"] += 1
            assert u.a > 0 and d.b < v.a
            w = u * (-v).inv()
            if 1000*w.a > 2050*S:
                continue
            assert 1000*w.b < 2050*S
            counts["Y minus" if out else "Y plus"] += 1
            ratio = (-d) * (-v).inv()
            if out:
                assert sign == -1 and inside(w, 1900, 1950)
                assert inside(ratio, 1656, 1658)
            else:
                assert sign == 1 and inside(w, 1350, 1370)
                assert inside(ratio, 1035, 1038)

        # Only middle order, missing sign and two readings for L.
        if not mid or out or n[0] != 270:
            continue
        ang, q2 = prediction(b, c)
        if reading(c, a, (q2, ang), -90) != 270:
            continue
        counts["L"] += 1
        assert bit and v.a > 0 and u.b < 0
        if d.a > 0:
            continue
        counts["incoming L"] += 1
        assert 1000*v.a > 1627*(-d).b
        if 100*(-u).a > 170*(-d).b:
            continue
        counts["selected L"] += 1
        assert inside((-u) * (-d).inv(), 1615, 1625)
    assert counts == {
        "all": 164, "E": 5, "incoming E": 3,
        "raw Y": 2, "raw R": 1, "raw L": 1,
        "Y": 5, "Y minus": 1, "Y plus": 1,
        "L": 14, "incoming L": 7, "selected L": 1,
    }


def diagonal_wall(k, j):
    """Normalize by the incoming B. The outgoing C is at w=k/1000."""
    w = ONE.scale(k, 1000)
    c = mul((w, R(0)), cis(-PI.scale(6, 5)-(log(w)*HALF_K).scale(2)))
    half = ONE.scale(1, 2)
    target = add((half, half.scale(-j)), mul((half, half.scale(j)), c))
    x, y = phase(target, 1)
    if j == 1:  # A near the outgoing arm
        x, y = mul((x, y), cis(PI.scale(6, 5)))
    else:       # J near the incoming arm
        y = -y
    assert x.a > 0
    return y.sign()


def reverse_wall(w):
    """Normalize by the incoming A and test V on the outgoing arm."""
    u = mul((w, R(0)), cis(-(log(w)*HALF_K).scale(2)))
    v = ONE-u[1], u[0]-ONE
    x, y = mul(phase(v, 1), cis(PI.scale(6, 5)))
    assert x.a > 0
    return u, v, y


def test_inside_positive_signs():
    assert [diagonal_wall(k, -1) for k in (1350, 1370)] == [-1, 1]
    assert [diagonal_wall(k, 1) for k in (1815, 1830)] == [1, -1]
    assert [diagonal_wall(k, -1) for k in (1900, 1950)] == [1, -1]
    # Travel from Y minus to Y plus. The radial ratio decreases at
    # the endpoints, with arbitrary backtracking in between.
    assert [reverse_wall(ONE.scale(k, 1000))[2].sign() for k in (1625, 1615)] == [-1, 1]
    for k in range(1615, 1625):
        u, v, y = reverse_wall(R(k*S//1000, (k+1)*S//1000))
        # Derivative of the lifted phase has the sign of Re(U/V).
        assert (u[0]*v[0]+u[1]*v[1]).b < 0
        assert -S//2 < y.a and y.b < S//2
