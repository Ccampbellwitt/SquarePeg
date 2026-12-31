"""Exact wall and unfiltered isolation checks for direct diagonal extraction.

The common model has departure phase 0 and arrival phase 216 degrees.
Each box has half-width 2 in units of 1/10000. At an A zero the
enumerator has slots (B,A,C), and at a Q zero it has slots (C,Q,B).
"""
from collections import Counter

from spiral_intervals import HALF_K, ONE, PI, R, S, add, cis, log, mul, phase
from test_angle_lifts import prediction
from test_return_classes import reading
from test_spiral_degrees import roots


BOXES = ((-5125, 1, 1), (4991, 0, -1), (7036, 0, 1))


def in_box(k, w):
    if 10000*w.b < (k-2)*S or (k+2)*S < 10000*w.a:
        return False
    assert (k-2)*S < 10000*w.a and 10000*w.b < (k+2)*S
    return True


def wall(k, bit):
    """Normalize by an outgoing C of radius 1, test A or Q."""
    r = ONE.scale(abs(k), 10000)
    theta = -(log(r)*HALF_K).scale(2)
    if k < 0:
        theta = theta + PI.scale(6, 5)
    b = mul((r, R(0)), cis(theta))
    half = ONE.scale(1, 2)
    i = 1 if bit else -1
    z = add(mul((half, half.scale(-i)), b), (half, half.scale(i)))
    x, y = phase(z, 1)
    # Strict membership in the open sector from 0 to 216 degrees.
    t = mul((x, y), cis(-PI.scale(6, 5)))[1]
    if y.a > 0 or t.b < 0:
        return 1
    assert y.b < 0 and t.a > 0
    return -1


def test_direct_walls():
    for k, bit, sign in BOXES:
        assert (wall(k-2, bit), wall(k+2, bit)) == (-sign, sign)
    # The same orientation at both ends after folding the coordinate.
    for d, e in ((4989, 4993), (7038, 7034)):
        assert (min(d, 12027-d), min(e, 12027-e)) == (4989, 4993)
        assert (wall(d, 0), wall(e, 0)) == (1, -1)


def test_direct_boxes():
    counts = Counter()
    for st, bit, mid, out, sign, b, a, c, hit in roots(4, 1, "diagonal"):
        counts["all"] += 1
        u, j, v = -st-ONE.scale(bit), -hit, -st-ONE.scale(1-bit)
        # Earlier and later endpoints in the small parameter chart.
        early, late = (u, v) if bit else (v, u)
        assert early.b < late.a and early.sign() and late.sign() and j.sign()
        assert (j.b < early.a or j.a > late.b
                or (early.b < j.a and j.b < late.a))
        assert mid == (early.b < j.a and j.b < late.a)
        # Count both enumerator orders before testing any labels.
        boxes = []
        if late.a > 0:
            w = early * late.inv()
            for k, slot, jump in BOXES:
                if slot == bit and in_box(k, w):
                    assert sign == jump
                    boxes.append(k)
                    counts[k] += 1
        n = reading(a, b, c, -90), reading(b, c, a, -45), reading(c, a, b, -45)
        cyclic = (j.b < u.a and u.b < v.a or u.b < v.a and v.b < j.a
                  or v.b < j.a and j.b < u.a)
        if cyclic and out and n[1] == -405:
            counts["E"] += 1
            assert n == (270, -405, -45) and bit and j.b < u.a and v.a > 0
            if u.b < 0:
                assert boxes == [-5125]
                assert 1950*(-u).b < 1000*v.a and 1000*v.b < 1960*(-u).a
                assert 1270*(-u).b < 1000*(-j).a and 1000*(-j).b < 1280*(-u).a
            else:
                assert 50*S < 100*w.a and 100*w.b < 68*S and not boxes
            if j.a > 0:
                assert 2*j.b < v.a
            else:
                assert 1000*v.b < 1557*(-j).a
        elif not bit and out and not mid and n[2] == 315:
            counts["Y lower"] += 1
            assert n == (-90, -45, 315) and j.b < v.a and u.a > 0
            if v.b < 0:
                assert 100*w.b < -52*S and not boxes
            else:
                assert boxes in ([4991], [7036])
        else:
            assert not boxes

        if bit and out and mid and n[2] == 315:
            # At a high-gap Q contact physical B is later than C.
            counts["Y upper"] += 1
            assert u.b < j.a and j.b < v.a
            if v.b < 0:
                counts["Y upper incoming"] += 1

        if out or n != (270, -45, -45):
            continue
        arg, r2 = prediction(b, c)
        q = r2, arg
        h = reading(a, b, q, -45), reading(b, a, q, 90), reading(c, a, q, -90)
        if h == (-45, -270, -90):
            counts["R"] += 1
            assert bit and mid and 0 < j.a and 100*v.b < 117*j.a
            if u.b < 0:
                counts["R start"] += 1
                assert 158*(-u).b < 100*j.a and 100*j.b < 160*(-u).a
                assert 182*(-u).b < 100*v.a and 100*v.b < 183*(-u).a
            else:
                assert 121*u.b < 100*j.a
        if h == (315, 90, 270) and j.b < 0 and 100*(-u).b < 170*(-j).a:
            counts["L start"] += 1
            assert 162*(-j).b < 100*v.a and 100*v.b < 164*(-j).a
    assert counts == {
        "all": 164, -5125: 1, 4991: 1, 7036: 1, "E": 5,
        "Y lower": 3, "Y upper": 6, "Y upper incoming": 2,
        "R": 4, "R start": 1, "L start": 1,
    }
