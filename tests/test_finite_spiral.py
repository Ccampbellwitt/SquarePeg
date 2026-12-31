"""Fixed sides and parameter margins for the finite 216 degree chart."""
from spiral_intervals import ONE, S, norm
from test_angle_lifts import vertex
from test_return_classes import reading
from test_spiral_degrees import roots


def test_fixed_scale():
    """Every actual mark is close to the chart center at the deletion wall."""
    count = 0
    for _, _, _, _, _, b, a, c, _ in roots(4, 1, "diagonal"):
        count += 1
        x, y = vertex(b), vertex(c)
        z = vertex(a)
        # C-A=i(B-A) in the actual positive chart.
        assert not (y[0] - z[0] + x[1] - z[1]).sign()
        assert not (y[1] - z[1] - x[0] + z[0]).sign()
        side2 = norm((x[0] - z[0], x[1] - z[1]))
        assert all(0 < p[0].a <= p[0].b < 121 * side2.a for p in (a, b, c))
    assert count == 164


def test_seed_comparison():
    """Normalize at the single incoming E seed with C at parameter +1."""
    count = 0
    for st, bit, mid, exterior, _, b, a, c, hit in roots(4, 1, "diagonal"):
        if not bit or mid or not exterior or reading(b, c, a, -45) != -405:
            continue
        u, j, v = -st - ONE, -hit, -st
        if u.a > 0:
            continue
        assert j.b < u.a and u.b < 0 < v.a
        count += 1
        sigma = -u * v.inv()
        assert 5123*S < 10000*sigma.a and 10000*sigma.b < 5127*S
        assert 1950*sigma.b < 1000*S < 1960*sigma.a
        # The fixed incoming level precedes the probe foot. The base
        # of the first reverse side is strictly between that foot and 0.
        foot = -j * (-u).inv()
        assert 1270*S < 1000*foot.a <= 1000*foot.b < 1280*S
        assert 157*foot.a > 196*S
        assert 95*sigma.a > 40*S and 3*sigma.b < 2*S
    assert count == 1
