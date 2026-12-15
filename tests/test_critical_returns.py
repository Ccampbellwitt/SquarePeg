"""Exact checks for the minimum family in K114, using rational arithmetic."""

from fractions import Fraction as F


def roof(t):
    t = abs(t)
    if t <= F(1, 2):
        return F(3, 4) + t / 2
    if t <= F(5, 6):
        return F(5, 4) - t / 2
    if t <= 1:
        return F(5, 2) - 2 * t
    return (F(5, 2) - t) / 3


ROWS = [
    tuple(map(F, row.split()))
    for row in (
        "0 -19/16 19/16",
        "1/6 -1 3/2",
        "2/9 -5/6 23/12",
        "1/2 -1/2 5/2",
        "5/6 -1/42 17/7",
        "27/32 0 77/32",
        "1 1/2 5/2",
        "5/4 5/6 5/2",
        "10/7 1 16/7",
        "5/2 5/2 5/2",
    )
]


def test_exact_path():
    tip = F(5, 2)
    corners = (F(0), F(1, 2), F(5, 6), F(1), tip)
    assert ROWS[0][0] == 0 and ROWS[0][1] == -ROWS[0][2]
    assert ROWS[-1] == (tip, tip, tip)
    for start, end in zip(ROWS, ROWS[1:]):
        assert start[0] < end[0]
        for left, right in zip(start, end):
            assert max(abs(left), abs(right)) <= tip
            for knot in corners:
                for k in (knot, -knot):
                    assert not min(left, right) < k < max(left, right)
    for x, b, c in ROWS:
        y, z, w = roof(x), -roof(b), -roof(c)
        assert (x + y - z, y + b - x) == (c, w)
        if x == tip:
            continue
        assert b < x < c and x - b <= c - x
        qx, qy = b + c - x, z + w - y
        if x <= 1:
            assert qy < -1
        if x >= 1:
            assert 1 <= qx <= tip and qy < (qx - tip) / 3
        leg_sq = (x - b)**2 + (y - z)**2
        assert leg_sq <= 5
        assert (leg_sq == 5) == (x == F(1, 2))
        if leg_sq == 5:
            assert (x, y) == (-b, -z) == (F(1, 2), F(1))
            assert (qx, qy) == (F(3, 2), F(-2))
            assert (c, w) != (-x, -y)
    assert roof(F(5, 6)) == F(5, 6)


def test_radial_lower_bound():
    # Minimum squared radius of each of the three outer edges.
    for lo, hi in [(F(1, 2), F(5, 6)), (F(5, 6), F(1)), (F(1), F(5, 2))]:
        slope = (roof(hi) - roof(lo)) / (hi - lo)
        intercept = roof(lo) - slope * lo
        t = min(hi, max(lo, -slope * intercept / (1 + slope**2)))
        assert t**2 + roof(t)**2 >= F(5, 4)
    # The perpendicular vertex lies strictly above the roof in the
    # open inner interval. Compare the two affine formulas at the ends.
    for x in (-F(1, 2), F(0), F(1, 2)):
        y = roof(x)
        assert F(3, 2) <= x + 2*y <= F(5, 2)
        slack = y - 2*x - roof(x + 2*y)
        assert slack >= 0 and (slack == 0) == (x == F(1, 2))
