"""Ten exact affine stages from the lower exit to a square on the other arc."""

from fractions import Fraction as F
from pathlib import Path
import runpy

gap = runpy.run_path(str(Path(__file__).with_name("test_full_support_gap.py")))
point, turn, sub = gap["point"], gap["turn"], gap["sub"]
add, corners = gap["add"], gap["corners"]

# U, B, P, Q in this order. The four digits index the polygon edges.
# The four following columns are the parameters of those marks.
KNOTS = """
2084 58/75 11/25 1/250 3/5
2084 341/441 323/735 0 88/147
2074 313/347 102/347 229/347 1
2075 1 1989/8600 953/1720 153/1720
3075 1 573/8600 521/1720 441/1720
4075 191/956 0 139/956 441/956
4875 3/5 287/2200 14/55 259/440
4875 631/956 0 259/956 581/956
4775 1 503/568 47/568 513/568
5775 235/2753 2232/2753 0 2746/2753
5765 2857/33809 25947/33809 30740/33809 32431/33809
""".strip().splitlines()


def test_equal_split_continuation():
    previous = None
    for j, row in enumerate(KNOTS):
        edges, *fractions = row.split()
        params = tuple(map(F, fractions))
        assert len(params) == len(edges) == 4
        assert all(0 <= z <= 1 for z in params)
        pts = tuple(point(int(i), z) for i, z in zip(edges, params))
        if previous is not None:
            # Two endpoints on a common polygon edge give its whole subsegment.
            for x, y in zip(previous, pts):
                assert any(gap["on_edge"](x, i) and gap["on_edge"](y, i) for i in range(9))
        previous = pts
        u, base, p, q = pts
        s, d = u[0] - base[0], base[1] - u[1]
        assert s >= F(359, 25) > 14
        p0, q0 = corners(u, base)
        a = p[1] - p0[1]
        assert sub(p, p0) == (-a, a)
        assert sub(q, q0) == (a, a)
        assert sub(p, u) == turn(sub(q, base))
        assert sub(add(u, p), add(base, q)) == (-2*a, 0)
        if j in (0, 6):
            assert d == 0
        elif j < 6:
            assert d > 0
        else:
            assert d < 0
        if j == 5:
            assert base == (0, 0)
        if j == 8:
            assert u == (30, 6)
        if j < 10:
            assert a > 0
        else:
            assert a == 0
            assert len({u, base, p, q}) == 4
    assert len(KNOTS) == 11


def test_extended_arc_bounds():
    # Extend U past the right support to the highest vertex. Let B
    # travel from V0 through V8 to V7. All estimates hold by affinity.
    v = gap["V"]
    uarc = v[2:7]
    barc = (v[0], v[8], v[7])
    assert min(x for x, _ in uarc) - max(x for x, _ in barc) == 11
    assert min(y for _, y in barc) > v[2][1]
    assert v[2][0] == max(x for x, _ in v)
    assert v[6][1] == max(y for _, y in v)
    assert v[7][1] + 11 > v[6][1]
    assert min(y for _, y in v[5:7]) > v[0][1]
