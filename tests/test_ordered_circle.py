"""Integer checks of the C4 ordered-circle obstruction at one parent.

One unit has length 50 in these coordinates. This polygon only tests
an attempted local inference. It need not exclude squares elsewhere.
"""

from fractions import Fraction
from itertools import combinations

P, C, D, B, X = (0, 0), (50, 0), (50, 50), (0, 50), (25, 0)
H, J = (-55, 100), (-55, -50)
BC = (B, (21, 1), (-45, -41), (-45, 91), (15, 60), C)
DX = (D, H, J, X)
POLYGON = (C, *DX, *BC)
EDGES = tuple(zip(POLYGON, POLYGON[1:]))


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def orient(a, b, c):
    return det(sub(b, a), sub(c, a))


def disjoint(a, b, c, d):
    """Sufficient strict separating-line test, including parallel lines."""
    return (
        orient(a, b, c) * orient(a, b, d) > 0
        or orient(c, d, a) * orient(c, d, b) > 0
        or any(
            max(a[j], b[j]) < min(c[j], d[j])
            or max(c[j], d[j]) < min(a[j], b[j])
            for j in (0, 1)
        )
    )


def winding(path, point):
    assert path[0] == path[-1]
    count = 0
    for a, b in zip(path, path[1:]):
        side = orient(a, b, point)
        assert side or dot(sub(a, point), sub(b, point)) > 0
        if a[1] <= point[1] < b[1] and side > 0:
            count += 1
        if b[1] <= point[1] < a[1] and side < 0:
            count -= 1
    return count


def squared(o, a):
    return dot(sub(a, o), sub(a, o))


def min_squared(o, a, b):
    v = sub(b, a)
    t = min(1, max(0, Fraction(dot(sub(o, a), v), dot(v, v))))
    return sum((a[j] + t * v[j] - o[j]) ** 2 for j in (0, 1))


def test_simple_positive_and_exterior():
    assert len(set(POLYGON[:-1])) == len(EDGES)
    for (i, (a, b)), (j, (c, d)) in combinations(enumerate(EDGES), 2):
        if j == i + 1:
            assert b == c and orient(a, b, d)
        elif i == 0 and j == len(EDGES) - 1:
            assert a == d and orient(c, a, b)
        else:
            assert disjoint(a, b, c, d)
    area = Fraction(sum(det(a, b) for a, b in EDGES), 2 * 50**2)
    assert area == Fraction(6129, 5000)
    assert winding(POLYGON, P) == 0


def test_oriented_labels_and_two_ordered_segment_hits():
    assert winding((*BC, B), D) == 0
    arc = (*DX, B, D)
    assert winding(arc, P) - winding(arc, C) == 1
    assert winding((C, D, C), P) - winding((C, D, C), B) == 0
    for a, b in ((D, H), (H, J)):
        assert disjoint(a, b, P, C)
    assert J[1] < 0 < B[1] and X[1] == 0 and 0 < X[0] < C[0]
    # The other arc enters first, on the descending edge.
    a, b = BC[1:3]
    assert b[1] < 0 < a[1]
    t = Fraction(a[1], a[1] - b[1])
    assert (a[0] + t * (b[0] - a[0])) / 50 == Fraction(68, 175) < Fraction(1, 2)


def test_only_long_unit_hits_in_the_opposite_order():
    for a, b in zip(DX, DX[1:]):
        assert disjoint(a, b, B, C)
        assert disjoint(a, b, P, B)
    for a, b in ((D, H), (H, J)):
        assert min_squared(P, a, b) > 50**2
    for a, b in ((H, J), (J, X)):
        assert min_squared(D, a, b) > 50**2
    # A line segment from strictly inside a disk to strictly outside
    # meets that circle once. U on DH comes before V on JX.
    assert squared(D, D) < 50**2 < squared(D, H)
    assert squared(P, X) < 50**2 < squared(P, J)
