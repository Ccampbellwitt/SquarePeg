"""Rational geometry for both compact parent circles.

Coordinates are in units of 1/10000. The two certificates use the
30-edge polygon below and a 51-edge modification, respectively.
"""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions for these checks.")

S = 10000
W = [(0, 0), (30, -18), (9976, -6), (18976, 3994), (1976, 994), (5976, 7995),
     (5984, 7997), (1984, 996), (18984, 3996), (10000, 0), (19000, 4000),
     (2000, 1000), (6000, 8000), (6008, 8003), (20000, 7000), (20000, 26000),
     (10000, 26000), (0, 10000), (-3998, 18992), (-998, 1992), (-8000, 6000),
     (-1002, 2008), (-4002, 19008), (-1, 10008), (-3, 10016), (-4004, 19016),
     (-1004, 2016), (-8005, 6016), (-7995, 5976), (-30, 18), (0, 0)]


def edges(v):
    return list(zip(v, v[1:]))


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def orient(a, b, c):
    return det(sub(b, a), sub(c, a))


def separate(a, b, c, d):
    return (orient(a, b, c)*orient(a, b, d) > 0
            or orient(c, d, a)*orient(c, d, b) > 0)


def wind(v, p):
    return sum(int(a[1] <= p[1] < b[1] and orient(a, b, p) > 0)
               - int(b[1] <= p[1] < a[1] and orient(a, b, p) < 0)
               for a, b in edges(v))


def dist2(a, b, p):
    u, v = sub(b, a), sub(p, a)
    if dot(u, v) <= 0:
        return F(dot(v, v))
    if dot(u, v) >= dot(u, u):
        w = sub(p, b)
        return F(dot(w, w))
    return F(det(u, v)**2, dot(u, u))


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def rot(a):
    return -a[1], a[0]


def scale(t, a):
    return t*a[0], t*a[1]


def unrot(a):
    return a[1], -a[0]


def proj(a):
    return -a[0] + 4*a[1]



def check_boundary(vertices, b, r, c, s):
    """Check simplicity, the marks, winding, phase signs, and open wings."""
    n = len(vertices) - 1
    assert vertices[-1] == vertices[0] == (0, 0)
    assert vertices[1] == (30, -18) and vertices[-2] == (-30, 18)
    for a, z, w in zip(vertices, vertices[1:], vertices[2:]):
        assert orient(a, z, w) or dot(sub(z, a), sub(w, z)) > 0
    for j, (a, z) in enumerate(edges(vertices)):
        assert a != z
        for k, (u, w) in enumerate(edges(vertices)):
            if j+1 < k < j+n-1:
                assert separate(a, z, u, w)

    R, C = vertices[r], vertices[c]
    assert vertices[b] == (S, 0) and C == (0, S) and vertices[s] == rot(R)
    assert dot(R, R) == S*S and R != vertices[b]
    P, Q = (S, S), add(R, rot(R))
    gap = vertices[r:c+1] + [R]
    for target in P, Q:
        assert all(dist2(a, z, target) > 0 for a, z in edges(vertices)+edges(gap))
        assert wind(vertices, target) == 1
    assert (wind(gap, P), wind(gap, Q)) == (1, 0)

    def cross(z):
        left, right = sub(z, P), sub(z, Q)
        return dot(left, right), det(right, left)

    assert cross(R) == cross(C)
    for i in b, r:
        loop = vertices[i:s+1] + [vertices[i]]
        for target in P, Q:
            assert dist2(vertices[s], vertices[i], target) > 0
            assert wind(loop, target) == 1
    assert cross(vertices[b]) == cross(vertices[s])
    assert dot(cross(R), cross(vertices[s])) > 0
    assert det(cross(R), cross(vertices[s])) > 0

    # Each open rotated wing misses the entire polygon.
    wings = [(list(map(rot, vertices[b:r+1])), 0),
             (list(map(unrot, vertices[c:s+1])), 1)]
    for wing, side in wings:
        for a, z in edges(vertices):
            for u, w in edges(wing):
                common = {a, z} & {u, w}
                if common:
                    assert len(common) == 1 and common <= {wing[0], wing[-1]}
                    assert orient(a, z, u) or orient(a, z, w)
                else:
                    assert separate(a, z, u, w)
        assert wind(vertices, wing[1]) == side
    return P, Q


def check_square(vertices, parameters):
    """Certify the independent square using its exact edge fractions."""
    points = []
    for i, t in parameters:
        assert 0 < t < 1
        points.append(add(vertices[i], scale(t, sub(vertices[i+1], vertices[i]))))
    a, b, c, d = points
    assert a != b and sub(d, a) == rot(sub(b, a)) and sub(c, d) == sub(b, a)
