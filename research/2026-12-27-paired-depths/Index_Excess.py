"""Exact arithmetic for a finite-band obstruction to pointwise signed cancellation.

Use Python 3, no third-party dependencies. Coordinates (z, y) mean depth
4 + z/10000 and signed height y/10000, positive downwards. The two arcs are
(z, -f(z)) and (z, g(z)). This checks inequalities for a local example only.
It makes no assertion about a closed curve or continuation to a tip.
"""

from fractions import Fraction as F
from itertools import product
from typing import NamedTuple


def vertices(rows):
    return [(F(x), F(y)) for x, y in rows]


UPPER = vertices([(-680, "196.6"), (-200, 199), (0, 299),
                  (200, 201), (300, "201.5")])
LOWER = vertices([(-680, "386.925"), ("126.5", 24), (152, "76.02")])
BAND = F(-130), F(152)
CENTER = F("-123.5"), F(1)
RADIUS = F(1, 100)


class Edge(NamedTuple):
    left: F
    right: F
    slope: F
    intercept: F

    def line(self, x):
        return self.slope * x + self.intercept


def edges(points):
    for (a, u), (b, v) in zip(points, points[1:]):
        assert a < b
        m = (v - u) / (b - a)
        yield Edge(a, b, m, u - m * a)


F_EDGES = list(edges(UPPER))
G_EDGES = list(edges(LOWER))


def g(t):
    # Two increasing-in-slope pieces of a convex V, joined at the middle knot.
    assert LOWER[0][0] <= t <= LOWER[-1][0]
    return max(edge.line(t) for edge in G_EDGES)


def check_geometry():
    # Positive heights and the thin cone are affine tests on each segment.
    assert all(0 < 100 * y < 40000 + z for z, y in UPPER + LOWER)
    assert [e.slope for e in F_EDGES] == [F(".005"), F(".5"), F("-.49"), F(".005")]
    left, right = G_EDGES
    assert (left.slope, right.slope) == (F("-.45"), F("2.04"))
    assert all(g(t) == y for t, y in LOWER)

    # Every secant slope lies in the interval of edge slopes. Even the most
    # negative product is > -1, so neither graph contains a right angle.
    for pieces in (F_EDGES, G_EDGES):
        assert min(e.slope * d.slope for e, d in product(pieces, repeat=2)) > -1
    # Opposite vertices on each graph would have unequal midpoint heights.
    # With adjacent upper vertices s > r, only the downward translation
    # (D,h) can reach the other graph. The resulting P,T are tested below.

    lo, hi = F(196), F(299)
    assert all(lo <= y <= hi for _, y in UPPER)
    assert max(abs(e.slope) for e in F_EDGES) <= F(1, 2)
    # For x=t-h, h=f(s)+v and w=v+f(s)-f(r), the lower gap satisfies
    # g(x)-w >= left.line(t) - (1 + left.slope)*(f(s)+v) + f(r).
    # When v <= g(t), replacing f(s),v by upper bounds gives a piecewise
    # affine lower bound in t. Its minimum on the entire lower arm is at a knot.
    factor = 1 + left.slope
    assert factor > 0
    margin = min(left.line(t) - factor * (hi + g(t)) + lo for t, _ in LOWER)
    assert margin == F(283, 125) > 0
    print("Thin cone and square exclusion checks pass. Lower gap >=", margin)

    # Extend f constantly only for the intermediate value argument. For any
    # t in BAND and -f(t) < v <= g(t), the continuous expression
    # s + f(s) - f(s-f(s)-v) - t brackets zero at s=t +/- (hi-lo).
    # Every zero has |s-t| <= hi-lo. At either output (z,y),
    # y+f(z)=(1+mn)h for secants m,n of f, with 1+mn >= 3/4.
    # Thus h>0, r=s-h<s, x=t-h<t and w>-f(x). Check that the parameters
    # and x lie on the real arcs, so the positive lower gap makes T interior.
    a, b = BAND
    assert LOWER[0][0] < a < b <= LOWER[-1][0]
    assert UPPER[0][0] < a < b <= UPPER[-1][0]
    h_max = hi + max(g(a), g(b))  # convexity of g
    shift = hi - lo
    assert UPPER[0][0] < a - shift - h_max and b + shift < UPPER[-1][0]
    assert max(LOWER[0][0], UPPER[0][0]) < a - h_max
    print("All-mark band bounds pass. r >=", a-shift-h_max, "x >=", a-h_max)
    return lo, hi


class Root(NamedTuple):
    r: F
    s: F
    t: F
    v: F
    J: F


def solve(r_edge, s_edge, x, w):
    """Invert T on a pair of unbounded affine lines, then check domains separately."""
    q, k = r_edge.slope, r_edge.intercept
    p, m = s_edge.slope, s_edge.intercept
    J = 1 + p - q + p * q
    assert J != 0
    r = (x - p * (k + w) - m + k) / J
    s = r + r_edge.line(r) + w
    h, D = s - r, s_edge.line(s) - r_edge.line(r)
    assert (r + D, h - r_edge.line(r)) == (x, w)
    return Root(r, s, s + D, h - s_edge.line(s), J)


def check_box(lo, hi):
    xc, wc = CENTER
    eps = RADIUS
    assert eps > 0
    corners = [(xc + dx, wc + dw) for dx, dw in product((-eps, eps), repeat=2)]
    # T is in the band interior. Even on the auxiliary constant extensions
    # all inverse pairs lie on the actual upper arc by r=x-D, s=r+f(r)+w.
    for x, w in corners:
        assert BAND[0] < x < BAND[1] and -lo < w < min(y for _, y in LOWER)
        assert UPPER[0][0] < x - (hi-lo) and x + (hi-lo) < UPPER[-1][0]
        assert lo + w > 0 and x + (hi-lo) + hi + w < UPPER[-1][0]

    # On each pair of affine pieces r,s,t,v are affine in (x,w), so a
    # uniform strict inequality at the four corners holds on the entire box.
    # Exclude unused pairs by ONE separating interval for all four corners.
    sheets = []
    for er, es in product(F_EDGES, repeat=2):
        rows = [solve(er, es, x, w) for x, w in corners]
        r0, r1 = min(z.r for z in rows), max(z.r for z in rows)
        s0, s1 = min(z.s for z in rows), max(z.s for z in rows)
        if r1 < er.left or er.right < r0 or s1 < es.left or es.right < s0:
            continue
        assert er.left < r0 <= r1 < er.right and es.left < s0 <= s1 < es.right
        assert all(z.r < z.s and BAND[0] < z.t < BAND[1] and -lo < z.v for z in rows)
        # g(t)-v is a maximum of two affine functions. For inclusion, one
        # fixed line must suffice everywhere. For exclusion both must fail.
        keep = any(all(e.line(z.t) > z.v for z in rows) for e in G_EDGES)
        if not keep:
            assert all(g(z.t) < z.v for z in rows)
        center = solve(er, es, xc, wc)
        assert keep == (g(center.t) > center.v)
        sheets.append((r0, r1, center, keep))
    sheets.sort()
    assert len(sheets) == 3
    assert all(a[1] < b[0] for a, b in zip(sheets, sheets[1:]))
    assert [z.J for _, _, z, _ in sheets] == [F(599, 400), F(-47, 200), F(203, 400)]
    assert [g(z.t) - z.v for _, _, z, _ in sheets] == [
        F(1649983, 11980), F(-1, 2), F(193, 406)]
    assert [keep for _, _, _, keep in sheets] == [True, False, True]
    count = sum(1 if z.J > 0 else -1 for _, _, z, keep in sheets if keep)
    assert count == 2
    print("Center T =", xc, wc)
    for _, _, z, keep in sheets:
        print("r =", z.r, "s =", z.s, "P =", z.t, z.v, "J =", z.J,
              "gap =", g(z.t) - z.v, "kept =", keep)
    print("Signed count =", count, "throughout the open box of radius", eps,
          "and area", (2 * eps)**2, "in scaled coordinates.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so all checks are active.")
    check_box(*check_geometry())
