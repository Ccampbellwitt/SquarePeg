#!/usr/bin/env python3
"""Pass 52 exact checks: triangulation of the split-lobe polygon.

All arithmetic is exact in Z[sqrt(3)] on the scaled-by-20 integer
vertices VZ from SquarePeg/SplitLobe.lean.  Ear clipping produces
19 CCW triangles; we verify exactly:
  * every triangle is CCW (positive determinant),
  * boundary directed edges are exactly the 21 polygon edges,
  * interior directed edges pair up with their reversals (18 pairs),
  * sum of triangle determinants = polygon signed-area determinant,
  * every pair of triangles has a separating edge (an edge of one
    triangle with all vertices of the other on its outer side),
    so interiors are pairwise disjoint,
  * the predictions P and P*R lie strictly inside exactly one
    triangle each, and a far-away point inside none.
The Lean module SquarePeg/TriangleWinding.lean mirrors the triangle
list and the separating-edge check as `decide` certificates.
"""
from collections import Counter

# Vertices VZ scaled by 20: ((re_a, re_b), (im_a, im_b)), value a + b*sqrt(3).
VZ = [((0, 0), (0, 0)), ((-5, 0), (0, 5)), ((20, 0), (0, 0)),
      ((0, 5), (5, 0)), ((10, 0), (0, 10)), ((11, 0), (23, 0)),
      ((-2, 0), (36, 0)), ((-17, 0), (24, 0)), ((0, 0), (20, 0)),
      ((0, -10), (10, 0)), ((-30, 0), (16, 0)), ((-30, 0), (-10, 0)),
      ((-14, 0), (-7, 0)), ((12, 0), (-16, 0)), ((32, 0), (-7, 0)),
      ((32, 0), (32, 0)), ((15, 0), (32, 0)), ((12, 0), (22, 0)),
      ((18, 0), (11, 0)), ((25, 0), (2, 0)), ((25, 0), (-9, 0))]

PZ = ((20, 0), (20, 0))        # P = 1 + i, scaled
PRZ = ((10, -10), (10, 10))    # P * R, scaled
FAR = ((200, 0), (0, 0))       # far east point, scaled


def zadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def zsub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def zmul(a, b):
    return (a[0] * b[0] + 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def zsign(q):
    a, b = q
    if a == 0 and b == 0:
        return 0
    if b == 0:
        return 1 if a > 0 else -1
    if a == 0:
        return 1 if b > 0 else -1
    if (a > 0) == (b > 0):
        return 1 if a > 0 else -1
    if a * a > 3 * b * b:
        return 1 if a > 0 else -1
    return 1 if b > 0 else -1


def psub(p, q):
    return (zsub(p[0], q[0]), zsub(p[1], q[1]))


def det_z(a, b):
    return zsub(zmul(a[0], b[1]), zmul(a[1], b[0]))


def orient_pts(p, q, r):
    """Sign of det(q - p, r - p) for scaled points."""
    return zsign(det_z(psub(q, p), psub(r, p)))


def orient(i, j, k):
    return orient_pts(VZ[i], VZ[j], VZ[k])


def det_val(i, j, k):
    return det_z(psub(VZ[j], VZ[i]), psub(VZ[k], VZ[i]))


def main():
    # Polygon orientation and signed area (exact).
    total = (0, 0)
    for i in range(21):
        total = zadd(total, det_z(VZ[i], VZ[(i + 1) % 21]))
    assert zsign(total) == 1, "polygon is CCW"
    print("polygon signed-area determinant (scaled):", total)

    # Ear clipping with exact predicates.  An ear (a, b, c) is CCW
    # and no other remaining vertex lies in its closed triangle.
    idx = list(range(21))
    tris = []
    while len(idx) > 3:
        n = len(idx)
        for t in range(n):
            a, b, c = idx[t - 1], idx[t], idx[(t + 1) % n]
            if orient(a, b, c) <= 0:
                continue
            if any(p not in (a, b, c)
                   and orient(a, b, p) >= 0
                   and orient(b, c, p) >= 0
                   and orient(c, a, p) >= 0
                   for p in idx):
                continue
            tris.append((a, b, c))
            idx.pop(t)
            break
        else:
            raise AssertionError("ear clipping stuck")
    tris.append(tuple(idx))
    assert len(tris) == 19
    print("triangles:", tris)

    # Every triangle CCW.
    assert all(orient(*t) == 1 for t in tris)

    # Directed edge accounting: boundary = polygon edges exactly,
    # interior edges pair with reversals.
    edges = Counter()
    for a, b, c in tris:
        for e in [(a, b), (b, c), (c, a)]:
            edges[e] += 1
    assert sum(edges.values()) == 57
    boundary = sorted(e for e in edges if edges[(e[1], e[0])] == 0)
    polygon = sorted((i, (i + 1) % 21) for i in range(21))
    assert boundary == polygon, boundary
    interior = [e for e in edges if edges[(e[1], e[0])] > 0]
    assert len(interior) == 36
    assert all(edges[e] == 1 for e in edges)
    print("boundary edges = polygon edges; 18 interior pairs")

    # Area: sum of triangle determinants = polygon determinant.
    area = (0, 0)
    for t in tris:
        area = zadd(area, det_val(*t))
    assert area == total
    print("area sum exact:", area)

    # Separating edge for every pair: an edge of one triangle with
    # all vertices of the other on its outer (nonpositive) side.
    def sep_cert(t1, t2):
        for which, (ta, tb) in enumerate([(t1, t2), (t2, t1)]):
            for e in range(3):
                a, b = ta[e], ta[(e + 1) % 3]
                if all(orient(a, b, v) <= 0 for v in tb):
                    return (which, e)
        return None

    for i in range(19):
        for j in range(i + 1, 19):
            assert sep_cert(tris[i], tris[j]) is not None, (i, j)
    print("separating-edge certificates: all 171 pairs")

    # Indicator sanity: predictions inside exactly one triangle,
    # far point inside none (strict barycentric signs, exact).
    def inside_count(pt):
        return sum(
            1 for a, b, c in tris
            if orient_pts(VZ[a], VZ[b], pt) > 0
            and orient_pts(VZ[b], VZ[c], pt) > 0
            and orient_pts(VZ[c], VZ[a], pt) > 0)

    assert inside_count(PZ) == 1
    assert inside_count(PRZ) == 1
    assert inside_count(FAR) == 0
    print("indicator: P, P*R inside exactly one triangle; far point none")
    print("all exact checks passed")


if __name__ == "__main__":
    main()
