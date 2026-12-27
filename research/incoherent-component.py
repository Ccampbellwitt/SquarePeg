"""A compact circle with no connected joining subset in either pivot half.

All coordinates and parameters are rational. Run with assertions enabled.
The geometric deduction is in c4-incoherent-component.md.
"""
from collections import defaultdict
from fractions import Fraction as F

from compact_parent_data import (
    S, W as original, add, check_boundary, check_square, dist2, edges, proj,
    rot, scale, separate, sub, unrot, wind,
)

# Two broken lines meeting exactly at a prescribed new mark.
first = [0, 6, 32, 36, 12, 22, 2, 14, 18, 60]
second = [-99, 13, 33, 31, 35, 5, 29, 15, 37, 81]
t0 = 5 + F(17, 44)
q0 = 22 - 20*F(17, 44)


def point(t, q):
    x = S + F(1, 4)*(t-t0)
    return x, (x-S+F(1, 100)*(q-q0))/4


def patch(values):
    return ([point(i, q) for i, q in enumerate(values[:6])]
            + [point(t0, q0)]
            + [point(i, q) for i, q in enumerate(values[6:], 6)])


W = (original[:9] + [point(-60, -10)] + patch(first) + original[10:17]
     + list(map(rot, patch(second))) + original[18:])
B, R, C, D = 16, 23, 34, 41
assert len(W) == 52
P, Q = check_boundary(W, B, R, C, D)


def track(i):
    """Use X on [6,24], and U = −iY on [27,44]."""
    return W[i] if i < 25 else unrot(W[i])


def level(i):
    return proj(track(i))


def position(t):
    i = int(t)
    return add(track(i), scale(t-i, sub(track(i+1), track(i))))


def values(p):
    x, u = map(position, p)
    coefficient = F(x[0]-u[0], 8)
    h = scale(coefficient, (5, -3))
    assert sub(rot(u), h) == rot(sub(x, h))
    return coefficient, sub(add(x, rot(u)), h), sub(x, h)


# Clip the equality of projections to each of 18*17 closed cells.
# Singletons cannot add a branch. Nonzero slopes exclude whole grid edges.
graph = defaultdict(set)
for i in range(6, 24):
    for j in range(27, 44):
        ends = set()
        assert level(i+1) != level(i) and level(j+1) != level(j)
        for r in (i, i+1):
            s = j + F(level(r)-level(j), level(j+1)-level(j))
            if j <= s <= j+1:
                ends.add((r, s))
        for s in (j, j+1):
            r = i + F(level(s)-level(i), level(i+1)-level(i))
            if i <= r <= i+1:
                ends.add((r, s))
        assert len(ends) <= 2
        if len(ends) == 2:
            a, b = ends
            graph[a].add(b)
            graph[b].add(a)

# Fix the direction at the first vertex, independent of set iteration order.
path = [(B, C)]
while True:
    t = path[-1]
    assert len(graph[t]) == 2
    successor = (max(graph[t]) if len(path) == 1 else
                 next(q for q in graph[t] if q != path[-2]))
    if successor == path[0]:
        break
    assert successor not in path
    path.append(successor)

assert len(graph) == 95 and len(path) == 91 and path[36] == (R, D)
assert max(abs(values(p)[0]) for p in path) == F(8990915, 2465408)
assert values(path[0])[1] == P and values(path[36])[1] == Q
signs = [(values(p)[0] > 0)-(values(p)[0] < 0) for p in path]
assert [i for i, sign in enumerate(signs) if not sign] == [0, 36]
assert set(signs[1:36]) == set(signs[37:]) == {1, -1}
print("Cycle vertices", len(path))
print("Signs", ''.join('0+-'[s] for s in signs))

leg2, clearance2, extra = [], [], {}
for i, (p, q) in enumerate(edges(path+[path[0]])):
    l, a, x = values(p)
    m, b, y = values(q)
    assert 6 < p[0] < 24 and 27 < p[1] < 44 and -6 < l < 6
    assert wind(W, a) == 1
    leg2.append(dist2(x, y, (0, 0)))
    for c, d in edges(W):
        assert separate(a, b, c, d)
        clearance2.extend([dist2(a, b, c), dist2(a, b, d),
                           dist2(c, d, a), dist2(c, d, b)])
    if l*m < 0:
        w = add(p, scale(l/(l-m), sub(q, p)))
        assert w[0] < B and w[1] < C and values(w)[0] == 0
        extra[i] = w

assert extra == {
    3: (F(583, 40), F(1303, 40)),
    5: (F(369, 28), F(873, 28)),
    67: (F(1159, 106), F(3067, 106)),
    71: (F(73, 6), F(181, 6)),
}
assert min(leg2) > (S//5)**2 and min(clearance2) > (S//50)**2
print("Additional wall points", len(extra))
print("Minimum squared leg", min(leg2)/S**2)
print("Minimum squared clearance", min(clearance2)/S**2)

check_square(W, [
    (21, F(1017167745472952201, 2624478567382781834)),
    (25, F(20945846806498133595, 49865092780272854846)),
    (27, F(281317440448000000, 1312239283691390917)),
    (27, F(1277195679944800000, 1312239283691390917)),
])
print("Verified both signs on both arcs and a separate square.")
