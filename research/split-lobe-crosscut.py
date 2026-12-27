"""Exact shortest threshold chord for the unit-disk part of SplitLobe.

Reuse pass 51's scaled Z[sqrt(3)] data and operations. Its floating
diagnostics are ignored. All comparisons below use integer pairs.
Run with Python 3, assertions enabled.
"""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

with redirect_stdout(StringIO()):
    data = run_path(str(Path(__file__).with_name("2026-12-25-split-lobe-chart.py")))
V, P, Q, sub, det, mul, diff, sign = (
    data[k] for k in ("VZ", "PZ", "PRZ", "psub", "det_z", "zmul", "zsub", "zsign")
)
zero = (0, 0)
unit2 = (400, 0)
target2 = (400, -200)  # (20 * (sqrt(3)-1)/2)^2


def dot(a, b):
    return diff(mul(a[0], b[0]), mul(a[1], diff(zero, b[1])))


def jump(a, b, p):
    # Signed crossing of p + positive multiples of p. At vertices
    # count departure to the positive side or arrival from it.
    u, v = det(p, a), det(p, b)
    assert sign(u) or sign(v)
    if (sign(u) > 0) == (sign(v) > 0):
        return 0
    # At the intersection x, (v-u) p.(x-p) = v p.(a-p) - u p.(b-p).
    w = diff(mul(v, dot(p, sub(a, p))), mul(u, dot(p, sub(b, p))))
    assert sign(w)
    side = sign(diff(v, u))
    return side if sign(w) == side else 0


def disk_piece(a, b):
    # Return a covering segment for the portion inside the closed disk.
    # If the closest point is a unit endpoint, retain only that endpoint.
    for x, y in ((a, b), (b, a)):
        if sign(dot(x, sub(y, x))) >= 0:
            side = sign(diff(dot(x, x), unit2))
            if side > 0:
                return None
            if side == 0:
                return (x, x)
            return (a, b)
    v = sub(b, a)
    area = det(a, b)
    if sign(diff(mul(area, area), mul(unit2, dot(v, v)))) > 0:
        return None
    return (a, b)


def separated(ab, cd):
    # A projection onto one of these directions certifies the lower bound.
    for x, y in (ab, cd):
        u, v = sub(y, x)
        for axis in ((v, diff(zero, u)), (diff(zero, v), u)):
            if certifies(axis, ab, cd):
                return True
    return any(certifies(sub(c, a), ab, cd) for a in ab for c in cd)


def certifies(axis, ab, cd):
    d2 = dot(axis, axis)
    if not sign(d2):
        return False
    for a in ab:
        for b in cd:
            t = dot(axis, sub(b, a))
            if sign(t) <= 0 or sign(diff(mul(t, t), mul(target2, d2))) < 0:
                return False
    return True


labels = [0]
pieces = {0: [], -1: []}
for j, (a, b) in enumerate(zip(V, V[1:])):
    change = jump(a, b, P) - jump(a, b, Q)
    labels.append(labels[-1] + change)
    piece = disk_piece(a, b)
    if piece:
        assert not jump(a, b, P) and not jump(a, b, Q)
        pieces[labels[j]].append((j, piece))

assert labels[4] == 0 and labels[8] == -1 and labels[-1] == 0
for i, ab in pieces[0]:
    for j, cd in pieces[-1]:
        assert separated(ab, cd), (i, j)

# Equality at vertex 1 and midpoint of edge 8.
mid = tuple(diff(x, diff(zero, y)) for x, y in zip(V[8], V[9]))
twice_v = tuple(mul(x, (2, 0)) for x in V[1])
delta = sub(mid, twice_v)
assert sign(diff(dot(mid, mid), (1600, 0))) <= 0
assert sign(diff(dot(V[1], V[1]), unit2)) <= 0
assert dot(delta, delta) == mul((4, 0), target2)
assert labels[1] == 0 and labels[8] == -1
print("Exact split-lobe gap 1, shortest length (sqrt(3)-1)/2.")
print("Certified pairs:", len(pieces[0]) * len(pieces[-1]))
