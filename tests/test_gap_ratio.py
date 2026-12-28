"""Scale-free check for every ordered four-tuple meeting the closed arc J.

Parametrize U,B,P,Q on four edges. Solve P-U=i(Q-B) for two parameters.
Use four sectors in which the infinity norm of U+P-B-Q is linear.
The triangle inequality extends a vertex bound for |Q-B| to each entire
sector polygon, including its zero-diagonal faces.
"""

import runpy
from itertools import combinations, product
from fractions import Fraction as F
from pathlib import Path

gap = runpy.run_path(str(Path(__file__).with_name("test_full_support_gap.py")))
V, D, J = gap["V"], gap["D"], gap["J"]
add, sub, scale = gap["add"], gap["sub"], gap["scale"]
point, turn, det = gap["point"], gap["turn"], gap["det"]


def affine_plane(edges):
    # The two equations are P-U+iB-iQ=0. Rows below represent
    # constant, x and y coefficients, all with the same denominator.
    i, j, k, l = edges
    columns = (scale(-1, D[i]), turn(D[j]), D[k], scale(-1, turn(D[l])))
    goal = add(sub(V[i], V[k]), turn(sub(V[l], V[j])))
    a, b = next((a, b) for a, b in combinations(range(4), 2)
                if det(columns[a], columns[b]))
    c, d = sorted(set(range(4)) - {a, b})
    den = det(columns[a], columns[b])
    sign = 1 if den > 0 else -1
    size = abs(den)
    rhs = goal, scale(-1, columns[c]), scale(-1, columns[d])
    rows = [None] * 4
    rows[a] = tuple(sign * det(z, columns[b]) for z in rhs)
    rows[b] = tuple(sign * det(columns[a], z) for z in rhs)
    rows[c] = (0, size, 0)
    rows[d] = (0, 0, size)
    delta, chord = [], []
    for h in range(3):
        u, base, p, q = (add(scale(size if h == 0 else 0, V[e]), scale(row[h], D[e]))
                         for row, e in zip(rows, edges))
        assert sub(p, u) == turn(sub(q, base))
        delta.append(sub(add(u, p), add(base, q)))
        chord.append(sub(q, base))
    return rows, size, tuple(zip(*delta)), tuple(zip(*chord))


def at(row, xyz):
    c, a, b = row
    x, y, z = xyz
    return a * x + b * y + c * z


def corners(rows):
    for (c, a, b), (f, d, e) in combinations(rows, 2):
        z = a * e - b * d
        if not z:
            continue
        x, y = b * f - c * e, c * d - a * f
        if z < 0:
            x, y, z = -x, -y, -z
        if all(at(row, (x, y, z)) >= 0 for row in rows):
            yield x, y, z


def max_ratio():
    best = F(0)
    witness = None
    count = 0
    for edges in product(J, range(9), range(9), range(9)):
        count += 1
        t, size, delta, chord = affine_plane(edges)
        box = t + [(size - c, -a, -b) for c, a, b in t]
        if next(corners(box), None) is None:
            continue
        for xy, sign in product((0, 1), (-1, 1)):
            m, n = delta[xy], delta[1 - xy]
            cuts = [tuple(sign * a + s * b for a, b in zip(m, n)) for s in (-1, 1)]
            for v in corners(box + cuts):
                r = sign * at(m, v)
                length_sq = sum(at(row, v)**2 for row in chord)
                assert r == max(abs(at(row, v)) for row in delta)
                if r == 0:
                    assert length_sq == 0
                elif length_sq > best * r**2:
                    best = F(length_sq, r**2)
                    witness = edges, tuple(F(at(row, v), size * v[2]) for row in t)
    assert count == 2187
    return best, witness

def test_relative_midpoint_defect():
    optimum, (edges, t) = max_ratio()
    assert optimum == F(14701145, 1936)
    assert 4 * optimum < 175**2
    assert edges == (4, 0, 7, 5)
    assert t == (F(151, 680), 0, F(91, 680), F(321, 680))
    u, base, p, q = (point(i, v) for i, v in zip(edges, t))
    assert len({u, base, p, q}) == 4
    assert sub(p, u) == turn(sub(q, base))
    delta = sub(add(u, p), add(base, q))
    assert delta == (-F(33, 85), F(33, 85))
    assert sum(x*x for x in sub(q, base)) == optimum * max(map(abs, delta))**2
