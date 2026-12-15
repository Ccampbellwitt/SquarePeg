"""Exact coefficient certificates for the two-ray arc, with X = L - 2 >= 0."""

from itertools import permutations, product, zip_longest


class Poly(tuple):
    """Integer coefficients in ascending order. Trailing zeros are harmless."""

    def __add__(self, other):
        return Poly(a + b for a, b in zip_longest(self, other, fillvalue=0))

    def __neg__(self):
        return Poly(-a for a in self)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        out = [0] * (len(self) + len(other) - 1)
        for i, a in enumerate(self):
            for j, b in enumerate(other):
                out[i + j] += a * b
        return Poly(out)

    def positive(self):
        return self[0] > 0 and min(self) >= 0


ZERO = Poly([0])
ONE = Poly([1])
FAR = Poly([200, 100])
POINTS = [
    (Poly([-10]), ZERO), (Poly([10]), ZERO), (Poly([100]), -ONE),
    (Poly([100]), Poly([101])), (FAR, -FAR - ONE), (FAR, ONE), (FAR + ONE, ONE),
]


def det(matrix):
    total = ZERO
    for p in permutations(range(4)):
        inversions = sum(p[i] > p[j] for i in range(4) for j in range(i))
        term = ONE if inversions % 2 == 0 else -ONE
        for i, j in enumerate(p):
            term = term * matrix[i][j]
        total = total + term
    return total


def rotate(x, y, i):
    return ((x, y), (-y, x), (-x, -y), (y, -x))[i % 4]


def exclude(indices):
    rows = []
    rhs = []
    for i, j in enumerate(indices):
        x, y = POINTS[j]
        u, v = POINTS[j + 1]
        a, b = y - v, u - x
        rows.append((a, b, *rotate(a, b, -i)))
        rhs.append(a * x + b * y)

    scale = det(rows)
    x, y, u, v = [
        det([[rhs[i] if j == k else rows[i][j] for j in range(4)]
             for i in range(4)]) for k in range(4)
    ]
    for i, j in enumerate(indices):
        a, b = rotate(u, v, i)
        vertex = (x + a, y + b)
        if j == 0:
            if ((vertex[0] - scale * POINTS[1][0]) * scale).positive():
                return "ray"
        elif j == 5:
            if ((scale * POINTS[5][0] - vertex[0]) * scale).positive():
                return "ray"
        else:
            k = int(j in (2, 4))
            left = vertex[k] - scale * POINTS[j][k]
            right = vertex[k] - scale * POINTS[j + 1][k]
            if ((left.positive() and right.positive()) or
                    ((-left).positive() and (-right).positive())):
                return "segment"
    raise AssertionError(indices)


def test_acute_arc():
    counts = {"ray": 0, "segment": 0}
    for indices in product(range(6), repeat=4):
        if len(set(indices)) < 3:
            continue
        if any(indices[i:] + indices[:i] < indices for i in range(1, 4)):
            continue
        counts[exclude(indices)] += 1
    assert counts == {"ray": 140, "segment": 130}, counts


if __name__ == "__main__":
    test_acute_arc()
    print("All 270 assignments excluded (140 ray, 130 segment).")
