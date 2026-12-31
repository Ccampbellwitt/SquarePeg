"""Oriented nested configurations at the 216 degree germ.

Normalize the common outgoing mark C to have parameter one. Negative
coordinates are on the incoming arm. All enclosure comparisons are strict.
"""
from collections import Counter
from test_spiral_degrees import roots
from test_spiral_closure import triangle_data
from test_junction_winding import fourth_winding
from spiral_intervals import ONE


def local_rows():
    rows = []
    for s, j, inside, pos, degree, b, a, c, hit in roots(4, 1, "diagonal"):
        if j != 1 or inside:  # G outside in the reversed model
            continue
        v, mid = triangle_data(s, j, inside, b, a, c, hit)
        if tuple(int(i == mid) - w for i, w in enumerate(v)) != (-1, 1, 0):
            continue
        assert mid == 1 and s.b < 0
        w = [fourth_winding(4, 1, a, b, c),
             -fourth_winding(4, 1, a, b, c, "AC"),
             fourth_winding(4, 1, a, b, c, "AB")]
        assert sum(w) == 0
        w[mid] += int(not pos)
        assert w == [0, int(not pos), 0]
        scale = (-s).inv()
        x, y = -hit * scale, (-s-ONE) * scale
        assert x.b < y.a and y.b < ONE.a and x.sign() and y.sign()
        rows.append((x, y, "-" if pos else "+", degree))
    assert len(rows) == 26
    for x, y, sign, _ in rows:
        for a, b, other, _ in rows:
            if sign != other:
                assert (x-a).sign() and (y-b).sign()
    return rows


def nesting(rows):
    # Alternating chains, exterior to interior in the parameter intervals.
    counts = Counter()
    multiplicity = Counter()

    def extend(name, d, parent):
        for a, b, side, exponent in rows:
            if name and (side == name[-1] or
                         a.a <= parent[0].b or b.b >= parent[1].a):
                continue
            counts[name+side] += d*exponent
            multiplicity[name+side] += 1
            extend(name+side, d*exponent, (a, b))
    extend("", 1, None)
    return dict(counts), dict(multiplicity)


def test_nested_transport():
    rows = local_rows()
    full, m = nesting(rows)
    old, n = nesting([r for r in rows if r[1].b < 0])
    print("All rows", full, m, "Both marks incoming", old, n)
    assert m == {"+": 21, "-": 5, "+-": 21, "-+": 21, "-+-": 21}
    assert n == {"+": 9, "-": 1, "+-": 9}
    assert full == {"-": 1, "+": -1, "-+": -1, "+-": -1, "-+-": -1}
    assert old == {"-": 1, "+": -1, "+-": -1}



def test_straddling_triples():
    rows = local_rows()
    # Every alternate nested triple with b3<0<b1, common c=1.
    sizes = Counter()
    charges = Counter()
    for a1, b1, s1, d1 in rows:
        if s1 != "-" or b1.a <= 0:
            continue
        for a2, b2, s2, d2 in rows:
            if s2 != "+" or a2.a <= a1.b or b2.b >= b1.a:
                continue
            for a3, b3, s3, d3 in rows:
                if s3 != "-" or b3.b >= 0 or a3.a <= a2.b or b3.b >= b2.a:
                    continue
                sizes[b2.sign()] += 1
                charges[b2.sign()] += d1*d2*d3
    assert dict(sizes) == {-1: 9, 1: 10}
    assert dict(charges) == {-1: -1, 1: 0}
    assert sum(charges.values()) == -1


if __name__ == "__main__":
    test_nested_transport()
    test_straddling_triples()
