"""Signed diagonal crossing counts with three arc windings.

The exact reduction, the large-parameter tail and local changes of
coordinates are in docs/spiral-closure.md. No floating point probes.
"""

from collections import Counter
from test_spiral_degrees import roots, winding
from spiral_intervals import S


def triangle_data(start, j, inside, b, a, c, hit):
    # roots() orders b,c so that c-a=i(b-a), even for H.
    reverse_order = bool(j) != inside
    triple = (
        winding(a, b, c, 2, reverse_order),
        winding(b, c, a, 4, reverse_order),
        winding(c, a, b, 4, reverse_order),
    )
    # The avoiding arc opposite the middle parameter travels
    # through the long part of the closed boundary.
    if inside:
        assert start.b < hit.a and hit.b < start.a + S
        middle = 0
    else:
        assert hit.b < start.a or start.b + S < hit.a
        after = start.b + S < hit.a
        middle = 1 + int(after != bool(j))
    return triple, middle


def counts(num, pitch, reverse=False):
    result = Counter()
    total = 0
    for start, j, inside, positive, sign, b, a, c, hit in roots(num, pitch, "diagonal"):
        triple, middle = triangle_data(start, j, inside, b, a, c, hit)
        if reverse:
            # Both the crossing parameter and the designated side reverse.
            j = 1 - j
            positive = not positive
            triple = tuple(int(i == middle) - n for i, n in enumerate(triple))
        label = "GH"[j] + ("I" if inside else "O") + ("+" if positive else "-")
        result[label, triple] += sign
        total += 1
    assert total == {4: 164, 5: 152}[num]
    return {k: v for k, v in result.items() if v}


def test_full_winding_table():
    # The nonzero rows at positive partner sign. The negative rows
    # have exactly the opposite coefficients, including all zeroes.
    x, y, z = (0, 0, 1), (0, 1, 0), (1, 0, 0)
    for pitch in (-1, 1):
        base = {("HO", x): 1, ("HO", y): -1}
        small = {("HO", z): pitch, ("HO", x if pitch == -1 else y): -pitch}
        wide = {**base, ("GO", (0, 0, 0)): pitch,
                ("GO", (-1, 0, 1) if pitch == -1 else (-1, 1, 0)): -pitch}
        for num, rev, expected in [
                (4, False, small), (4, True, wide), (5, False, base), (5, True, base)]:
            result = counts(num, pitch, rev)
            assert result == {(name + ch, v): s * val
                              for (name, v), val in expected.items()
                              for ch, s in (("+", 1), ("-", -1))}
            d = sum(s * (result.get(("HO+", v), 0) - result.get(("GI+", v), 0))
                    for s, v in ((1, x), (-1, y)))
            assert d == (1 if num == 4 and not rev else 2)
