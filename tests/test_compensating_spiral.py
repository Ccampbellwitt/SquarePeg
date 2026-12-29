"""An explicit 243 or 252 degree local contribution opposite to a 216 degree tip.

Use the same certified rational intervals as the diagonal root enumeration.
The 108 and 117 degree models give 252 and 243 degree exposed tips.
Both exposed opening angles are computed by parameter reversal.
"""
from collections import Counter
from test_spiral_degrees import roots
from test_spiral_closure import triangle_data
from spiral_intervals import ONE


def reversed_rows(num, pitch):
    rows = []
    pivot = Counter()
    for start, j, inside, other, sign, b, a, c, hit in roots(num, pitch, "diagonal"):
        v, middle = triangle_data(start, j, inside, b, a, c, hit)
        # The single long arc changes the winding by one on reversing
        # a local germ while demanding a positive closed completion.
        n = tuple(int(i == middle) - z for i, z in enumerate(v))
        name = "HG"[j] + ("I" if inside else "O") + ("-" if other else "+")
        if num == 4 and pitch == 1 and n == (-1, 1, 0):
            # Reversal sends positive original parameters to the incoming arm.
            if name.startswith("GO") and (a[1], b[1], c[1]) == (1, 1, -1):
                pivot[name] += sign
            if name.startswith("HI"):
                assert b[1] == -1
                pivot["outgoing"] += 1
        rows.append((-start-ONE, name, n, sign))
    if num == 4 and pitch == 1:
        assert dict(pivot) == {"GO+": -1, "GO-": 1, "outgoing": 2}
    rows.sort(key=lambda t: t[0].a)
    assert all(l[0].b < r[0].a for l, r in zip(rows, rows[1:]))
    assert len(rows) == {3: 148, 4: 164, 13: 154}[num]
    return rows


def signed_counts(rows):
    sums = Counter()
    for _, name, n, sign in rows:
        sums[(name, n)] += sign
    return {k:v for k,v in sums.items() if v}


def reduce_based(rows):
    stack = []
    for _, name, n, sign in rows:
        if stack and stack[-1] == (name, n, -sign):
            stack.pop()
        else:
            stack.append((name, n, sign))
    return stack


def test_compensating_spiral():
    words = []
    for pitch in (-1, 1):
        a = reversed_rows(4, pitch)
        b = reversed_rows(3, pitch)
        c = reversed_rows(13, pitch)
        assert reduce_based(c) == reduce_based(b)
        assert signed_counts(c) == signed_counts(b)
        words.extend((reduce_based(a), reduce_based(b)))
        hit = (-1, 1, 0) if pitch == 1 else (-1, 0, 1)
        table = {("HO", (0, 0, 1)): 1, ("HO", (0, 1, 0)): -1,
                 ("GO", (0, 0, 0)): pitch, ("GO", hit): -pitch}
        expected = {(name + ch, n): s * v for (name, n), v in table.items()
                    for ch, s in (("+", 1), ("-", -1))}
        assert signed_counts(a) == expected
        assert signed_counts(b) == {k:-v for k,v in expected.items()}
        assert signed_counts(a + b) == {}

    # Check the exact lists used by Lean, including exponent and partner.
    import re
    from pathlib import Path
    symbols = [
        ("GO-", (0, 0, 0)), ("HO-", (0, 1, 0)), ("GO+", (0, 0, 0)),
        ("HO+", (0, 1, 0)), ("HO+", (0, 0, 1)), ("GI+", (1, 0, 0)),
        ("HO-", (0, 0, 1)), ("GO-", (-1, 1, 0)), ("GO+", (-1, 1, 0)),
        ("GO+", (-1, 0, 1)), ("GO-", (-1, 0, 1))]
    path = Path(__file__).resolve().parents[1] / "SquarePeg/SpiralCancellation.lean"
    lists = re.findall(r"^  [|] [uvwz] => \[([-0-9,]+)\]$", path.read_text(), re.M)
    assert len(lists) == 4
    for idx, row in zip([2, 0, 3, 1], lists):
        assert [d * (1 + symbols.index((name, v))) for name, v, d in words[idx]] == [
            int(x) for x in row.split(",")]

    def opposite(u, v):
        return u[:-1] == v[:-1] and u[-1] == -v[-1]

    # Any cyclic concatenation of these local words retains a GO letter
    # with negative first winding in every block. No HI remains anywhere.
    for w in words:
        assert len(w) == 12
        assert all(not label.startswith("HI") for label, n, d in w)
        assert any(label.startswith("GO") and n[0] == -1
                   for label, n, d in w[1:-1])
        for v in words:
            assert not (opposite(w[-1], v[0]) and opposite(w[-2], v[1]))


def test_orientation_at_108():
    from test_junction_winding import local_counts
    for pitch, expected in [(-1, ((20, 6), (28, 15))),
                            (1, ((14, 2), (22, 3)))]:
        rows = local_counts(3, pitch)
        assert tuple((len(r), sum(r)) for r in rows) == expected
