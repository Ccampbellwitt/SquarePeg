"""Unit-span middle triangles and the full unit-gap diagonal word.

See research/2026-12-16-c4-spiral-degrees.md and
research/2026-12-16-c4-diagonal-word.md for the reductions.
"""

from collections import Counter
from itertools import product
from math import isqrt

from spiral_intervals import HALF_K, ONE, PI, R, S, add, cis, log, mul, norm, phase, radius


def winding(u, v, w, denominator, reversed_order):
    """Opposite-arc winding about u. Vertex = (squared radius, arm, polar lift)."""
    def base(p):
        if u[0].b < p[0].a:
            return p[2]
        assert p[0].b < u[0].a
        return u[2] + PI.scale(u[1])

    diff = base(w) - base(v) - PI.scale(1, denominator)
    turns = (diff * PI.inv()).scale(-1 if reversed_order else 1, 2)
    n = (turns.a + S // 2) // S
    assert (2 * n - 1) * S < 2 * turns.a <= 2 * turns.b < (2 * n + 1) * S
    return n


def bracket(m, a2, arm, g, h):
    """Decide h*a < g*arm*sqrt(m) < 1, or return None to subdivide."""
    if g == arm:
        if m.a > S or (h > 0 and m.b < a2.a):
            return False
        if m.b < S and (h < 0 or m.a > a2.b):
            return True
    else:
        if h > 0 or m.a > a2.b:
            return False
        if h < 0 and m.b < a2.a:
            return True
    return None


def roots(num, pitch, probe="middle", divisor=1, gap=1):
    """Enumerate by larger radius, other endpoint and predicted arm.

    In middle mode order 0/1 means ABC/CBA. In diagonal mode it means
    the G/H prediction and in side mode it means x/y.
    A cell is discarded only with a strict exclusion or a known unique,
    inadmissible root. No floating-point operations.
    """
    assert num in (3, 4, 5, 13) and pitch in (-1, 1)
    assert probe in ("middle", "diagonal", "side")
    assert divisor in (1, 2) and gap in (-1, 1)
    assert gap > 0 or probe == "side"
    if divisor == 2:
        assert num == 4 and probe != "middle"
    if probe == "diagonal":
        assert divisor == 1 or num == 4
        first = ONE.scale(1, 2), ONE.scale(-1, 2)
        second = ONE.scale(1, 2), ONE.scale(1, 2)
    elif probe == "side":
        assert divisor == 2
        coeff = (((ONE, -ONE), (R(0), ONE)), ((R(0), -ONE), (ONE, ONE)))
    else:
        first = ONE, ONE
        second = R(0), -ONE
    delta = PI.scale(num, 20 if num == 13 else 5)
    turn = cis(-delta)
    unit = ONE, R(0)
    for order, g, h, arm in product((0, 1), (-1, 1), (-1, 1), (-1, 1)):
        if probe == "side":
            large_first = g * gap < 0
            step = 1 if large_first else -1
            u, v = coeff[order][::step]
            other_u, other_v = coeff[1 - order][::step]
        else:
            large_first = (g < 0) != bool(order)
            u, v = (first, second) if large_first else (second, first)
            other_u, other_v = v, u
        w = cis(delta) if g < 0 else unit
        shift = delta.scale(g) if h < 0 else R(0)
        rot = turn if arm < 0 else unit

        def positions(t):
            a = radius(t)
            z = mul((a, R(0)), cis((PI * t).scale(pitch, divisor) + shift))
            vz = mul(v, z)
            return mul(w, add(u, vz)), z, a, vz

        def endpoint(t):
            return mul(phase(positions(R(t))[0], pitch, divisor), rot)[1].sign()

        def visit(t):
            """Return True on a finished cell, False if a tighter bound is needed."""
            x, z, a, vz = positions(t)
            m = norm(x)
            if m.a <= 0:
                return False
            cosine, sine = mul(phase(x, pitch, divisor), rot)
            if cosine.b < 0 or sine.sign():
                return True
            derivative = mul(vz, (u[0], -u[1]))[1].sign()
            if cosine.a <= 0 or not derivative:
                return False
            if t.a == 0 and h == 1 and arm == g:
                return True  # unique root is the coincident endpoint
            test = endpoint(t.a) * endpoint(t.b)
            if test >= 0:
                return test > 0
            a2 = a * a
            inside = bracket(m, a2, arm, g, h)
            if inside is None:
                return False
            if probe == "middle" and not inside:
                return True
            if t.a == 0 or t.b - t.a >= S // 1000000:
                return False
            if probe != "middle":
                q = mul(w, add(other_u, mul(other_v, z)))
            else:
                diff = (z[0] - ONE, z[1]) if large_first else (ONE - z[0], -z[1])
                q = add(x, mul(w, diff))
            if norm(q).a <= 0:
                return False
            y = phase(q, pitch, divisor)
            lo, hi = y[1].sign(), mul(y, turn)[1].sign()
            positive = lo > 0 and hi < 0
            if not (positive or lo < 0 or hi > 0):
                return False
            big = (ONE, g, delta if g < 0 else R(0))
            small_angle = (PI * t).scale(pitch, divisor) + (delta if g * h < 0 else R(0))
            hit_angle = (HALF_K * log(m)).scale(-pitch, divisor) + (delta if arm < 0 else R(0))
            small = (a2, g * h, small_angle)
            hit = (m, arm, hit_angle)
            left, right = (big, small) if large_first else (small, big)
            scale = (ONE - a.scale(h)).inv()
            start = -scale if g < 0 else scale - ONE
            if gap < 0:
                start = start + ONE
            hit_at = R(isqrt(S * m.a), isqrt(S * m.b) + 1).scale(arm) * scale
            sign = arm * g * h * derivative
            found.append((start, order, inside, positive, sign, left, hit, right, hit_at))
            return True

        found = []
        stack = [R(0, 16 * S)]
        while stack:
            t = stack.pop()
            if not visit(t):
                assert t.b - t.a > 100, (t.a, t.b, order, g, h, arm)
                mid = (t.a + t.b) // 2
                stack.extend([R(t.a, mid), R(mid, t.b)])
        yield from found


def count(num, pitch):
    result = [[[0, 0], [0, 0]], [[0, 0], [0, 0]]]
    profile = {}
    for _, order, inside, positive, sign, a, b, c, _ in roots(num, pitch):
        assert inside
        result[order][a[1] == c[1]][positive] += 1
        vector = (winding(a, b, c, 2, order), winding(b, c, a, 4, order),
                  winding(c, a, b, 4, order))
        row = profile.setdefault((order, vector), [0] * 6)
        row[positive] += 1
        row[positive + 2] += sign
        if b[1] != c[1]:
            row[positive + 4] += 1
    return result, profile


def test_negative_pitch():
    assert count(4, -1) == (
        [[[13, 3], [6, 0]], [[25, 3], [5, 1]]],
        {(0, (0, 0, 0)): [17, 3, 1, -1, 4, 1],
         (0, (1, -1, 0)): [2, 0, 0, 0, 0, 0],
         (1, (0, 1, 0)): [30, 4, 0, 0, 10, 1]},
    )
    assert count(5, -1) == (
        [[[9, 9], [4, 2]], [[9, 9], [2, 4]]],
        {(0, (0, 0, 0)): [13, 11, 1, -1, 3, 4],
         (1, (0, 1, 0)): [11, 13, -1, 1, 4, 3]},
    )


def test_positive_pitch():
    assert count(4, 1) == (
        [[[13, 3], [2, 2]], [[22, 4], [2, 2]]],
        {(0, (0, 0, 0)): [3, 3, 1, -1, 2, 0],
         (0, (-1, 1, 0)): [12, 2, 0, 0, 4, 0],
         (1, (1, 0, 0)): [21, 5, 1, -1, 9, 1],
         (1, (0, 1, 0)): [3, 1, -1, 1, 1, 1]},
    )
    assert count(5, 1) == (
        [[[11, 7], [2, 2]], [[7, 11], [2, 2]]],
        {(0, (0, 0, 0)): [1, 5, 1, -1, 1, 1],
         (0, (-1, 1, 0)): [12, 4, 0, 0, 4, 2],
         (1, (1, 0, 0)): [4, 12, 0, 0, 2, 4],
         (1, (0, 1, 0)): [5, 1, -1, 1, 1, 1]},
    )


def reduced(rows, signs):
    stack = []
    for _, label, other, exponent, _ in rows:
        name = label + other if signs else label
        if stack and stack[-1] == (name, -exponent):
            stack.pop()
        else:
            stack.append((name, exponent))
    while stack and stack[0] == (stack[-1][0], -stack[-1][1]):
        stack = stack[1:-1]
    return " ".join(a if d > 0 else a.lower() for a, d in stack)


def test_diagonal_word():
    rows = []
    sums = Counter()
    for start, j, inside, positive, sign, b, a, c, _ in roots(4, -1, "diagonal"):
        label = "GH"[j] + ("I" if inside else "O")
        other = "+" if positive else "-"
        n = winding(a, b, c, 2, bool(j) != inside)
        rows.append((start, label, other, sign, n))
        sums[label + other, n] += sign
    rows.sort(key=lambda row: row[0].a)
    assert len(rows) == 164
    assert all(x[0].b < y[0].a for x, y in zip(rows, rows[1:]))
    assert reduced(rows, True) == "HO+ go+ ho- HI- GO+ ho+ go- HO- hi- GO-"
    assert reduced(rows, False) == "HO go ho HI GO ho go HO hi GO"
    assert {k: v for k, v in sums.items() if v} == {
        ("HO-", 0): -1, ("HO+", 0): 1, ("HO+", 1): -1, ("HO-", 1): 1,
    }


def half_pitch(pitch, probe, gap=1):
    """Sort all contacts at k log sqrt(2) = ±pi/2 and compute all three labels."""
    rows = []
    for s, j, inside, positive, sign, x, p, y, pos in roots(4, pitch, probe, 2, gap):
        other = "+" if positive else "-"
        if probe == "diagonal":
            rev = bool(j) != inside
            a, b, c = p, x, y
            label = "GH"[j] + ("I" if inside else "O") + other
        else:
            rev = (gap > 0) == inside
            a, b, c = (y, p, x) if j else (x, y, p)
            label = "xy"[j] + other + ("r" if rev else "a")
        vector = (winding(a, b, c, 2, rev), winding(b, c, a, 4, rev),
                  winding(c, a, b, 4, rev))
        rows.append((s, label, vector, sign, pos))
    rows.sort(key=lambda row: row[0].a)
    assert all(x[0].b < y[0].a for x, y in zip(rows, rows[1:]))
    short = []
    for _, label, vector, sign, _ in rows:
        if short and short[-1] == (label, vector, -sign):
            short.pop()
        else:
            short.append((label, vector, sign))
    assert all(vec == (0, 0, 0) for _, vec, _ in short)
    return rows, " ".join(("+" if d > 0 else "-") + name for name, _, d in short)


def sectors(rows, gap):
    """Lift the side path to quarter turns. Each chamber is (q, q+1)."""
    q = 0 if gap > 0 else 2
    angles = []
    for s, label, _, sign, _ in rows:
        x = label[0] == "x"
        theta = q if (q % 2 == 1) == x else q + 1
        other = 1 if theta % 4 < 2 else -1
        assert label[1] == ("+" if other > 0 else "-")
        change = 1 if theta == q + 1 else -1
        assert sign == other * change * (-1 if x else 1)
        angles.append((s, label, theta))
        q += change
    assert q == (-4 if gap > 0 else -2)
    return angles


def match_legs(sides, a, b, c, other, expected=None):
    """Match both ordered legs to their unique unit-gap records."""
    def lift(u, v, coord):
        gap = (v - u).sign()
        assert gap
        start = u * ((v - u).scale(gap)).inv()
        hits = [(label, theta) for s, label, theta in sides[gap]
                if s.a <= start.b and start.a <= s.b]
        assert len(hits) == 1
        label, theta = hits[0]
        assert label[:2] == coord + other
        return theta, int(gap < 0), label[2]

    theta, first_back, color = lift(a, b, "y")
    phi, second_back, color2 = lift(b, c, "x")
    assert color == color2 and (expected is None or color == expected)
    assert (phi - theta - 1) % 4 == 0
    # The second leg starts one period later if the first goes back.
    return (phi - theta - 1) // 4, first_back, second_back - first_back


def relative(diagonals, sides, offset):
    sums = Counter()
    for s, label, _, sign, b in diagonals:
        a, c = (s, s + ONE) if label[0] == "H" else (s + ONE, s)
        base, step, shift = match_legs(sides, a, b, c, label[2])
        n = base - step + offset * shift  # odd global winding, modulo two
        sums[label, n % 2] += sign
    return sums


def side_relative(front, back, sides):
    """Use the same label on both side letters, for both possible deck parities."""
    for gap, rows in [(1, front), (-1, back)]:
        colored = []
        for s, label, _, sign, pos in rows:
            if label[1:] != "+a":
                continue
            t = s + ONE.scale(gap)
            a, b, c = (s, t, pos) if label[0] == "y" else (pos, s, t)
            colored.append((label[0], sign, match_legs(sides, a, b, c, "+", "a")))
        for deck, offset in product((0, 1), repeat=2):
            stack = []
            for coord, sign, (base, step, shift) in colored:
                key = coord, (base + deck * step + offset * shift) % 2
                if stack and stack[-1] == (key, -sign):
                    stack.pop()
                else:
                    stack.append((key, sign))
            if gap > 0:
                assert len(stack) == 10
                assert stack[0][0][0] == "y" and stack[0][1] == -1
                assert stack[-1][0][0] == "x" and stack[-1][1] == 1
            else:
                assert len(stack) == 2


def test_half_pitch():
    for pitch in (-1, 1):
        diag, dword = half_pitch(pitch, "diagonal")
        front, fword = half_pitch(pitch, "side", 1)
        back, bword = half_pitch(pitch, "side", -1)
        assert (len(diag), len(front), len(back)) == (36, 38, 34)
        assert dword == ""
        assert fword == "-y+a -x-a +y-a +x+a"
        assert bword == "+y-a +x+a -y+a -x-a"
        sides = {1: sectors(front, 1), -1: sectors(back, -1)}
        side_relative(front, back, sides)
        for offset in (0, 1):
            sums = relative(diag, sides, offset)
            assert sums["GO-", 0] == -2 * pitch * (-1)**offset
            assert sums["HI-", 0] == 0


if __name__ == "__main__":
    test_negative_pitch()
    test_positive_pitch()
    test_diagonal_word()
    test_half_pitch()
