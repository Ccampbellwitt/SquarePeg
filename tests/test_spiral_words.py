"""Certified directed-edge words for short side predictions on spiral arms.

Run python3 tests/test_spiral_words.py from the repository root.
All endpoints are rational in units of 1/S. Assertions must be enabled.
"""

from functools import lru_cache

from spiral_intervals import HALF_K, ONE, PI, R, S, add, cis, log, mul, norm, phase


def side_word(num, pitch, h):
    """Return the based reduced word for s increasing from -100 to 100."""
    assert num in (4, 5) and pitch in (-1, 1) and h in (-1, 1)
    delta = PI.scale(num, 5)
    shift = cis(-delta)

    def gamma(t):
        if t.a <= 0 <= t.b:
            u = max(-t.a, t.b)
            return R(-u, u), R(-u, u)
        r = t if t.a > 0 else -t
        angle = (HALF_K * log(r)).scale(-2 * pitch)
        if t.b < 0:
            angle = angle + delta
        return mul((r, R(0)), cis(angle))

    def predictions(s):
        x, y = gamma(s), gamma(s + ONE.scale(h))
        iv = (x[1] - y[1], y[0] - x[0])
        return add(x, iv), add(y, iv)

    def signs(z):
        """Signed side if known, possible outgoing hit, possible incoming hit."""
        if norm(z).a <= 0:
            return 0, True, True
        u = phase(z, pitch)
        v = mul(u, shift)
        a, b = u[1].sign(), v[1].sign()
        side = 1 if a > 0 and b < 0 else (-1 if a < 0 or b > 0 else 0)
        return side, (a == 0 and u[0].b >= 0), (b == 0 and v[0].b >= 0)

    def color(s, z, pos, neg):
        """Sign of h(a-s)(a-s-h) for each possible parameter a = j|z|."""
        size = norm(z)

        def compare(t, j):
            if j * t.a > 0 and j * t.b > 0:
                return j * (size - t * t).sign()
            if t.a >= 0 and j < 0 and size.a > 0:
                return -1
            if t.b <= 0 and j > 0 and size.a > 0:
                return 1
            return 0

        labels = {
            h * compare(s, j) * compare(s + ONE.scale(h), j)
            for j, possible in [(1, pos), (-1, neg)] if possible
        }
        return labels.pop() if len(labels) == 1 else 0

    @lru_cache(None)
    def endpoint(t):
        return tuple(signs(z)[0] for z in predictions(R(t)))

    letters = []

    def visit(l, r):
        s = R(l, r)
        zz = predictions(s)
        data = [signs(z) for z in zz]
        if all(c[0] for c in data):
            return
        for j in (0, 1):
            other = data[1 - j][0]
            if other:
                label = color(s, zz[j], *data[j][1:])
                if label:
                    a, b = endpoint(l)[j], endpoint(r)[j]
                    assert a * b != 0
                    if a != b:
                        if letters and letters[-1] == (-b, j, other, label):
                            letters.pop()
                        else:
                            letters.append((b, j, other, label))
                    return
        assert r - l > 100
        mid = (l + r) // 2
        visit(l, mid)
        visit(mid, r)

    assert endpoint(-100 * S) == endpoint(100 * S) == (h, h)
    visit(-100 * S, 100 * S)
    return " ".join(
        ("+" if b > 0 else "-") + "xy"[j] + ("+" if c > 0 else "-")
        + ("a" if label > 0 else "r")
        for b, j, c, label in letters
    )


def edge_counts(word):
    result = {}
    for letter in word.split():
        edge = letter[1:]
        result[edge] = result.get(edge, 0) + (1 if letter[0] == "+" else -1)
    return {k: v for k, v in result.items() if v}


EXPECTED = {
    (4, -1): (
        "-y+a -x-a +y-a +x+a -y+r -x-a +y-r +x+a -x+r -y-r +x-r "
        "+y+r -x+a -y-a +x-a +y+a -x+a +x+r -y+a -x-r +y-a +x+a",
        "+y-r +x+r -y+r -x-r +y-a +x+a -y+a -x-a +x-r +y+r -x+r -y-r",
    ),
    (4, 1): (
        "-y+a -x-a +y-r +x+a -y+r +y+a -x+a -y-a +x-a +y+a -x+r "
        "-y-r +x-r +y+r -y+a -x-r +y-a +x+r -y+a -x-a +y-a +x+a",
        "+x-r +y+r -x+r -y-r +y-a +x+a -y+a -x-a +y-r +x+r -y+r -x-r",
    ),
    (5, 1): (
        "-x+r -y-r +x-r +y+r -y+a -x-a +y-a +x+a",
        "+x-r +y+r -x+r -y-r +y-a +x+a -y+a -x-a",
    ),
    (5, -1): (
        "-y+a -x-a +y-a +x+a -x+r -y-r +x-r +y+r",
        "+y-a +x+a -y+a -x-a +x-r +y+r -x+r -y-r",
    ),
}


def test_spiral_words():
    for (num, pitch), (forward, backward) in EXPECTED.items():
        assert side_word(num, pitch, 1) == forward
        assert side_word(num, pitch, -1) == backward
        assert edge_counts(forward) == edge_counts(backward)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable interval checks.")
    test_spiral_words()
