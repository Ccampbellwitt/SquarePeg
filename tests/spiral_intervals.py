"""Integer interval arithmetic for the logarithmic spiral checks.

All bounds are multiples of 1/S. The analytic remainder estimates and
the geometry of the tested cells are given in the spiral degree note.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial


if not __debug__:
    raise RuntimeError("These interval checks require assertions.")

S = 10**20


class R:
    """Closed interval [a/S, b/S]."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=None):
        self.a = a
        self.b = a if b is None else b
        assert type(a) is int and type(self.b) is int and self.a <= self.b

    def __add__(self, y):
        return R(self.a + y.a, self.b + y.b)

    def __neg__(self):
        return R(-self.b, -self.a)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        p = (self.a * y.a, self.a * y.b, self.b * y.a, self.b * y.b)
        return R(min(p) // S, -(-max(p) // S))

    def scale(self, m, n=1):
        assert n > 0
        a, b = sorted((self.a * m, self.b * m))
        return R(a // n, -(-b // n))

    def inv(self):
        assert self.a > 0
        return R(S * S // self.b, -(-S * S // self.a))

    def sign(self):
        """Zero means inconclusive, including exact equality."""
        return int(self.a > 0) - int(self.b < 0)


ONE = R(S)
ERR = R(-1, 1)
assert factorial(22) > S
LIMIT = Q(S + 5, 3 * S)
assert LIMIT**43 / (43 * (1 - LIMIT**2)) < Q(1, S)


def odd(x, alternating=False):
    """atan or atanh on [-1/3, 1/3] through degree 41."""
    assert 3 * max(abs(x.a), abs(x.b)) <= S + 5
    y = -(x * x) if alternating else x * x
    p = ONE.scale(1, 41)
    for i in range(39, 0, -2):
        p = p * y + ONE.scale(1, i)
    return x * p + ERR


PI = odd(ONE.scale(1, 5), True).scale(16) - odd(ONE.scale(1, 239), True).scale(4)
LOG2 = odd(ONE.scale(1, 3)).scale(2)
HALF_K = PI * LOG2.inv()


@lru_cache(65536)
def point_log(a):
    """log(a/S), reducing x/y to [1, 2)."""
    x, y, n = a, S, 0
    assert x > 0
    while x < y:
        x *= 2
        n -= 1
    while x >= 2 * y:
        y *= 2
        n += 1
    return odd(ONE.scale(x - y, x + y)).scale(2) + LOG2.scale(n)


def log(x):
    return R(point_log(x.a).a, point_log(x.b).b)


def radius(t):
    """exp(-log(2)*t/2), reduce to [-1, 0], then square three times."""
    x = -(LOG2 * t).scale(1, 16)
    assert -S <= x.a <= x.b <= 0
    p = ONE
    for i in range(21, 0, -1):
        p = ONE + (p * x).scale(1, i)
    p = p + ERR
    for _ in range(3):
        p = p * p
    return p


def cis(x):
    """Complex exponential of i*x. Lipschitz bound 1 off midpoint."""
    return _cis(x.a, x.b)


@lru_cache(65536)
def _cis(a, b):
    m = (a + b) // 2
    err = b - m
    if err >= S:
        return R(-S, S), R(-S, S)
    j = (2 * m + PI.a // 2) // PI.a
    r = R(m) - PI.scale(j, 2)
    assert -S <= r.a <= r.b <= S
    z = -(r * r)
    c, s = ONE, ONE
    for n in range(20, 0, -2):
        c = ONE + (z * c).scale(1, n * (n - 1))
        s = ONE + (z * s).scale(1, n * (n + 1))
    e = R(-err - 1, err + 1)
    c, s = c + e, r * s + e
    return ((c, s), (-s, c), (-c, -s), (s, -c))[j % 4]


def mul(z, w):
    x, y = z
    a, b = w
    return x * a - y * b, x * b + y * a


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def norm(z):
    """Squared complex modulus."""
    x, y = z
    return x * x + y * y


def phase(z, pitch, divisor=1):
    return mul(z, cis((HALF_K * log(norm(z))).scale(pitch, divisor)))
