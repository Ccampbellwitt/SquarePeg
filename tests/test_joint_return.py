"""Regression checks for orientation, marked cancellation and support algebra.

The grid model is synthetic. The last test checks coordinate identities
without claiming that these samples realize a Jordan return.
"""
from cmath import phase
from math import isclose, pi, tau


def marker(t):
    # The first positive crossing is a whole zero interval. Next come
    # a negative crossing, a touch and another positive crossing.
    a = min(t - 2, 0) + max(t - 4, 0)
    return a * (t - 8) * (t - 10)**2 * (t - 13)


def weight(n, gate):
    # Increasing mesh parameter, with the nonpositive convention at zero.
    t = [16*j/n for j in range(n+1)]
    b = [int(marker(v) > 0) for v in t]
    return sum((b[j+1]-b[j])*int(gate(t[j]) > 0) for j in range(n))


def increment(a, b):
    # Grid.delta uses the principal direction even at a zero node.
    x = (phase(b) - phase(a)) % tau
    return x if x <= pi else x - tau


def sample(n, left, right, reverse):
    # The base has a negative root on the left and a positive one on
    # the right. On meshes divisible by 4 both land exactly on nodes.
    def base(i, j):
        return complex((4*i-n)*(4*i-3*n), (2*j-n)*n*(-1 if reverse else 1))

    total = 0
    for i in range(n):
        k = weight(n, left if 2*i < n else right)
        for j in range(n):
            a, b = base(i, j), base(i+1, j)
            c, d = base(i, j+1), base(i+1, j+1)
            total += k * (increment(b, d) - increment(a, c)
                          - increment(c, d) + increment(a, b))
    return total / tau


def test_marker_and_joint_orientation():
    def first(t):
        return 6-t

    def down(t):
        return 1-abs(t-8)

    def touch(t):
        return 1-abs(t-10)

    for n in (48, 53, 64, 79):
        assert [weight(n, g) for g in (first, down, touch)] == [1, -1, 0]
        assert isclose(sample(n, first, down, False), -2, abs_tol=1e-11)
        assert isclose(sample(n, first, down, True), 2, abs_tol=1e-11)
        assert isclose(sample(n, first, first, False), 0, abs_tol=1e-11)


def test_sector_coordinates():
    # All coordinates are integers small enough for exact complex arithmetic.
    for m in (1, 5, 10):
        for d in range(2*m+1):
            for c in range(-m, m+1):
                C = complex(m-d, c)
                if (m-d)**2 + c*c > m*m:
                    continue
                for p in range(1, 2*m+1):
                    for z in range(p+1):
                        Q = complex(m+p, z)
                        A = C - 1j*(Q-C)
                        B = A + Q-C
                        h = d+c
                        assert (Q-A) == (1+1j)*(B-A)
                        dot = (Q*A.conjugate()).real
                        product = B*A.conjugate()
                        assert dot == product.real - product.imag
                        assert dot == m*(m+p-z) - (m+p+z)*h + 2*z*(m+c)
                        if h <= z:
                            assert A.real >= m and A != m and B.real > m
                            if p == z:
                                assert dot >= m*m - (m+2*p)*h
                                if 2*p < m:
                                    assert dot > 0
