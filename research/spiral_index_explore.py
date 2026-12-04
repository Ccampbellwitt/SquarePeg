"""Exploratory floating-point spiral phase search, NOT an interval proof.

Run: python research/spiral_index_explore.py
Only Python standard library. The finite scan can miss roots; exact critical
point and tail certification remain separate mathematical obligations.
"""
import cmath
import math


def bisect(f, left, right, steps=65):
    fl = f(left)
    if fl * f(right) > 0:
        raise ValueError("not bracketed")
    for _ in range(steps):
        mid = (left + right) / 2
        fm = f(mid)
        if fl * fm <= 0:
            right = mid
        else:
            left, fl = mid, fm
    return (left + right) / 2


def real_center_equation(x):
    theta = math.atan(1 / x)
    a = math.log((1 + x) / math.hypot(1, x))
    b = math.log(math.hypot(1, x) / (1 - x))
    return theta * b - (math.pi + theta) * a


def ratio(u, kind):
    if kind == "adjacent":
        return ((1 - 1j) * u + 2j) / (2 * u + 1j - 1)
    if kind == "opposite":
        return ((1 - 1j) + (1 + 1j) * u) / ((1 + 1j) + (1 - 1j) * u)
    return (2 * u - 1 - 1j) / (1 - 1j)


def phase(s, k, kind):
    v = ratio(cmath.exp((1 + 1j * k) * s), kind)
    return cmath.phase(v) - k * math.log(abs(v))


def center(s, k, kind):
    u = cmath.exp((1 + 1j * k) * s)
    if kind == "adjacent":
        return (u + 1j) / (1 - u)
    if kind == "opposite":
        return (1 + u) / (1 - u)
    return (u - 1j) / (1 - u)


def separation(c, k, kind):
    z = [c + v for v in (1, 1j, -1, -1j)]
    q = z[3 if kind == "triple" else 1] / z[0]
    angle = abs(math.remainder(cmath.phase(q) - k * math.log(abs(q)), 2 * math.pi))
    return angle / math.pi


def scan(k, kind, bound=20, step=0.001):
    tau = 2 * math.pi
    roots = []
    for sign in (-1, 1):
        prev_s, prev = 0.0, 0.0
        for j in range(1, int(bound / step) + 1):
            s = sign * j * step
            p = phase(s, k, kind)
            p += tau * round((prev - p) / tau)
            lo, hi = sorted((prev, p))
            for n in range(math.ceil(lo / tau), math.floor(hi / tau) + 1):
                target = n * tau

                def f(t):
                    raw = phase(t, k, kind)
                    return raw + tau * round((target - raw) / tau) - target

                if f(prev_s) * f(s) <= 0:
                    r = bisect(f, *sorted((prev_s, s)))
                    if abs(r) > 1e-5 and all(abs(r - old) > 1e-6 for old in roots):
                        roots.append(r)
            prev_s, prev = s, p
    return sorted(roots)


if __name__ == "__main__":
    x = bisect(real_center_equation, 0.7, 0.8)
    theta = math.atan(1 / x)
    k = theta / math.log((1 + x) / math.hypot(1, x))
    print("FLOATING-POINT EXPLORATION; not certified exhaustive")
    print(f"x={x:.15f}, k={k:.15f}, m={2*theta/math.pi:.15f}")
    for kind in ("adjacent", "opposite", "triple"):
        roots = scan(k, kind)
        print(kind, f"{len(roots)} candidates in [-20,20]")
        for s in roots:
            c = center(s, k, kind)
            print(f"  s={s:.12f}, c={c}, m={separation(c,k,kind):.12f}")
    print("Candidate exponent at m=0.58:", 0.58 * (1 + 1j*k) / (1+k*k))
