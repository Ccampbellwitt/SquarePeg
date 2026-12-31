"""Numerical checks on the support bound, not a Jordan construction."""
from cmath import phase
from itertools import combinations
from math import atan, degrees, isclose


def cross(a, b):
    return (a.conjugate()*b).imag


def hull_member(p, vertices):
    # Test all nondegenerate triangles of the finite convex hull.
    for a, b, c in combinations(vertices, 3):
        area = cross(b-a, c-a)
        if abs(area) <= 1e-12:
            continue
        u, v = cross(p-a, c-a)/area, cross(b-a, p-a)/area
        if min(u, v, 1-u-v) >= -1e-11:
            return True
    return False


def test_support_bound():
    lo, hi = 0., 1.
    for _ in range(60):
        t = (lo+hi)/2
        if 2*t**3+5*t**2+2*t-3 < 0:
            lo = t
        else:
            hi = t
    w = 225+degrees(atan(t))
    assert abs(w-254.067367558) < 1e-8
    g = (1-t)/(1+t)
    d = t-g
    assert isclose(4*d, 1+g*g, abs_tol=1e-13)
    p = [(1-1j)**j*(1-1j*g)/4 for j in range(4)]
    left = -1+1j*t
    pairs = [(0, p[j]) for j in range(3)]
    pairs += [(d, p[3]), (left, (1-1j)*left), (d, left)]
    hull = [0]+[(1-1j)*c+1j*a for a, c in pairs]
    turns = []
    for a, c in pairs:
        b = a+1j*(a-c)
        q = b+c-a
        assert abs(q-((1-1j)*c+1j*a)) < 1e-12
        assert hull_member(a, hull) and hull_member(c, hull)
        x = 0 if abs(a) < 1e-12 else -((-degrees(phase(a))) % 360)
        y = 45 if abs(b) < 1e-12 else degrees(phase(b)) % 360
        assert -315-1e-10 <= x <= 1e-10 and 45-1e-10 <= y <= 360
        turns.append(y-x)
    assert abs(max(turns)-w) < 1e-9
