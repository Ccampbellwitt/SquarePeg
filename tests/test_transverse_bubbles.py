"""Exact rational checks of the paper transverse Jordan-germ prototypes.

These checks concern the local polygons and folded same-face root lines,
not a certified whole Jordan-curve degree or a square-free example.
"""
from fractions import Fraction as F


def add(u, v):
    return tuple(a + b for a, b in zip(u, v))


def sub(u, v):
    return tuple(a - b for a, b in zip(u, v))


def rot(u):
    return (-u[1], u[0])


def cross(u, v):
    return u[0] * v[1] - u[1] * v[0]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def configuration(a, interior):
    if interior:
        A = (a, -a / 2)
        B = (1 + 7*a/8, 7*a/4)
        C = (-5*a/4, 1-5*a/8)
    else:
        A = (a, -2*a)
        B = (1+3*a, 6*a)
        C = (-7*a, F(1))
    Q = sub(add(B, C), A)
    return A, B, C, Q


def side2(a, interior):
    return 1-a/4+F(325, 64)*a*a if interior else 1+4*a+68*a*a


def polygon(interior):
    if interior:
        return [(F(4,5), F(-2,5)), (F(2), F(2)), (F(-1), F(1,2))]
    return [(F(1,2), F(-1)), (F(7,6), F(1,3)),
            (F(1,2), F(1)), (F(-1,2), F(1))]


def strict_face(p, poly):
    margins = [cross(sub(v, u), sub(p, u)) for u, v in zip(poly, poly[1:]+poly[:1])]
    return margins.count(0) == 1 and all(m >= 0 for m in margins)


def check_point(a, interior):
    A, B, C, Q = configuration(a, interior)
    assert sub(C, A) == rot(sub(B, A))
    assert dot(sub(B, A), sub(B, A)) == side2(a, interior)
    poly = polygon(interior)
    assert all(strict_face(p, poly) for p in (A, B, C))
    margins = [cross(sub(v, u), sub(Q, u)) for u, v in zip(poly, poly[1:]+poly[:1])]
    assert (all(m > 0 for m in margins) if interior else any(m < 0 for m in margins))


def test_transverse_side_bands_and_companions():
    eta, eps = F(1,10000), F(1,500)
    for interior in (False, True):
        r = F(16,325) if interior else F(-1,17)
        assert min(side2(-eps, interior), side2(eps, interior)) < (1-eta)**2
        assert max(side2(-eps, interior), side2(eps, interior)) > (1+eta)**2
        for a in (-eps, F(0), eps):
            a2 = r-a
            check_point(a, interior)
            check_point(a2, interior)
            assert side2(a, interior) == side2(a2, interior)
            c, b = (F(325,64), F(-1,4)) if interior else (F(68), F(4))
            derivative = 2*c*a+b
            assert derivative * (2*c*a2+b) < 0
        assert side2(r/2, interior) == (F(324,325) if interior else F(16,17))


def det3(A):
    x, y, z = A
    return (x[0]*(y[1]*z[2]-y[2]*z[1])
            -x[1]*(y[0]*z[2]-y[2]*z[0])
            +x[2]*(y[0]*z[1]-y[1]*z[0]))


def test_local_signed_jacobians_and_cut_neck_contacts():
    assert det3([[1,2,-1],[3,-1,0],[-1,1,0]]) == -2
    assert det3([[F(-1,2),2,-2],[F(3,2),-1,-1],[-1,1,0]]) == F(1,2)
    u, v = polygon(False)[1:3]
    d = sub(v, u)
    for neck_side in (F(23,100), F(27,100)):
        a = (neck_side-F(5,8))/F(39,4)
        assert F(-1,17) < a < 0
        A, B, C, Q = configuration(a, False)
        check_point(a, False)
        assert dot(sub(Q,u), d)/dot(d,d) == neck_side
        # Q is below the supporting cut line, in the corridor's
        # positive-height range (compare squared perpendicular distance).
        assert cross(d, sub(Q,u)) < 0
        assert cross(d, sub(Q,u))**2 < 16*dot(d,d)


if __name__ == "__main__":
    test_transverse_side_bands_and_companions()
    test_local_signed_jacobians_and_cut_neck_contacts()
    print("Exact transverse prototype checks passed.")
