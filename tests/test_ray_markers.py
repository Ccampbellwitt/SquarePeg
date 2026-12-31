"""Exact ray-degree balances on rational polygons.

These are local checks of the signed ray formula, not square-free
examples. Half-open crossings handle vertices or edges on the ray.
"""
from fractions import Fraction as F
from test_observer_markers import A, B, C, Q, arc, det, sub, winding, simple_positive
import test_same_observer_180 as ex


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def ray_counts(r, T, Q):
    """Actual positive-arc scalar H degrees on both open rays."""
    d = sub(Q, T)
    assert det(d, sub(r[0], T)) and det(d, sub(r[-1], T))
    pos = neg = 0
    for u, v in zip(r, r[1:]):
        a, b = sub(u, T), sub(v, T)
        h, j = det(d, a), det(d, b)
        crossing = 1 if h <= 0 < j else -1 if j <= 0 < h else 0
        if not crossing:
            continue
        # Sign of projection at the unique half-open intersection.
        # No division need be rounded.
        numerator = j*dot(d, a)-h*dot(d, b)
        denominator = j-h
        assert numerator and denominator  # avoiding arc misses T
        if (numerator > 0) == (denominator > 0):
            pos += crossing
        else:
            neg += crossing
    return pos, neg


def check(p, A, B, C, Q, expected=None):
    simple_positive(p)
    eps = 1 if B in arc(p, A, C, 1) else -1
    assert winding(p, Q) in (0, 1)
    n = []
    for T, U, V in [(A, B, C), (B, C, A), (C, A, B)]:
        r = arc(p, U, V, eps)
        if eps < 0:
            r = r[::-1]
        assert T not in r
        w = winding(r, T)
        n.append(w)
        assert ray_counts(r, T, Q) == (w + eps*(T == A), -w)
    assert sum(n) == (1-eps)//2
    if expected is not None:
        assert tuple(n) == expected


def test_ray_degrees_both_orders():
    check([A, B, C], A, B, C, Q, (0, 0, 0))
    # Reverse-order exceptional vector: all positive-ray DEGREES
    # vanish, despite a genuine positive-segment marker on BQ.
    check([B, A, (5,3), C, (-3,3), (-7,-1), (-3,-5), (1,-1)],
          A, B, C, Q, (1, 0, 0))
    # Interior with no segment mark; the positive ray still has degree.
    check([A, B, (2,1), (1,2), C], A, B, C, Q, (0, 0, 0))


def test_ray_degrees_refined_opposite_signs():
    # Rebuild the exact baseline rather than depending on the mutable
    # module-wide poly used by the separate band test.
    p = [ex.B, ex.Ai, ex.Ae, (F(0),F(3)), (F(-3),F(0)),
         (F(0),F(-3)), (F(3),F(-3)), ex.Ci, ex.Ce, ex.P1, ex.T, ex.P2]
    assert winding(p, ex.Qi) == 1 and winding(p, ex.Qe) == 0
    check(p, ex.Ai, ex.B, ex.Ci, ex.Qi, (0,1,0))
    check(p, ex.Ae, ex.B, ex.Ce, ex.Qe, (0,1,0))


if __name__ == "__main__":
    test_ray_degrees_both_orders()
    test_ray_degrees_refined_opposite_signs()
