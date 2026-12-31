"""Exact all-gap marker charges on the 180-degree negative-pitch germ.

The complete nondegenerate triangle enumeration comes from roots in
test_spiral_degrees. This test adds exact Q-observer windings by an outward
radial ray crossing count. The long arc uses the known inside winding one
of a positive Jordan completion. The result is local, not a square-peg
proof or a test that any global completion is square-free.
"""

from collections import Counter
from functools import cmp_to_key
from math import isqrt

from spiral_intervals import HALF_K, PI, R, S, add, cis, log, mul, norm
from test_spiral_closure import triangle_data
from test_spiral_degrees import roots


def sub(u, v):
    return u[0] - v[0], u[1] - v[1]


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


def cross(u, v):
    return u[0] * v[1] - u[1] * v[0]


def point(v):
    m, arm, theta = v
    r = R(isqrt(S * m.a), isqrt(S * m.b) + 1)
    return mul((r, R(0)), cis(theta))


def angle(z):
    """Enclose an argument in [0,2*pi] using interval quadrant bisection."""
    x, y = (t.sign() for t in z)
    assert x and y
    j = (0 if y > 0 else 3) if x > 0 else (1 if y > 0 else 2)
    lo, hi = PI.scale(j, 2), PI.scale(j + 1, 2)
    for _ in range(25):
        mid = (lo + hi).scale(1, 2)
        sign = cross(cis(mid), z).sign()
        if not sign:
            break
        if sign > 0:
            lo = mid
        else:
            hi = mid
    return R(lo.a, hi.b)


def floor_turns(t):
    k = (t * PI.inv()).scale(1, 2)
    assert k.a // S == k.b // S
    return k.a // S


def param_cmp(u, v):
    """Compare increasing signed radius (incoming negative)."""
    if u[1] != v[1]:
        return u[1] - v[1]
    assert u[0].b < v[0].a or v[0].b < u[0].a
    return u[1] * (-1 if u[0].b < v[0].a else 1)


def chord_crossing(u, v, q):
    """Signed crossing of the outward ray from Q by the chord u->v."""
    du, dv = cross(q, u), cross(q, v)
    assert du.sign() and dv.sign()
    if du.sign() == dv.sign():
        return 0
    # Ray intersection W=(dv*u-du*v)/(dv-du); W beyond Q iff
    # dot(Q,W-Q)>0. Both strict signs are certified here.
    ell = dv * dot(q, sub(u, q)) - du * dot(q, sub(v, q))
    k = (dv - du).sign()
    assert ell.sign() and k
    return k if ell.sign() == k else 0


def q_labels(vs, interior=True, pitch=-1):
    """The q_T arc-and-chord windings on positive boundary orientation."""
    ps = [point(v) for v in vs]
    q = sub(add(ps[1], ps[2]), ps[0])
    rho2 = norm(q)
    theta = angle(q)
    theta0 = (HALF_K * log(rho2)).scale(-pitch)  # -pitch*K*log |Q|

    def primitive(v):
        # At radius <= |Q| the outward ray can't have been crossed.
        # At larger radius, count integer phase turns from |Q| on this
        # arm. This gives a signed crossing primitive equal to zero at
        # the tip for both arms, regardless of their orientations.
        if v[0].b < rho2.a:
            return 0
        assert rho2.b < v[0].a
        same_arm = theta0 + (PI if v[1] < 0 else R(0))
        return floor_turns(v[2] - theta) - floor_turns(same_arm - theta)

    order = sorted(range(3), key=cmp_to_key(
        lambda i, j: param_cmp(vs[i], vs[j])))
    labels = [0, 0, 0]
    for i, j in zip(order, order[1:]):
        labels[3 - i - j] = (primitive(vs[j]) - primitive(vs[i])
                              - chord_crossing(ps[i], ps[j], q))
    # The third avoiding arc is the long complementary one.
    # The three windings sum to the inside indicator.
    labels[order[1]] = int(interior) - labels[order[0]] - labels[order[2]]
    return order, tuple(labels), q, rho2, theta


def test_exact_all_gap_marker_charges():
    rows = Counter()
    signed = Counter()
    exterior = Counter()
    exterior_signed = Counter()
    total = 0
    for start, j, inside, positive, sign, b, a, c, hit in roots(5, -1, "diagonal"):
        total += 1
        # Exhaust the all-gap size chart before filtering signs/labels.
        side_sq = norm(sub(point(a), point(b)))
        assert all(v[0].b < 16*side_sq.a for v in (a,b,c))
        n, middle = triangle_data(start, j, inside, b, a, c, hit)
        if n != (0, 1, 0):
            continue
        if not positive:
            assert bool(j) != inside
            order, q_wind, *_ = q_labels((a,b,c), interior=False)
            assert order[1] == middle
            exterior[middle,q_wind] += 1
            exterior_signed[middle,q_wind] += sign
            continue
        assert bool(j) != inside  # reverse ABC order
        order, q_wind, q, rho2, theta = q_labels((a, b, c))
        assert order[1] == middle
        rows[middle, q_wind] += 1
        m = (1 + q_wind[0], q_wind[1] - 1, q_wind[2])
        for i, m_i in enumerate(m):
            signed[middle, i] += sign * m_i

        if middle == 1:
            # On the C-to-far part of the long BQ-opposite arc, the
            # normalized lift tends to zero, not an odd integer.
            # C is on the incoming arm at unit radius; B is inside that
            # radius. If |Q|<1, both far-canonical argument corrections
            # at C are in (-pi/2,pi/2). If |Q|>1, matching the two lifts
            # at radius |Q| gives the Q canonical lift at C as
            # theta_Q+pi+2*pi*k+arg(1-C/Q). Check theta_Q+2*pi*k ∈(0,pi),
            # so the difference at C lies in (-2*pi,pi). Its known
            # residue -pi/4 then fixes it exactly with no deck shift.
            assert c[0].a == c[0].b == S and c[1] == -1
            assert b[0].b < S
            if rho2.a > S:
                k = floor_turns(HALF_K * log(rho2) + PI - theta)
                lift = theta + PI.scale(2 * k)
                assert 0 < lift.a <= lift.b < PI.a
            else:
                assert rho2.b < S
            assert q_wind[1] == 1  # both split BQ counts are zero

    assert total == 152
    assert rows == {(0, (0, 1, 0)): 2,
                    (1, (0, 1, 0)): 11, (1, (-1, 1, 1)): 2}
    # Signed root conventions match the original enumerator; mod two
    # no chart orientation matters.
    assert signed == {(0, 0): 0, (0, 1): 0, (0, 2): 0,
                      (1, 0): -1, (1, 1): 0, (1, 2): 0}
    all_gap = tuple(sum(n * m[i] for (_, q), n in rows.items()
                        for m in [(1 + q[0], q[1] - 1, q[2])])
                    for i in range(3))
    middle_b = tuple(sum(n * m[i] for (mid, q), n in rows.items() if mid == 1
                         for m in [(1 + q[0], q[1] - 1, q[2])])
                     for i in range(3))
    assert exterior == {(1,(-1,1,0)):9, (1,(0,0,0)):2, (0,(0,0,0)):6}
    assert exterior_signed == {(1,(-1,1,0)):1, (1,(0,0,0)):0, (0,(0,0,0)):0}
    assert all_gap == (13, 0, 2)
    assert middle_b == (11, 0, 2)


def test_both_pitch_physical_side_charges():
    """Exact physical three-row degree, not merely mod-two gap counts."""
    profiles = {
        -1: {(False, (-1, 1, 0), 1): (9, 1),
             (False, (0, 0, 0), 0): (6, 0),
             (False, (0, 0, 0), 1): (2, 0),
             (True, (-1, 1, 1), 1): (2, 0),
             (True, (0, 1, 0), 0): (2, 0),
             (True, (0, 1, 0), 1): (11, -1)},
         1: {(False, (-1, 1, 0), 1): (3, 1),
             (False, (0, 1, -1), 1): (2, 0),
             (True, (0, 1, 0), 1): (1, -1)},
    }
    for pitch, expected in profiles.items():
        counts, signed = Counter(), Counter()
        total = 0
        for start, j, inside, positive, sign, b, a, c, hit in roots(5, pitch, "diagonal"):
            total += 1
            side_sq = norm(sub(point(a), point(b)))
            assert all(v[0].b < 16*side_sq.a for v in (a, b, c))
            n, middle = triangle_data(start, j, inside, b, a, c, hit)
            if n != (0, 1, 0):
                continue
            order, q, *_ = q_labels((a, b, c), interior=positive, pitch=pitch)
            assert order[1] == middle
            assert bool(j) != inside
            # F=C-A-i(B-A), rows Re F, Im F, side-d;
            # orientation is increasing signed-radius parameters (a,b,c).
            # The exact Jacobian sign is sign(dot(B,C))*sign(a*b*c).
            physical = dot(point(b), point(c)).sign()*a[1]*b[1]*c[1]
            assert physical in (-1, 1)
            key = positive, q, middle
            counts[key] += 1
            signed[key] += physical
        assert total == 152
        assert {key: (v, signed[key]) for key, v in counts.items()} == expected
        assert sum(v for (pos, q, _), v in signed.items()
                   if pos and q == (0, 1, 0)) == -1
        assert sum(v for (pos, q, _), v in signed.items()
                   if not pos and q == (-1, 1, 0)) == 1


if __name__ == "__main__":
    test_exact_all_gap_marker_charges()
    test_both_pitch_physical_side_charges()
