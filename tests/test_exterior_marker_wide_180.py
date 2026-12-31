"""Exact interval certificate for the protected beyond-Q marker at 180 degrees.

Both pitches. The finite triangle enumeration and winding reduction are
in test_spiral_degrees and test_all_gap_markers. The positive-pitch
subdivision encloses EVERY possible beyond-Q mark, not just a numerical
sample, and does not assert uniqueness or transversality. Also check
the physical-side Jacobian in one common geometric orientation.

This Python transcription and an independent outward BigInt port of
the exact checks passed. See the companion paper note for the argument lift and topology.
"""
from collections import Counter
from functools import cmp_to_key
from math import isqrt

from spiral_intervals import HALF_K, ONE, PI, R, S, add, cis, log, mul, norm, radius
from test_all_gap_markers import (
    angle, chord_crossing, cross, dot, floor_turns, param_cmp, point, sub,
)
from test_spiral_closure import triangle_data
from test_spiral_degrees import roots


def labels(vs, inside, pitch):
    """Q-observer winding labels for either pitch and prediction sign."""
    ps = [point(v) for v in vs]
    q = sub(add(ps[1], ps[2]), ps[0])
    rho2 = norm(q)
    theta = angle(q)
    theta0 = (HALF_K * log(rho2)).scale(-pitch)

    def primitive(v):
        if v[0].b < rho2.a:
            return 0
        assert rho2.b < v[0].a
        at_q = theta0 + (PI if v[1] < 0 else R(0))
        return floor_turns(v[2] - theta) - floor_turns(at_q - theta)

    order = sorted(range(3), key=cmp_to_key(
        lambda i, j: param_cmp(vs[i], vs[j])))
    q_wind = [0, 0, 0]
    for i, j in zip(order, order[1:]):
        q_wind[3 - i - j] = (primitive(vs[j]) - primitive(vs[i])
                             - chord_crossing(ps[i], ps[j], q))
    q_wind[order[1]] = int(inside) - q_wind[order[0]] - q_wind[order[2]]
    return order, tuple(q_wind), q, rho2


def signed_radius(v):
    return R(isqrt(S * v[0].a), isqrt(S * v[0].b) + 1).scale(v[1])


def physical_index(a, b, c, pitch):
    """Jacobian sign, increasing (a,b,c), equations (ReF,ImF,s^2-d^2)."""
    def dp(v):
        arm = v[1]
        return mul(cis(v[2]), (ONE.scale(arm), HALF_K.scale(-2*pitch*arm)))

    ap, bp, cp = map(dp, (a, b, c))
    fa, fb, fc = mul(ap, (-ONE, ONE)), mul(bp, (R(0), -ONE)), cp
    direction = sub(point(b), point(a))
    det2 = (-dot(direction, ap) * cross(fb, fc)
            - dot(direction, bp) * cross(fa, fc))
    sign = det2.sign()
    assert sign
    return sign  # same sign as s-d at a positive-size zero


def positive_pitch_mark_bound(b, c, q, rho2, d):
    # On the local C->B arc, radii <=1. Along the outward ray beyond Q,
    # either the norm increases from Q or the whole line misses radius
    # 1/4. Thus the spiral coordinate t=-2 log_2 r lies in [0,4].
    assert b[1] == 1 and b[0].a == b[0].b == S
    dq, cr = dot(q, d), cross(q, d)
    assert ((dq.a > 0 and rho2.a > S//16)
            or 16*(cr*cr).a > norm(d).b)
    accepted = 0
    for arm in (-1, 1):
        if arm < 0 and c[1] > 0:
            continue
        stack = [R(0, 4*S)]
        while stack:
            t = stack.pop()
            rr = radius(t)
            y = mul((rr.scale(arm), R(0)), cis(PI*t))
            w = sub(y, q)
            if cross(w, d).sign() or dot(w, d).b <= 0:
                continue
            r2 = rr*rr
            if arm < 0 and r2.a >= c[0].b:
                continue
            if arm > 0 and c[1] > 0 and r2.b <= c[0].a:
                continue
            # Every surviving beyond-Q mark is outgoing, radius .82-.84.
            if arm > 0 and 82*S < 100*rr.a <= 100*rr.b < 84*S:
                accepted += 1
                continue
            assert t.b-t.a > 100, (t.a, t.b, arm)
            m = (t.a+t.b)//2
            stack.extend((R(t.a,m), R(m,t.b)))
    assert accepted  # existence itself follows from fiber degree
    # At Y, B is the larger outgoing unit mark. C is either incoming
    # with radius >.84, or smaller than .82 on the outgoing arm.
    if c[1] < 0:
        assert 10000*c[0].a > 84**2*S
    else:
        assert 10000*c[0].b < 82**2*S


def negative_pitch_mark_bound(b, c, q, rho2, d):
    # Every beyond mark has radius>|Q|>|B|, forcing incoming arm
    # on the small C->B arc. Also |Q|^2>.4>2^{-3/2}.
    assert c[1] == -1 and c[0].a == c[0].b == S
    assert rho2.a > max(b[0].b, 2*S//5)
    assert dot(q, d).a > 0
    # Additional first-attachment estimate Y>.8: if .sqrt(.4)<r<=.8,
    # then .64<t<1.33. No line hit with positive outward coordinate.
    assert radius(R(64*S//100)).a > 4*S//5
    rr = radius(R(133*S//100))
    assert (rr*rr).b < 2*S//5
    stack = [R(64*S//100,133*S//100)]
    while stack:
        t = stack.pop()
        y = mul((-radius(t),R(0)),cis(-(PI*t)))
        w = sub(y,q)
        if cross(w,d).sign() or dot(w,d).b <= 0:
            continue
        assert t.b-t.a > 100, (t.a,t.b)
        m = (t.a+t.b)//2
        stack.extend((R(t.a,m),R(m,t.b)))


def test_both_pitches_beyond_marker():
    expected = {
        -1: {(False,0,(0,0,0)):(6,0,0),
             (True,0,(0,1,0)):(2,0,0),
             (True,1,(-1,1,1)):(2,0,0),
             (False,1,(-1,1,0)):(9,1,1),
             (True,1,(0,1,0)):(11,-1,-1),
             (False,1,(0,0,0)):(2,0,0)},
         1: {(False,1,(0,1,-1)):(2,0,0),
             (True,1,(0,1,0)):(1,-1,-1),
             (False,1,(-1,1,0)):(3,1,1)},
    }
    for pitch in (-1,1):
        rows = {}
        e = 0
        for start,j,inside,positive,sign,b,a,c,hit in roots(5,pitch,"diagonal"):
            n,mid = triangle_data(start,j,inside,b,a,c,hit)
            if n != (0,1,0):
                continue
            assert bool(j) != inside  # reverse order
            order,q_wind,q,rho2 = labels((a,b,c),positive,pitch)
            assert order[1] == mid
            det = physical_index(a,b,c,pitch)
            key = (positive,mid,q_wind)
            count = rows.setdefault(key,[0,0,0])
            count[0] += 1
            count[1] += sign
            count[2] += det
            # Negative-pitch first-attachment bounds for majority I.
            if pitch == -1 and positive and q_wind == (0,1,0) and mid == 1:
                if b[1] < 0:
                    assert b[0].a > 49*S//100
                else:
                    assert a[0].a > 49*S//100
                    assert dot(point(a),sub(q,point(a))).a > 0
                    assert 10000*b[0].b < 69**2*S
                u,v = signed_radius(b),signed_radius(a)
                assert (u*(v-u).inv()).a > -5*S
            if positive or q_wind != (-1,1,0):
                continue
            assert mid == 1
            e += 1
            d = sub(q,point(a))
            if pitch == -1:
                negative_pitch_mark_bound(b,c,q,rho2,d)
                assert 10000*a[0].a > 73**2*S
                if b[1] < 0:
                    assert 25*b[0].b < 9*rho2.a
            else:
                positive_pitch_mark_bound(b,c,q,rho2,d)
        assert e == (9 if pitch == -1 else 3)
        assert {k:tuple(v) for k,v in rows.items()} == expected[pitch]


if __name__ == "__main__":
    test_both_pitches_beyond_marker()
