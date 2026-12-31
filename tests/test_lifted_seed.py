"""Incoming scalar degree for the lifted fourth-point prediction.

The closed angular brackets below use only outward integer intervals.
For C/B = s exp(ic) on the exact incoming spiral, let
    F_A = arg(A/B) + 360 log2 |A/B|,
    F_Q = arg(Q/B) + 360 log2 |Q/B| - 144.
The incoming condition for A is F_A in 360 Z. On the chosen lift Q
is inside precisely for 0 < F_Q < 216. Neither phase is reduced mod 360.
"""
from spiral_intervals import LOG2, ONE, PI, R, S, cis, log, mul, norm, odd, radius


def angle_right(z):
    """Argument in degrees on the open right half-plane."""
    assert z[0].a > 0
    for k in range(-90, 91, 30):
        x, y = mul(z, cis(PI.scale(-k, 180)))
        if x.a > 0 and 3*max(abs(y.a), abs(y.b)) <= x.a:
            angle = odd(y*x.inv(), alternating=True)
            return ONE.scale(k) + (angle*PI.inv()).scale(180)
    raise AssertionError("Insufficient angular resolution")


def phases(c):
    s = radius(c.scale(1, 180))
    x, y = mul((s, R(0)), cis(c*PI.scale(1, 180)))
    # A/B = exp(-45i) (1+iC/B)/sqrt(2), Q/B = exp(45i) (1-iC/B)/sqrt(2).
    def value(z, offset):
        return (angle_right(z) + ONE.scale(offset)
                + (log(norm(z).scale(1, 2))*LOG2.inv()).scale(180))
    return value((ONE-y, x), -45), value((ONE+y, -x), 45-144)


def test_lifted_seed():
    # F_Q rises to its maximum at 90 and then falls. F_A moves oppositely.
    # The two brackets are in thousandths of a degree.
    limits = []
    for lo, hi, left, right, initial_sign in (
        (46902, 46903, -343, -342, -1),
        (133319, 133320, -471, -470, 1),
    ):
        assert phases(ONE.scale(lo, 1000))[1].sign() == initial_sign
        assert phases(ONE.scale(hi, 1000))[1].sign() == -initial_sign
        a, _ = phases(R(lo*S//1000, hi*S//1000))
        assert left*S < a.a <= a.b < right*S
        limits.append(a)

    bottom, top = phases(ONE.scale(90))
    assert 37*S < top.a <= top.b < 38*S
    assert -1180*S < bottom.a <= bottom.b < -1179*S

    # The three bounds separate the complete sets of incoming levels.
    # No outgoing-arm levels are counted. A decreasing phase crosses into
    # the interior at the incoming arm, giving positive signed distance degree.
    def strip(v):
        k = v.a // (360*S)
        assert k*360*S < v.a <= v.b < (k+1)*360*S
        return k

    down = list(range(strip(limits[0]), strip(bottom), -1))
    up = list(range(strip(bottom)+1, strip(limits[1])+1))
    assert down == [-1, -2, -3] and up == [-3, -2]
    assert len(down) - len(up) == 1

    # Throughout the selected interval, 45 < c < 135, hence s > 3/4
    # and sin c >= 1/sqrt(2). These bounds imply |A/B| < s < 1 < |Q/B|.
    # Thus C precedes every incoming A, and the entire B-to-C loop with
    # its chord lies in the unit disk, giving winding zero about Q.
    low = ONE.scale(3, 4)
    assert radius(ONE.scale(135, 180)).a > low.b
    cross = low*radius(ONE)
    assert (ONE-cross).b < (low*low).a
    assert (ONE + low*low + cross.scale(2)).scale(1, 2).a > S
    print("Incoming levels", down, up, "signed degree", len(down)-len(up))


if __name__ == "__main__":
    test_lifted_seed()
