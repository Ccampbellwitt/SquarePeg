"""Outward integer enclosures for the equal-radius pivot example.

See docs/pivot-example.md. All angles are in degrees. The two exponential
rates use natural logarithms per degree. An argument multiplied by a
rate is consequently measured in natural logarithms of the radius.
"""
from spiral_intervals import ONE, R, S, LOG2, add, cis, log, mul, norm, radius
from test_quarter_rise import angle, DEG, det, dot

FAST = LOG2.scale(1, 342)
SLOW = LOG2.scale(1, 360)
SPEED = R(SLOW.a, FAST.b)
I = (R(0), ONE)


def germ(d, speed):
    size = radius((d*speed*LOG2.inv()).scale(2))
    return mul((size, R(0)), cis(DEG*d))


def bq(a):
    b = add(mul((ONE, ONE), a), (R(0), -ONE))
    q = add((ONE, -ONE), (-a[1], a[0]))
    return b, q


def phase(z, k=FAST):
    return log(norm(z)).scale(1, 2)+k*angle(z)


def check_seed(d, speed):
    # The intervals for the secant rate, the local decay at x+d, and the
    # local decay at x+arg(b) are used independently.
    a = germ(d, speed)
    b, q = bq(a)
    db = mul(mul((ONE, ONE), a), (-speed, DEG))
    assert (dot(b, db)+SPEED*DEG.inv()*det(b, db)).b < 0
    assert -95*S < angle(b).a <= angle(b).b < -75*S
    assert -52*S < angle(q).a <= angle(q).b < -32*S
    assert 210*S < 100*norm(q).a <= 100*norm(q).b < 270*S
    assert 42*S < 100*(phase(q, SPEED)*LOG2.inv()).a
    assert 100*(phase(q, SPEED)*LOG2.inv()).b < 60*S


def test_pivot_model():
    # Bound the maximum modulus directly by monotonicity of the exponential.
    assert 100*radius(ONE.scale(958, 180)).b < 16*S
    d = R(98331*S//100, 98332*S//100)
    assert phase(bq(germ(R(d.a), SLOW))[0], SLOW).a > 0
    assert phase(bq(germ(R(d.b), SLOW))[0], SLOW).b < 0
    start = angle(bq(germ(d, SLOW))[0])
    assert -84*S < start.a <= start.b < -83*S
    # End signs on every secant-rate interval, then the derivative over d.
    for j in range(100):
        v = R(SLOW.a+j*(FAST.b-SLOW.a)//100,
              SLOW.a+(j+1)*(FAST.b-SLOW.a)//100)
        assert phase(bq(germ(ONE.scale(958), v))[0], SPEED).a > 0
        assert phase(bq(germ(ONE.scale(986), v))[0], SPEED).b < 0
    for k in range(280):
        check_seed(R((9580+k)*S//10, (9581+k)*S//10), SPEED)


def test_pivot_tail():
    # Geometric estimates used to separate H from the earlier predictions.
    speed = radius(ONE.scale(89, 171)).inv()
    assert 10000*(speed*speed*norm((FAST, DEG))).b < 9*S
    assert 100*radius(ONE.scale(96274, 17100)).b < 15*S
    large_d = radius(ONE.scale(2000, 171))
    assert 20000*(large_d*large_d).b < 9*S
    small_prediction = radius(ONE.scale(640, 180))
    assert 27000*(small_prediction*small_prediction).b < 79**2*S
    d0 = R(96274*S//100, 96275*S//100)
    assert phase(bq(germ(R(d0.a), FAST))[0]).a > 0
    assert phase(bq(germ(R(d0.b), FAST))[0]).b < 0
    b, q = bq(germ(d0, FAST))
    assert -88*S < angle(b).a <= angle(b).b < -86*S
    # The explicit fourth contact with the join at -600 degrees.
    a = germ(d0, FAST)
    x = ONE.scale(-240)-angle(q)
    assert -197*S < x.a <= x.b < -196*S
    assert -284*S < (x+angle(b)).a <= (x+angle(b)).b < -283*S
    assert 766*S < (x+d0).a <= (x+d0).b < 767*S
    r = radius((-x).scale(1, 171)).inv()
    side = norm((b[0]-a[0], b[1]-a[1]))*r*r
    assert 1597**2*S < 10**6*side.a <= 10**6*side.b < 1598**2*S
    q2 = norm(q)*r*r
    assert 2308**2*S < 10**6*q2.a <= 10**6*q2.b < 2310**2*S
    assert 101**2*S < 100**2*(q2*radius(ONE.scale(240,171))*radius(ONE.scale(240,171))).a
    assert q2.b < (radius(ONE.scale(600,171)).inv()*radius(ONE.scale(600,171)).inv()).a
    # Moving the join to -405 captures the alternating predictions.
    assert 101*radius(ONE.scale(45,171)).inv().b < 120*S
    assert 200*radius(ONE.scale(405,171)).b < 100*S
    assert 100*phase(q).b < 36*S
    assert 100*(phase(q)-FAST.scale(360)).b < -36*S
    assert 10000*norm(add(b, I)).b < 21**2*S
    assert 100*FAST.a*360 > 72*S
    # The left endpoint and first two stationary phases after it.
    for n in (975, 1125, 1305):
        v = phase(bq(germ(ONE.scale(n), FAST))[0])
        assert -339*S < 1000*v.a <= 1000*v.b < -1*S
    # The replaced arc has angular width 1/10000 degree.
    error = R(-S//100000, S//100000)
    b = add(b, (error, error))
    off = add(b, I)
    assert 19**2*S < 10000*norm(off).a <= 10000*norm(off).b < 21**2*S
    assert -73*S < angle(off).a <= angle(off).b < -72*S
    deriv = mul(b, (-FAST, DEG))
    assert 10000*norm(deriv).b < 9*S
    assert (dot(off, deriv)+SPEED*DEG.inv()*det(off, deriv)).sign() != 0


def test_pivot_phase_bound():
    # On G, the transformed phase runs from 600/19 down to -2000/19.
    assert 600 < 32*19 and 2000 < 228*19
    # On H use .79 < |H| < 1.21 and -105 < arg H < -75.
    # Raising to integer powers gives the two strict log2 inequalities
    # 360 log2(.79) > -123 and 360 log2(1.21) < 100.
    assert 79**120 * 2**41 > 100**120
    assert 121**18 < 100**18 * 2**5
    assert -105-123 == -228 and -75+100 < 32
    assert 32+228 < 331


if __name__ == "__main__":
    test_pivot_model()
    test_pivot_tail()
    test_pivot_phase_bound()
    print("Pivot example and incoming phase checks passed.")
