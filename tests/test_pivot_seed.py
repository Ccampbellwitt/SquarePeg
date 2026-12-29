"""Integer enclosures at the two ends of the moving anchor interval."""
from spiral_intervals import ONE, S, LOG2, log, radius
from test_lifted_seed import phases


def test_combined_degree():
    # Interior phase interval for Q on the incoming arm. Recheck all bounds.
    levels = []
    for l, h, initial in [(46902, 46903, -1), (133319, 133320, 1)]:
        from spiral_intervals import R
        assert phases(ONE.scale(l, 1000))[1].sign() == initial
        assert phases(ONE.scale(h, 1000))[1].sign() == -initial
        a, _ = phases(R(l*S//1000, h*S//1000))
        levels.append(a)
    low, top = phases(ONE.scale(90))
    assert 0 < top.a <= top.b < 216*S
    assert -1180*S < low.a <= low.b < -1179*S

    # Model incoming levels F_A = 360 k; outgoing levels F_A = -216 + 360 k.
    def strip(x, offset):
        n = (x.a + offset*S)//(360*S)
        assert (360*n-offset)*S < x.a <= x.b < (360*(n+1)-offset)*S
        return n

    def counts(off):
        m, l, r = [strip(x, off) for x in (low, *levels)]
        return ([360*k-off for k in range(l, m, -1)],
                [360*k-off for k in range(m+1, r+1)])

    p, q = counts(0)
    a, b = counts(216)
    assert (p, q) == ([-360,-720,-1080],[-1080,-720])
    assert (a, b) == ([-576,-936],[-936,-576])
    assert len(p)-len(q)-len(a)+len(b) == 1

    # For C on the outgoing tail the first maximum occurs at c=90.
    s = radius(ONE.scale(90+216, 180))
    modulus = (ONE+s)*radius(ONE)
    phase = (log(modulus)*LOG2.inv()).scale(360)-ONE.scale(99)
    assert phase.b < -48*S
    # For the incoming tail every maximum from the second onward is negative.
    modulus = (ONE+radius(ONE.scale(450, 180)))*radius(ONE)
    assert ((log(modulus)*LOG2.inv()).scale(360)).b < 99*S
    print("Five incoming and four outgoing roots, total signed degree +1")


def test_oscillation():
    def pow2(n, d):
        return radius(ONE.scale(-2*n, d)) if n <= 0 else radius(ONE.scale(2*n, d)).inv()
    def angle(x):
        return (log(x)*LOG2.inv()).scale(360)
    inward = angle(pow2(3,8)+pow2(-3,4))
    outward = angle(pow2(5,8)+pow2(-1,4))
    both = angle(pow2(13,8)+pow2(-1,4))
    assert 331015*S < 1000*inward.a <= 1000*inward.b < 331016*S
    assert outward.a > 451*S
    assert both.a > 710*S
    print("Incoming threshold in (331.015, 331.016) degrees")


if __name__ == "__main__":
    test_combined_degree()
    test_oscillation()
