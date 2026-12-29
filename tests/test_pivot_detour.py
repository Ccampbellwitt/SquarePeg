"""Integer enclosures for the component separation in pivot-detour.md."""
from spiral_intervals import LOG2, ONE, S, cis, log, radius
from test_pivot_example import FAST
from test_quarter_rise import DEG


def exp_negative(n, d):
    """Enclose exp(-n/d) using the existing base-two radius arithmetic."""
    return radius(ONE.scale(2*n, d)*LOG2.inv())


def power_drop(degrees, octave=342):
    return radius(ONE.scale(2*degrees, octave))


def test_detour_faces():
    h = exp_negative(34, 100)
    sqrt2 = radius(ONE).inv()
    u = power_drop(855, 360)
    # Chord disks force strict angular gaps on the closed proposed region.
    gap = sqrt2*u*h.inv()
    assert gap.b < cis(DEG.scale(25))[1].a
    assert gap.b < 2*cis(DEG.scale(12))[1].a
    # Both A faces. The outgoing face has the smaller increment.
    out = power_drop(1215).scale(101, 100)
    assert (h+sqrt2*out-ONE.scale(2, 10000)).a > power_drop(90).b
    assert power_drop(2075, 360).b < out.a
    assert (log(ONE-sqrt2*out)+FAST.scale(65)).a > 0
    assert h.a > (sqrt2*power_drop(1035)).b
    # The lower C cut. Small A and the first incoming minimum.
    assert 10*(power_drop(2140, 360)).b < S
    assert 101*power_drop(1215, 360).b < 10*S
    small = log(ONE-sqrt2.scale(1, 10))+FAST.scale(65)
    minimum = log(ONE-sqrt2*power_drop(1035))+FAST.scale(90)
    assert 100*min(small.a, minimum.a) > -3*S and minimum.b < 0


def test_detour_inside():
    h = exp_negative(34, 100)
    u = power_drop(855, 360)
    low_c = exp_negative(3, 100)*power_drop(115)
    level = power_drop(33, 360)
    # Lower edge of the original strip, first for ordinary B, then inserted B.
    lower = level * radius(ONE.scale(4, 5)).inv()
    assert (ONE+low_c*low_c-u*u).a > (lower*lower).b
    lower = level.scale(101, 100)
    drop = power_drop(115)
    assert (h*h+drop*drop-u*u).a > (lower*lower).b
    # Upper edge.
    scale = power_drop(303, 360)
    assert 2*(scale*scale).b < S
    # Potential intersection with H on its own lift.
    assert 4*cis(DEG.scale(15))[1].a > S
    assert 8*cis(DEG.scale(8))[1].a > S
    r, g = power_drop(75), power_drop(307)
    assert ((ONE+r*r)*g*g).b < (h*h).a


if __name__ == "__main__":
    test_detour_faces()
    test_detour_inside()
    print("Detour separation checks passed.")
