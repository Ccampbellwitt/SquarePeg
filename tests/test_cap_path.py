"""An explicit positive crossing in the terminal cap."""
from test_two_sign_sweep import estimates, ONE, S, R


def test_path():
    for i in range(1215*16,1219*16):
        f, g, d, u = estimates(ONE.scale(738), R(0), R(i*S//16, (i+1)*S//16))
        assert 0 < f.a and f.b < 27*S
        assert u.a > 360*S
        if i == 1215*16:
            assert g.b < d.a
        if i == 1219*16-1:
            assert g.a > d.b


if __name__ == '__main__':
    test_path()
