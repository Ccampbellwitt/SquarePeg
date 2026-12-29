"""Both inner triangles at the outer pivot exit."""
from spiral_intervals import ONE, R, S, radius, cis, norm
from test_two_sign_sweep import DEG, E, estimates


def test_notched_exit():
    for middle, a, b, q0, g0 in [(493564,194,75,218,159),(125609,188,147,257,235)]:
        v = ONE.scale(360)
        th = ONE.scale(-9)
        lo = ONE.scale(middle-2,1000)
        hi = ONE.scale(middle+2,1000)
        fl = estimates(v,th,lo)[0]
        fh = estimates(v,th,hi)[0]
        assert fl.b < 0 < fh.a
        p = R(lo.a,hi.b)
        _,g,_,_ = estimates(v,th,p)
        assert g0*S < g.a and g.b < (g0+1)*S
        t = radius(p.scale(1,180))
        x,y = cis((p+E)*DEG)
        x,y = t*x,t*y
        z = ONE-y,x-ONE
        q = x-y,x+y-ONE
        aa = norm(z).inv().scale(8)
        for lower, m in [(a,aa),(b,aa*t*t),(q0,aa*norm(q))]:
            assert lower**2*S < 10000*m.a and 10000*m.b < (lower+1)**2*S


if __name__ == "__main__":
    test_notched_exit()
