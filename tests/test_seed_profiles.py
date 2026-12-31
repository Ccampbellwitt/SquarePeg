"""Exact interval checks of the 243/252 degree probe profiles.

Not a verification of continuation on an arbitrary Jordan curve.
All inequalities below use fixed-point outward intervals.
"""
from spiral_intervals import ONE, S, norm
from test_angle_lifts import around_q, prediction, theta, vertex
from test_double_projection import side_sign
from test_spiral_degrees import roots
from test_spiral_closure import triangle_data


def reading(observer, first, second, residue, opening):
    def reference(p):
        if p[0].a > observer[0].b:
            return theta(p, opening) if len(p) == 3 else p[1]
        assert p[0].b < observer[0].a
        return theta(observer, opening) - ONE.scale(180 * observer[1])

    diff = reference(first) - reference(second) - ONE.scale(residue)
    k = (diff.a + 180*S) // (360*S)
    assert (360*k-180)*S < diff.a <= diff.b < (360*k+180)*S
    return residue + 360*k


def profile(num, opening, expected, diagonal_separator, side_separator):
    carrier, exterior, interior, reverse, other, auxiliary = [], [], [], [], [], []
    count = 0
    for start, j, middle, ext, sign, b, a, c, hit in roots(num, 1, "diagonal"):
        count += 1
        # Check the widened inner cap before any label filtering.
        vb, vc = vertex(b, opening), vertex(c, opening)
        side_sq = norm((vb[0]-vc[0], vb[1]-vc[1])).scale(1, 2)
        assert all(v[0].b < 100*side_sq.a for v in (a,b,c))
        n = tuple(reading(*v, opening) for v in
                  [(a,b,c,-90), (b,c,a,-45), (c,a,b,-45)])
        h = None
        if not ext:
            ang, q2 = prediction(b,c,opening)
            q = (q2,ang)
            h = tuple(reading(*v, opening) for v in
                      [(a,b,q,-45), (b,a,q,90), (c,a,q,-90)])
        # Compare the actual original marked I class, not merely a new
        # observer-reading class. For the reversed positive pitch chart
        # original n is middle-indicator minus enumerated winding.
        triple, mid = triangle_data(start, j, middle, b, a, c, hit)
        n_orig = tuple(int(i == mid)-v for i,v in enumerate(triple))
        old_i = False
        if not ext and bool(j) != middle and n_orig == (0,0,0):
            q_orig = (around_q(b,c,-90,ang,q2,opening),
                      around_q(c,a,45,ang,q2,opening),
                      around_q(a,b,45,ang,q2,opening))
            old_i = q_orig == (0,0,1)
        assert old_i == (n == (-90,-45,-45) and h == (315,90,270))
        x,y,z = -hit,-start-ONE.scale(j),-start-ONE.scale(1-j)
        # Exact two-leg corner B=-r,C=r has normalized B/(C-B)=-1/2.
        assert y.scale(2).b < -S or y.scale(2).a > -S
        if n == (-90,-45,-45) and h == (315,90,270):
            assert j and not middle and y.b < z.a and z.b < x.a
            assert z.b < 0
            assert 100*(-z).a > 75*(-y).b
            assert 100*(-z).b < 94*(-y).a
            assert side_sign(a,b,c,opening,False) == sign
            # Independent normalized physical-side orientation.
            da = vb[0]*vc[0]+vb[1]*vc[1]
            assert da.sign() and a[1]*da.sign() == sign
            carrier.append((z*(x-z).inv(),y,sign))
        elif n == (270,-405,-45) and not middle == bool(j):
            assert x.b < y.a
            side = x*(y-x).inv()
            if ext:
                assert j and x.b < y.a and y.b < z.a and y.a > 0
                exterior.append((side,sign))
            elif h == (-45,90,-90):
                assert j and x.b < y.a and y.b < z.a and x.b < 0 < z.a
                assert y.sign() != 0
                assert side_sign(a,b,c,opening,True) == sign
                interior.append((side,x,y,z,sign))
            else:
                other.append(side)
        elif not j and not middle and ext and n == (-90,315,-45):
            # Here the enumerator's (A,B,C) = (Q,C,B) in the original chart.
            assert z.b < y.a and y.b < x.a and x.a > 0
            auxiliary.append((x,y,z,sign))
        elif n == (270,-45,-45) and h == (-45,-270,-90):
            assert j and middle and y.b < x.a and x.b < z.a and z.a > 0
            assert y.sign() != 0
            reverse.append((x,y,z,sign))
    assert (count,len(carrier),len(exterior),len(interior),len(reverse)) == expected
    assert sum(r[-1] for r in carrier) == -1
    assert all(r[0].b < e[0].a for r in carrier for e in exterior)
    assert all(r[0].b < e.a for r in carrier for e in other)
    assert sorted(exterior,key=lambda p:p[0].a)[0][1] == -1
    assert [s for _,s in sorted(exterior,key=lambda p:p[0].a)] == [-1,1,-1]

    # The T roots cross every I side position with signed prefix +1.
    # Disjoint intervals certify the exact order and the pairing.
    ordered = sorted(carrier+[(s,y,k) for s,x,y,z,k in interior],
                     key=lambda r:r[0].a)
    assert all(a[0].b < b[0].a for a,b in zip(ordered,ordered[1:]))
    for s,_,_ in carrier:
        assert sum(k for t,x,y,z,k in interior if t.b < s.a) == 1
    assert sum(r[-1] for r in interior) == 1
    incoming = sorted([r for r in interior if r[2].b < 0],key=lambda r:r[0].a)
    outgoing = sorted([r for r in interior if r[2].a > 0],key=lambda r:r[0].a)
    assert [k for *_,k in incoming] == [1,-1]*(len(incoming)//2)+[1]
    assert [k for *_,k in outgoing] == [-1,1]*(len(outgoing)//2)
    for left,right in zip(outgoing[::2],outgoing[1::2]):
        assert all(c[0].b < left[0].a or right[0].b < c[0].a for c in carrier)

    # Every T sees exactly -1 of R along the increasing unit-gap row,
    # starting from any I. Includes the final outgoing T even though
    # its two intermediate R hits cancel rather than being absent.
    r_in = [r for r in reverse if r[1].b < 0]
    assert len(r_in) == 1 and r_in[0][-1] == -1
    rx,ry,rz,_ = r_in[0]
    assert 100*rz.b < diagonal_separator*(-ry).a
    assert 100*rx.a > side_separator*(-ry).b
    assert all(y.b < ry.a for _,y,_ in carrier)
    for _,x,y,z,_ in interior:
        assert 100*z.b < side_separator*(-x).a
        if y.b < 0:
            assert 100*z.a > diagonal_separator*(-y).b
    out_r = sorted([r for r in reverse if r[1].a > 0],key=lambda r:r[1].a)
    assert [k for *_,k in out_r] == [1,-1,1]
    assert all(r[1].b < s[1].a for r,s in zip(out_r,out_r[1:]))
    assert all(100*z.b < 270*y.a for x,y,z,k in out_r)
    for _,x,y,z,k in outgoing[:-1]:
        assert 100*z.a > 270*y.b
        assert y.b < out_r[0][1].a
    last = outgoing[-1]
    assert last[-1] == 1
    assert out_r[1][1].b < last[2].a <= last[2].b < out_r[2][1].a
    for _,x,y,z,k in interior:
        assert all(y.a > r[1].b or y.b < r[1].a for r in reverse)
        assert sum(r[-1] for r in reverse if r[1].b < y.a) == -1
    # Fixed-C closing charge from any T to the collapsed gap.
    # Use B/C as the increasing normalized closing coordinate;
    # the normalized signs agree with the unit-gap row.
    for x,y,z,k in reverse:
        assert x.a>0 and z.a>0 and 100*z.b<117*x.a
        if y.a>0:
            assert 100*x.a>121*y.b
    rv=[(y*z.inv(),k) for x,y,z,k in reverse]
    assert sum(k for _,k in rv)==0
    for _,x,y,z,k in interior:
        v=y*z.inv()
        assert all(v.b < f.a or f.b < v.a for f,_ in rv)
        assert sum(k for f,k in rv if v.b < f.a)==1

    # Extra exterior Q hit, whose predicted original A is outside.
    # Its incoming mixed-arm cluster is between every carrier and
    # every T on the original unit-gap row. It precedes every R.
    assert len(auxiliary)==3
    ein=[r for r in auxiliary if r[2].b<0]
    eout=sorted([r for r in auxiliary if r[2].a>0],key=lambda r:r[2].a)
    assert len(ein)==1 and ein[0][-1]==-1
    ex,ey,ez,_=ein[0]
    assert ey.b<0 and 100*ex.a>107*(-ez).b
    assert all(y.b<ez.a for _,y,_ in carrier)
    assert all(ez.b<y.a for _,x,y,z,k in interior)
    assert all(ez.b<y.a for x,y,z,k in reverse)
    assert [k for *_,k in eout]==[1,-1]
    for x,y,z,k in eout:
        assert y.a>0 and 100*y.b<179*z.a
        assert 100*z.a>51*y.b
        assert all(t[2].b<z.a for t in interior)
    for _,x,y,z,k in interior:
        if y.b<0:
            assert 100*z.a>179*(-y).b
        else:
            assert 100*z.a>198*y.b
            assert 100*y.b<51*z.a
            assert 100*y.b<66*(-x).a


def test_seed_profiles():
    profile(13,243,(154,11,3,17,4),178,148)
    profile(3,252,(148,11,3,13,4),175,146)


if __name__ == "__main__":
    test_seed_profiles()
