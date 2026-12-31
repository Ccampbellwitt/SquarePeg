"""Exact examples of the refined outward-ray marker degrees.

The winding ladder is a paper theorem, including nontransverse
continuous curves. These rational polygons are local checks, not
square-free examples.
"""
from fractions import Fraction as F
from test_observer_markers import arc, det, sub, winding, on, edges, simple_positive
import test_same_observer_180 as ex


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def point(A,D,t):
    return tuple(x+t*y for x,y in zip(A,D))


def ray_crossings(r,A,D):
    """Half-open signed scalar H crossings on t>1."""
    out=[]
    for U,V in zip(r,r[1:]):
        u,v=sub(U,A),sub(V,A)
        h,j=det(D,u),det(D,v)
        sign=1 if h<=0<j else -1 if j<=0<h else 0
        if not sign:
            continue
        t=F(j*dot(D,u)-h*dot(D,v),(j-h)*dot(D,D))
        if t>1:
            out.append((t,sign))
    return out


def breaks(p,A,D):
    """Include endpoints of collinear ray segments."""
    out={F(1)}
    for U,V in edges(p):
        u,v=sub(U,A),sub(V,A)
        h,j=det(D,u),det(D,v)
        if h==j==0:
            out.update(t for t in (F(dot(D,u),dot(D,D)),F(dot(D,v),dot(D,D))) if t>1)
        elif h!=j and h*j<=0:
            t=F(j*dot(D,u)-h*dot(D,v),(j-h)*dot(D,D))
            if t>1:
                out.add(t)
    out.add(max(out)+1)
    return sorted(out)


def check_ladder(p,A,B,C,Q,qa,wq):
    simple_positive(p)
    assert winding(p,Q)==wq
    short=arc(p,C,B,1)
    long=arc(p,B,C,1)
    assert A not in short
    D=sub(Q,A)
    assert winding(short,Q)==qa
    assert winding(long,Q)==wq-qa
    wide=[(t,h) for t,h in ray_crossings(short,A,D)
          if winding(long,point(A,D,t))==1]
    narrow=[(t,h) for t,h in ray_crossings(long,A,D)
            if winding(short,point(A,D,t))==0]
    j0=2*qa-wq
    assert sum(h for _,h in wide)==int(j0>=-1)-1
    assert sum(h for _,h in narrow)==1-int(j0>=0)
    if qa==-1 and wq==0:
        assert sum(h*k for t,h in wide for u,k in narrow if t<u)==-1

        # Actual closed-domain bridge via adjacent exterior colors.
        ts=breaks(p,A,D)
        exterior=[]
        for a,b in zip(ts,ts[1:]):
            z=point(A,D,(a+b)/2)
            if any(on(z,u,v) for u,v in edges(p)):
                continue
            if winding(p,z)==0:
                exterior.append((a,b,winding(short,z)))
        assert exterior[0][2]==-1 and exterior[-1][2]==0
        j=next(j for j,(_,_,k) in enumerate(exterior) if k>=0)
        a,b=exterior[j-1][1],exterior[j][0]
        assert a<b and exterior[j-1][2]==-1 and exterior[j][2]==0
        Y,Z=point(A,D,a),point(A,D,b)
        assert any(on(Y,u,v) for u,v in zip(short,short[1:]))
        assert any(on(Z,u,v) for u,v in zip(long,long[1:]))
        assert winding(long,Y)==1 and winding(short,Z)==0
        assert 1<a<b
        assert not any(a<x<b or a<y<b for x,y,_ in exterior)


def test_ray_ladder_refined_polygon():
    p=[ex.B,ex.Ai,ex.Ae,(F(0),F(3)),(F(-3),F(0)),(F(0),F(-3)),
       (F(3),F(-3)),ex.Ci,ex.Ce,ex.P1,ex.T,ex.P2]
    check_ladder(p,ex.Ai,ex.B,ex.Ci,ex.Qi,0,1)
    check_ladder(p,ex.Ae,ex.B,ex.Ce,ex.Qe,-1,0)


def test_ray_ladder_shared_marker_polygon():
    B=(F(1),F(0))
    M=(F(0),F(0))
    Ai=(F(36,41),F(-45,41))
    Ci=(F(-9,41),F(-40,41))
    Qi=(F(-4,41),F(5,41))
    Ae=(F(66,61),F(-55,61))
    Ce=(F(11,61),F(-60,61))
    Qe=(F(6,61),F(-5,61))
    p=[B,Ai,Ae,(F(3),F(3)),(F(-3),F(3)),(F(-3),F(-3)),Ci,Ce,M]
    check_ladder(p,Ai,B,Ci,Qi,0,1)
    check_ladder(p,Ae,B,Ce,Qe,-1,0)


if __name__=='__main__':
    test_ray_ladder_refined_polygon()
    test_ray_ladder_shared_marker_polygon()
