"""Exact sharp local geometry and side-marker counterexamples."""
from fractions import Fraction as F
from test_observer_markers import A,B,C,Q,arc,edges,simple_positive,winding,sub

def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]

def norm2(x):
    return dot(x,x)

def dist2_segment(p,a,b):
    e=sub(b,a)
    z=sub(p,a)
    t=max(F(0),min(F(1),F(dot(z,e),norm2(e))))
    return norm2((z[0]-t*e[0],z[1]-t*e[1]))

def check_disk(poly,o,r,mark):
    simple_positive(poly)
    assert winding(poly,Q)==1
    assert winding(poly,o)==0
    r2=r*r
    assert norm2(sub(o,mark))==r2
    assert all(dist2_segment(o,a,b)>=r2 for a,b in edges(poly))

def test_sharp_diagonal_disk():
    # Exact Voronoi-region vertices attain the sharp normalized bound.
    for i in range(1,10):
        l=F(i,10)
        R=(l,l)
        for u,v in [(-l,1-l),(-l,l-1),(1-l,l),(1-l,-l)]:
            x,y=(u+v)/2,(u-v)/2
            o=(l+x,l+y)
            rad=norm2((x,y))
            assert 2*rad==l*l+(1-l)**2
            assert all(norm2(sub(o,p))>=rad for p in (A,B,C,Q))
    # An actual reverse-order Jordan polygon attains equality at l=1/2.
    R=(F(1,2),F(1,2))
    poly=[A,C,R,(1,F(1,2)),B,(2,0),(2,2),(-1,2),(-1,-1)]
    assert R in arc(poly,C,B,1)
    check_disk(poly,(F(1,2),0),F(1,2),R)

def test_side_marker_has_no_uniform_disk_bound():
    R=(1,F(1,2))
    for d in [1,10,100,10000]:
        eps=F(1,64*d)
        poly=[B,A,R,(1,F(3,4)),(1+eps,F(5,4)),C,
              (-2,1),(-2,-1),(1,-1)]
        assert R in arc(poly,A,C,1)
        check_disk(poly,(1+d,F(1,2)),F(d),R)

if __name__=="__main__":
    test_sharp_diagonal_disk()
    test_side_marker_has_no_uniform_disk_bound()
