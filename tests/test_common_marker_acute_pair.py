"""Exact rational counterexample to local common-marker/acute-pair contact.

Neither a global square-free curve nor an original two-ended cap.
Both sides carry the required refined labels throughout a positive band.
"""
from fractions import Fraction as F
from test_same_observer_180 import (
    add, sub, mul, im, cross, dot, edge_loop, on_seg, meets, winding,
)
B = (F(1), F(0))
M = (F(0), F(0))

def triangle(lam):
    x,y = 1-lam,lam
    D = (x/(x*x+y*y), y/(x*x+y*y))
    A = sub(B,D)
    C = add(A,im(D))
    Q = add(B,im(D))
    assert add(A,mul(sub(Q,A),lam)) == M
    return A,C,Q

Ai,Ci,Qi = triangle(F(9,10))
Ae,Ce,Qe = triangle(F(11,10))
outer = [(F(3),F(3)),(F(-3),F(3)),(F(-3),F(-3))]
polygon = [B,Ai,Ae,*outer,Ci,Ce,M]

def arc(p,u,v):
    i,j = p.index(u),p.index(v)
    return p[i:j+1] if i<j else p[i:]+p[:j+1]

def labels(p,a,c,q):
    arcs = [arc(p,c,B),arc(p,a,c),arc(p,B,a)]
    n = tuple(winding(ar,o) for ar,o in zip(arcs,(a,B,c)))
    qs = tuple(winding(ar,q) for ar in arcs)
    return n,qs

def check_simple(p):
    e = list(edge_loop(p))
    assert sum(cross(a,b) for a,b in e)>0
    assert all(a!=b for a,b in e)
    assert all(cross(sub(b,a),sub(c,b)) or dot(sub(b,a),sub(c,b))>0
               for a,b,c in zip(p,p[1:]+p[:1],p[2:]+p[:2]))
    for i,(a,b) in enumerate(e):
        for j,(c,d) in enumerate(e):
            if i<j and j-i not in [1,len(e)-1]:
                assert not meets(a,b,c,d),(i,j,a,b,c,d)

def check_labels(p):
    assert winding(p,Qi)==1 and winding(p,Qe)==0
    assert labels(p,Ai,Ci,Qi)==((0,1,0),(0,1,0))
    assert labels(p,Ae,Ce,Qe)==((0,1,0),(-1,1,0))
    # True observer increments from B to C about the common M use
    # one positive full turn plus the geometric minor residue.
    for c in (Ci,Ce):
        assert winding(arc(p,B,c),M)==1

def test_common_marker_pair():
    assert dot(sub(B,Ai),sub(B,Ai)) > dot(sub(B,Ae),sub(B,Ae))
    check_simple(polygon)
    check_labels(polygon)
    for a,b in edge_loop(polygon):
        assert not on_seg(a,b,(F(1),F(-1)))
        assert not on_seg(a,b,(F(0),F(-1)))

def test_connected_common_marker_positive_band():
    e=F(1,1000)
    lo=lambda v:mul(v,1-e)
    hi=lambda v:mul(v,1+e)
    p = [hi(B),lo(Ai),hi(Ai),lo(Ae),hi(Ae),*outer,
         lo(Ci),hi(Ci),hi(Ce),lo(Ce),M]
    check_simple(p)
    # All Q(s) stay off the boundary with unchanged prediction signs.
    # The lambda=1 candidate's other two corners stay off as well.
    for v in (Qi,Qe,(F(1),F(-1)),(F(0),F(-1))):
        assert not any(meets(lo(v),hi(v),a,b) for a,b in edge_loop(p))
    unit=[]
    for a,b in edge_loop(p):
        unit.append(a)
        unit.extend(v for v in (B,Ai,Ae,Ci,Ce)
                    if v not in (a,b) and on_seg(a,b,v))
    check_labels(unit)
    # For every scale t in [1-e,1+e], the true vertices tB,tA,tC
    # lie on their explicit radial boundary segments. M=0 remains
    # the genuine shared marker at the same lambda for both classes.
    # These triples vary by direct similarities. Their chords avoid
    # the relevant true observers and Q throughout; all winding labels
    # persist because each scaled Q is clear of the entire boundary.
    for t in (1-e,1+e):
        for v in (B,Ai,Ae,Ci,Ce):
            assert any(on_seg(a,b,mul(v,t)) for a,b in edge_loop(p))
        assert add(mul(Ai,t),mul(mul(sub(Qi,Ai),t),F(9,10)))==M
        assert add(mul(Ae,t),mul(mul(sub(Qe,Ae),t),F(11,10)))==M

if __name__=='__main__':
    test_common_marker_pair()
    test_connected_common_marker_positive_band()
