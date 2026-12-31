"""Exact rational obstruction: same B and side over a positive band.

Not a square-free curve or a counterexample to a two-ended cap.
"""
from fractions import Fraction as F
B=(F(0),F(0))
Ai=(F(24,25),F(7,25));Ae=(F(12,13),F(5,13))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def mul(a,k):return tuple(x*k for x in a)
def im(a):return (-a[1],a[0])
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def orient(a,b,c):return cross(sub(b,a),sub(c,a))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
Ci=sub(Ai,im(Ai));Ce=sub(Ae,im(Ae))
Qi=mul(im(Ai),-1);Qe=mul(im(Ae),-1)
M=mul(Ce,F(1,2))
P1=mul(Ce,F(51,100));P2=mul(Ce,F(49,100))
T=add(M,mul(sub(Qe,M),F(11,10)))
poly=[B,Ai,Ae,(F(0),F(3)),(F(-3),F(0)),(F(0),F(-3)),(F(3),F(-3)),Ci,Ce,P1,T,P2]
def edge_loop(v):return zip(v,v[1:]+v[:1])
def on_seg(a,b,p):return orient(a,b,p)==0 and dot(sub(p,a),sub(p,b))<=0
def meets(a,b,c,d):
    if any(on_seg(*v) for v in [(a,b,c),(a,b,d),(c,d,a),(c,d,b)]):return True
    return orient(a,b,c)*orient(a,b,d)<0 and orient(c,d,a)*orient(c,d,b)<0
def winding(v,p):
    ans=0
    for a,b in edge_loop(v):
        assert not on_seg(a,b,p),(a,b,p)
        if a[1]<=p[1]<b[1] and orient(a,b,p)>0:ans+=1
        elif b[1]<=p[1]<a[1] and orient(a,b,p)<0:ans-=1
    return ans
def arc(u,v):
    i,j=poly.index(u),poly.index(v)
    return poly[i:j+1] if i<j else poly[i:]+poly[:j+1]
def winding_labels(a,b,c,q):
    arcs=[arc(c,b),arc(a,c),arc(b,a)] # positive opposite arcs for reverse ABC
    n=tuple(winding(ar,obs) for ar,obs in zip(arcs,(a,b,c)))
    qs=tuple(winding(ar,q) for ar in arcs)
    return n,qs
def mark_hits(a,q,ar):
    out=[]
    v=sub(q,a)
    for u,w in zip(ar,ar[1:]):
        d=sub(w,u);den=cross(v,d)
        if not den:
            continue
        t=cross(sub(u,a),d)/den
        k=cross(sub(u,a),v)/den
        if 0<t<1 and 0<=k<=1:
            out.append((t,add(a,mul(v,t))))
    return out
# Turn exact points into short radial segments. Every s in this band
# has the same marked observer B, equal side I/E placements, same labels,
# and strict opposite prediction signs.
e=F(1,1000)
def lo(v):return mul(v,1-e)
def hi(v):return mul(v,1+e)
pband=[B,lo(Ai),hi(Ai),lo(Ae),hi(Ae),(F(0),F(3)),(F(-3),F(0)),(F(0),F(-3)),(F(3),F(-3)),lo(Ci),hi(Ci),hi(Ce),lo(Ce),P1,T,P2]
def marker(s):
 u,v=mul(Ai,s),mul(Qi,s)
 d=sub(P2,T);w=sub(v,u);den=cross(w,d)
 assert den
 lam=cross(sub(T,u),d)/den
 k=cross(sub(T,u),w)/den
 assert 0<lam<1 and 0<k<1
 return lam,k

def test_same_observer_positive_band():
    global poly
    assert sum(cross(a,b) for a,b in edge_loop(poly))>0
    edges=list(edge_loop(poly))
    for i,(a,b) in enumerate(edges):
        for j,(c,d) in enumerate(edges):
            if i<j and j-i not in [1,len(edges)-1]:
                assert not meets(a,b,c,d),(i,j,a,b,c,d)
    assert dot(Ai,Ai)==dot(Ae,Ae)==1
    assert winding(poly,Qi)==1 and winding(poly,Qe)==0
    assert winding_labels(Ai,B,Ci,Qi)==((0,1,0),(0,1,0))
    assert winding_labels(Ae,B,Ce,Qe)==((0,1,0),(-1,1,0))

    assert mark_hits(Ai,Qi,arc(Ci,B)) == [(F(107,196),(F(577,980),F(-389,980)))]
    assert sum(cross(a,b) for a,b in edge_loop(pband))>0
    eds=list(edge_loop(pband))
    for i,(a,b) in enumerate(eds):
     for j,(c,d) in enumerate(eds):
      if i<j and j-i not in [1,len(eds)-1]:
       assert not meets(a,b,c,d),(i,j,a,b,c,d)
    for q,inside in [(Qi,1),(Qe,0)]:
     assert not any(meets(lo(q),hi(q),a,b) for a,b in eds)
     assert winding(pband,lo(q))==inside
    # Insert the actual unit-scale contacts into pband to test labels.
    p1=[]
    for a,b in eds:
     p1.append(a)
     for m in (Ai,Ae,Ci,Ce):
      if m!=a and m!=b and on_seg(a,b,m):p1.append(m)
    poly=p1
    assert winding_labels(Ai,B,Ci,Qi)==((0,1,0),(0,1,0))
    assert winding_labels(Ae,B,Ce,Qe)==((0,1,0),(-1,1,0))
    assert winding(poly,Qi)==1 and winding(poly,Qe)==0
    # For every s the open segment sAi--sQi meets the fixed notch edge
    # T--P2: the edge parameter k(s) is affine (den cancellation), and
    # marker fraction lambda(s) is affine in 1/s. Endpoint tests suffice.

    marker(1-e)
    marker(1+e)


if __name__ == '__main__':
    test_same_observer_positive_band()
