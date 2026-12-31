"""Exact rational countermodels to radial split-refined parity inheritance."""
from fractions import Fraction as F

A=[(-100,0),(-100,50),(200,50),(200,-200),(-20,-200),(-20,-50),(100,0),(-90,0),(-140,-10),(-300,-300),(300,-300),(300,80),(0,100),(-110,65),(-110,0)]
B=[(-100,0),(-100,-200),(100,-200),(100,0),(300,-300),(300,80),(90,10),(50,-150),(-70,-150),(-70,20),(0,100),(-300,80),(-300,-300),(-110,10)]
X,Z,P,Q=(-100,0),(100,0),(0,100),(0,-100)
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def cross(a,b,c): return det(sub(b,a),sub(c,a))
def on(a,b,c):
    return cross(a,b,c)==0 and all(min(a[i],b[i])<=c[i]<=max(a[i],b[i]) for i in (0,1))
def hit(a,b,c,d):
    return (cross(a,b,c)*cross(a,b,d)<0 and cross(c,d,a)*cross(c,d,b)<0
            or on(a,b,c) or on(a,b,d) or on(c,d,a) or on(c,d,b))
def edges(v): return list(zip(v,v[1:]+v[:1]))
def wind(v,q):
    result=0
    for a,b in edges(v):
        assert not on(a,b,q)
        if a[1]<=q[1]<b[1] and cross(a,b,q)>0: result+=1
        if b[1]<=q[1]<a[1] and cross(a,b,q)<0: result-=1
    return result
def check(v,hull,area,expected,q_p):
    assert sum(det(a,b) for a,b in edges(v))==area
    n=len(v)
    for i,(a,b) in enumerate(edges(v)):
        assert a!=b
        assert not (cross(v[(i-1)%n],a,b)==0 and dot(sub(v[(i-1)%n],a),sub(b,a))>0)
        for j,(c,d) in enumerate(edges(v)):
            if j<=i+1 or (i==0 and j==n-1): continue
            assert not hit(a,b,c,d)
    assert v[0]==X and v.count(P)==1 and all(y<P[1] for x,y in v if (x,y)!=P)
    C=v[:v.index(Z)+1]
    assert all(cross(a,b,t)>0 for a,b in edges(hull) for t in C+[Q])
    assert all(cross(a,b,t)>=0 for a,b in edges(hull) for t in v)
    assert all(t in v for t in hull)
    assert wind(v,Q)==0 and wind(C,Q)==q_p and wind(C,P)==0
    assert wind(v[v.index(Z):v.index(P)+1],X)==0
    assert wind(v[v.index(P):]+[X],Z)==0
    rows=[]
    for i,(a,b) in enumerate(zip(C,C[1:])):
        assert a[0]!=0 and b[0]!=0
        if a[0]*b[0]>0: continue
        t=F(-a[0],b[0]-a[0])
        Y=(0,a[1]+t*(b[1]-a[1]))
        s=1 if b[0]>a[0] else -1
        assert Y!=Q and Y[1]<P[1]
        rows.append((Y[1],s,wind(C[:i+1]+[Y],Z),wind([Y]+C[i+1:],X)))
    assert rows==expected
    assert sum(s for y,s,u,v in rows)==1
    assert sum(s for y,s,u,v in rows if (u,v)==(0,0))==1
    assert sum(s for y,s,u,v in rows if y<Q[1])==q_p
    return tuple(sum(s for y,s,u,v in rows if (u,v)==(0,0) and test(y)) for test in (lambda y:y>Q[1],lambda y:y<Q[1]))

def test_exact_refined_radial_prefix_countermodels():
    a=check(A,[(-300,-300),(300,-300),(300,80),(0,100),(-110,65)],270050,
            [(50,1,0,0),(-200,-1,-1,0),(F(-125,3),1,-1,0)],-1)
    b=check(B,[(-300,-300),(300,-300),(300,80),(0,100),(-300,80)],217900,
            [(-200,1,0,0)],1)
    assert a==(1,0) and b==(0,1)

def arch_arc(p,width):
    h=(-150,-75,-10,10,30,50,70)
    C=[X,(0,h[p[0]])]
    ids=[1]
    for i,w in enumerate(width):
        x=w if i%2==0 else -w
        C.extend([(x,h[p[i]]),(x,h[p[i+1]]),(0,h[p[i+1]])])
        ids.append(len(C)-1)
    C.append(Z)
    return C,ids

def test_same_signed_q_two_complete_arc_prefixes():
    specs=[
        ((2,1,0,4,5,6,3),(50,50,200,50,50,200),[(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0)],0),
        ((2,4,0,6,5,1,3),(200,300,300,50,250,200),[(0,0),(1,0),(1,-1),(2,-1),(2,-1),(1,-1),(1,0)],1),
    ]
    for p,w,expected,inner in specs:
        C,ids=arch_arc(p,w)
        for i,(a,b) in enumerate(zip(C,C[1:])):
            assert a!=b and not on(a,b,Q)
            if i>0:
                assert not (cross(C[i-1],a,b)==0 and dot(sub(C[i-1],a),sub(b,a))>0)
            for j in range(i+2,len(C)-1):
                assert not hit(a,b,C[j],C[j+1])
        assert max(y for x,y in C)<100
        assert wind(C,Q)==1
        assert [(wind(C[:j+1],Z),wind(C[j:],X)) for j in ids]==expected
        assert sum((1 if i%2==0 else -1) for i,j in enumerate(ids) if C[j][1]>Q[1] and expected[i]==(0,0))==inner
        assert sum((1 if i%2==0 else -1) for i,j in enumerate(ids) if C[j][1]>Q[1])==0

def test_signed_prefix_not_binary_21_hits():
    p=(6,14,19,1,11,9,3,17,16,4,8,12,0,20,13,7,5,15,18,2,10)
    h=lambda i:-265+10*i
    x0=(-5,h(p[0]))
    z0=(5,h(p[-1]))
    C=[x0,(0,h(p[0]))]
    ids=[1]
    for i in range(len(p)-1):
        w=20*(abs(p[i+1]-p[i])+1)
        x=w if i%2==0 else -w
        C.extend([(x,h(p[i])),(x,h(p[i+1])),(0,h(p[i+1]))])
        ids.append(len(C)-1)
    C.append(z0)
    for i,(a,b) in enumerate(zip(C,C[1:])):
        assert a!=b and not on(a,b,Q)
        if i>0:
            assert not (cross(C[i-1],a,b)==0 and dot(sub(C[i-1],a),sub(b,a))>0)
        for j in range(i+2,len(C)-1):
            assert not hit(a,b,C[j],C[j+1])
    expected=[(0,0),(1,0),(1,0),(0,0),(0,1),(-1,1),(-1,0),(0,0),(0,0),(-1,0),(-1,1),(0,1),(0,0),(1,0),(1,0),(0,0),(0,-1),(1,-1),(1,-1),(0,-1),(0,0)]
    assert [(wind(C[:j+1],z0),wind(C[j:],x0)) for j in ids]==expected
    rows=[(p[i],1 if i%2==0 else -1) for i in range(len(p)) if expected[i]==(0,0)]
    assert rows==[(6,1),(1,-1),(17,-1),(16,1),(0,1),(7,-1),(10,1)]
    assert sum(s for r,s in rows)==1
    assert sum(s for r,s in rows if r>=17)==-1
    assert sum(s for r,s in rows if r<17)==2
    assert sum(1 if i%2==0 else -1 for i,r in enumerate(p) if r>=17)==0
