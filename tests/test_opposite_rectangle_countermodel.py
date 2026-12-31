"""Exact finite polygon and rational base geometry checks (not square-free claims)."""
from fractions import Fraction as F
V=[(0,0),(-600,100),(-201,1),(-199,-1),(-101,1),(-99,-1),(-201,-99),(-199,-101),(-101,-199),(-99,-201),(0,-201),(0,-199),(0,-101),(0,-99),(100,-600)]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def add(a,b): return a[0]+b[0],a[1]+b[1]
def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def cross(a,b,c): return det(sub(b,a),sub(c,a))
def on(a,b,c):
    return cross(a,b,c)==0 and all(min(a[i],b[i])<=c[i]<=max(a[i],b[i]) for i in (0,1))
def hit(a,b,c,d):
    return ((cross(a,b,c)*cross(a,b,d)<0 and cross(c,d,a)*cross(c,d,b)<0)
            or on(a,b,c) or on(a,b,d) or on(c,d,a) or on(c,d,b))
def test_local_rectangle_polygon():
    n=len(V)
    assert sum(det(V[i],V[(i+1)%n]) for i in range(n))==89799
    for i in range(n):
        prev,cur,nex=V[(i-1)%n],V[i],V[(i+1)%n]
        assert not (cross(prev,cur,nex)==0 and dot(sub(prev,cur),sub(nex,cur))>0)
        for j in range(i+1,n):
            if j==i+1 or (i==0 and j==n-1): continue
            assert not hit(V[i],V[(i+1)%n],V[j],V[(j+1)%n])
    assert all(x+6*y<0 and 6*x+y<0 and x+y>-500 for x,y in V[2:-1])
    for w,h in [(1,2),(2,1)]:
        X,Y,Z,P=(-w,0),(-w,-h),(0,-h),(0,0)
        assert add(X,Z)==add(Y,P)
        assert dot(sub(X,Y),sub(Z,Y))==0
        assert -((-1)*h-(-1)*(h-w))-(h+w)==-h
def cmul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def test_rational_common_diagonal():
    P=(F(1),F(0))
    Y=(-F(4,5)*F(9999,10001),F(4,5)*F(200,10001))
    D=sub(P,Y)
    rows=[]
    for sigma in (F(99,100),F(101,100)):
        t=1/(1+sigma*sigma)
        h=sigma*t
        X=add(Y,cmul((t,h),D))
        Z=add(Y,cmul((1-t,-h),D))
        assert add(X,Z)==add(Y,P)
        assert dot(sub(X,Y),sub(Z,Y))==0
        assert dot(sub(Z,Y),sub(Z,Y))==sigma*sigma*dot(sub(X,Y),sub(X,Y))
        assert det(sub(Y,X),sub(Z,X))>0
        assert dot(X,X)<1 and dot(Z,Z)<1
        rows.append((X,Z))
    Xm,Zm=rows[0]
    Xp,Zp=rows[1]
    assert dot(Xm,Xm)>dot(Xp,Xp)>dot(Zp,Zp)>dot(Zm,Zm)>dot(Y,Y)
