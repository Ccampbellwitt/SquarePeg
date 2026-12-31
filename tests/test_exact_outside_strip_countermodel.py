"""Exact pointwise certificate; not a square-free Jordan curve."""

import pytest

@pytest.mark.parametrize(("detour","inside_k","inside_lc"), [
    ([],1,0),
    ([(200,1000),(-150,800),(-180,940)],0,0),
    ([(200,1150),(100,1200)],1,1),
    ([(200,1150),(100,1200),(20,1000),(-150,800),(-180,940)],0,1),
])
def test_exact_outside_strip_countermodel(detour, inside_k, inside_lc):
    from fractions import Fraction as F
    P=(0,0); R=(1000,0); S=(6000,0)
    A=(-1000,-3000); B=(5500,5000); C=(-3000,5000); D=(-2500,-500)
    Xi=(500,0); Xo=(1400,0); T=(2000,0); W=(400,0)
    Y=(1000,1000); Z=(0,1000); L=(3000,0); E2=(100,0)
    M=(1000,120)
    N=(1000,F(-1000000,10001)); V=(F(10011000,10001),N[1])
    J=(1000,F(-500000,2501)); Q=(F(2511000,2501),J[1])
    U=(F(99000,101),F(-20000,101))
    E=[P,A,(1000,-300),(3000,-500),L,(3000,2000),
       (-400,2000),(-400,500),(500,400),(1400,200),Xo,
       (1400,N[1]),V,N,(500,N[1]),Xi]
    ret=[(600,120),M,(1300,120),(1350,170),(1300,200),
         (500,350),(-350,450),(-450,450),(-450,2050),
         (3050,2050),(3050,-550),(1000,-350),(-900,-2920),
         (-500,-2700),(5000,-350),S]
    DX=E[1:]+ret
    H=[A,S,B,C,D]
    O=[P,Xi]+[q for q in ret if q!=M]+[B,C,D]
    eps=F(1,100000)
    def miter(i):
        p,v,q=O[i-1],O[i],O[(i+1)%len(O)]
        a,b=v[0]-p[0],v[1]-p[1]; c,d=q[0]-v[0],q[1]-v[1]
        L1,L2=a*a+b*b,c*c+d*d
        delta=a*d-b*c
        assert delta!=0
        return (v[0]+eps*F(L1*c-a*L2,delta),
                v[1]+eps*F(-b*L2+d*L1,delta))
    m=[miter(i) for i in range(len(O))]
    assert O.index(S)==16 and O.index(Xi)==1
    p1=[S]+m[1:17][::-1]+[(400,F(1,200)),W]
    p2=[E2,(100,F(1,200)),m[0],m[-1],m[-2],m[-3],B]
    inner=[W,(400,-110),U,J,Q,(2000,J[1]),T,Y,*detour,Z,(0,1300),
           (2500,1300),(2500,-350),(1000,-270),(400,-115),(150,-43),E2]
    G=E+ret+p1[1:]+inner[1:]+p2[1:]+[C,D]
    j=len(detour)
    assert len(G)==73+j

    def det(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def in_box(a,b,p):
        return all(min(a[i],b[i])<=p[i]<=max(a[i],b[i]) for i in (0,1))
    def hit(a,b,c,d):
        w,x,y,z=det(a,b,c),det(a,b,d),det(c,d,a),det(c,d,b)
        return (w*x<0 and y*z<0) or (w==0 and in_box(a,b,c)) or (
            x==0 and in_box(a,b,d)) or (y==0 and in_box(c,d,a)) or (
            z==0 and in_box(c,d,b))
    def edges(poly,closed=True):
        return [(poly[i],poly[(i+1)%len(poly)])
                for i in range(len(poly)-(not closed))]
    def self_hits(poly,closed=True):
        e=edges(poly,closed)
        return [(i,j) for i,(a,b) in enumerate(e)
                for j,(c,d) in enumerate(e)
                if j>=i+2 and not(closed and i==0 and j==len(e)-1)
                and hit(a,b,c,d)]
    def wind(poly,p):
        w=0
        for a,b in edges(poly):
            d=det(a,b,p)
            assert not(d==0 and in_box(a,b,p))
            if a[1]<=p[1]<b[1] and d>0: w+=1
            if b[1]<=p[1]<a[1] and d<0: w-=1
        return w
    def area2(poly):
        return sum(a[0]*b[1]-a[1]*b[0] for a,b in edges(poly))
    assert not self_hits(E) and not self_hits(DX) and not self_hits(G)
    assert area2(G)>0 and area2(DX)<0
    assert all(det(a,b,c)>0 for a,b,c in zip(H,H[1:]+H[:1],H[2:]+H[:2]))
    support=[]
    for i,p in enumerate(G):
        ds=[det(a,b,p) for a,b in edges(H)]
        assert min(ds)>=0
        if min(ds)==0: support.append(i)
    assert support==[1,31,70+j,71+j,72+j]
    assert [G.index(q) for q in [P,A,L,Xo,Xi,M,S,W,J,Q,T,Y,Z,B]] == [
        0,1,4,10,15,17,31,49,52,53,55,56,57+j,70+j]
    assert [wind(DX,q) for q in [R,T,Y,Z,J,Q,P,W,U]]==[-1,0,0,0,0,0,0,0,0]
    assert wind(G,R)==0

    def arc(a,b):
        i,j=G.index(a),G.index(b)
        return G[i:j+1] if j>=i else G[i:]+G[:j+1]
    def w(a,b,q): return wind(arc(a,b),q)
    for X in (Xi,Xo):
        labels=dict(k=w(P,X,T),a=w(Y,P,X),b=w(P,Y,Z),
            p=w(P,X,Y),r=w(Z,P,Y),alpha=w(X,Y,P),beta=w(Y,Z,P),
            u=w(X,Y,Z),v=w(Y,Z,X),nY=w(Z,X,Y),
            qP=w(Y,Z,R),qY=w(Z,P,R),qZ=w(P,Y,R))
        assert labels==dict(k=1,a=-1,b=1,p=1,r=-1,
            alpha=0,beta=0,u=0,v=0,nY=0,qP=0,qY=-1,qZ=1)
        assert w(P,X,U)==1

    def cap(a,b,o):
        return wind(arc(a,b)+[(o[0],o[1]+1)],o)
    assert cap(P,S,R)==0
    assert cap(P,Xi,W)==1
    assert cap(P,L,T)==1
    assert cap(W,T,R)==1
    assert w(W,T,P)==0
    for v in (M,N):
        assert w(Y,P,v)==-1
        assert w(Y,Z,v)==w(v,Y,Z)==w(Z,v,Y)==0
    assert w(W,T,N)==w(W,T,V)==1
    assert sum(q*q for q in U)==1000000 and U[1]<0
    for v in (Q,V):
        assert (v[0]-S[0])**2+v[1]**2==25000000 and v[1]<0
    assert 1000<V[0]<Q[0]<S[0] and Q[1]<V[1]<0
    assert Y[1]>M[1]>0>N[1]>J[1]
    assert P[0]<W[0]<Xi[0]<R[0]<Xo[0]<T[0]<L[0]<S[0]

    def dist2(a,b,p):
        x,y=a[0]-p[0],a[1]-p[1]
        dx,dy=b[0]-a[0],b[1]-a[1]
        d2=dx*dx+dy*dy
        s=-(x*dx+y*dy)
        if s<=0: return x*x+y*y
        if s>=d2: return (x+dx)**2+(y+dy)**2
        return F((x*dy-y*dx)**2,d2)
    assert all(dist2(a,b,R)>8100 for a,b in edges(G))
    # The two unequal rectangle predictions straddle P with opposite signs.
    QM=(0,M[1]); QN=(0,N[1])
    assert wind(G,QM)==0 and wind(G,QN)==1
    assert wind(DX,QM)==wind(DX,QN)==0
    # Check adjacent overlap as well as nonadjacent intersection.
    for poly in (E,DX,G):
        assert len(set(poly))==len(poly)
        for i,b in enumerate(poly):
            a,c=poly[i-1],poly[(i+1)%len(poly)]
            if det(a,b,c)==0:
                assert sum((a[j]-b[j])*(c[j]-b[j]) for j in (0,1))<0


    # Additional adjacent-edge check for original 73-vertex curve:
    assert len(set(G))==len(G)
    for i,b in enumerate(G):
        a,c=G[i-1],G[(i+1)%len(G)]
        assert a!=b and b!=c
        if det(a,b,c)==0:
            assert in_box(a,c,b)   # collinear edges do not backtrack/overlap

    def verify_thales(rad,V,insert_after,expected_g,expected_q,expected_in):
        def sg(a): return (a>0)-(a<0)
        def f(a,b=0): return (F(a),F(b))
        def add(a,b): return (a[0]+b[0],a[1]+b[1])
        def neg(a): return (-a[0],-a[1])
        def sub(a,b): return add(a,neg(b))
        def mul(a,b):
            return (a[0]*b[0]+rad*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
        def sign(a):
            x,y=a
            if not x: return sg(y)
            if not y: return sg(x)
            if sg(x)==sg(y): return sg(x)
            return sg(x)*sg(x*x-rad*y*y)
        def cmp(a,b): return sign(sub(a,b))
        def cv(p): return (f(p[0]),f(p[1]))
        def same(a,b): return cmp(a[0],b[0])==cmp(a[1],b[1])==0
        def dsign(a,b,c):
            return sign(sub(mul(sub(b[0],a[0]),sub(c[1],a[1])),
                            mul(sub(b[1],a[1]),sub(c[0],a[0]))))
        def onbox(a,b,c):
            return all(cmp(a[i],c[i])*cmp(b[i],c[i])<=0 for i in (0,1))
        def windf(poly,p):
            w=0
            for i,a in enumerate(poly):
                b=poly[(i+1)%len(poly)]
                d=dsign(a,b,p)
                assert d!=0 or not onbox(a,b,p)
                if cmp(a[1],p[1])<=0 and cmp(p[1],b[1])<0 and d>0: w+=1
                if cmp(b[1],p[1])<=0 and cmp(p[1],a[1])<0 and d<0: w-=1
            return w
        GG=list(map(cv,G))
        i=G.index(insert_after)
        assert dsign(GG[i],GG[i+1],V)==0 and onbox(GG[i],GG[i+1],V)
        assert not same(GG[i],V) and not same(GG[i+1],V)
        GG.insert(i+1,V)
        def ind(q): return next(j for j,p in enumerate(GG) if same(p,q))
        def arc(a,b):
            i,j=ind(a),ind(b)
            return GG[i:j+1] if i<=j else GG[i:]+GG[:j+1]
        def w(a,b,p): return windf(arc(a,b),p)
        pp,yy,zz,ww,tt=map(cv,[P,Y,Z,W,T])
        pred=tuple(sub(add(pp[i],yy[i]),V[i]) for i in (0,1))
        assert sign(sub(add(mul(V[0],V[0]),mul(V[1],V[1])),
                        mul(f(1000),add(V[0],V[1]))))==0
        assert (w(yy,pp,V), w(yy,zz,V), w(pp,V,yy),
                w(V,yy,zz), w(V,yy,pp), w(ww,tt,V)) == (
                -1,0,1,0,0,expected_g)
        q=(w(V,yy,pred),w(yy,pp,pred),w(pp,V,pred))
        assert q==expected_q
        assert windf(GG,pred)==expected_in
        assert windf(list(map(cv,DX)),pred)==0
        assert windf(arc(cv(S),cv(B)),pred)==expected_in-1

    verify_thales(889,((F(500),F(20)),(F(120),F(0))),
                  M,0,(0,inside_k-1,1),inside_k)
    verify_thales(56016001000000,((F(500),F(1,20002)),(N[1],F(0))),
                  N,1,(0,inside_lc-1,1),inside_lc)
