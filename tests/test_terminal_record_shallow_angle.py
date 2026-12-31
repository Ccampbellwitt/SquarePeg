"""Exact rational local terminal-record model; not globally square-free."""
from fractions import Fraction as F

def build(N, late=False):
    assert N>=20
    A=(-1500,-24000); P=(0,0); S=(6000,8000)
    B=(-5000,10000); D=(-7000,-14000)
    Xi=(500,0); Xo=(1400,0); R=(1000,0); T=(2000,0)
    Y=(1000,1000); Z=(0,1000); W=(400,0); E2=(100,0)
    e=F(1000*N,N*N+1)
    U=(F(1000*(N*N-1),N*N+1),-2*e)
    P0=(0,-F(1,1000)) if late else P
    E=[P0,(1000,-300),(3000,-500),(3000,2000),
       (-400,2000),(-400,500),(500,400),(1400,200),
       Xo,(1400,-e),(500,-e),Xi]
    ret=[(600,120),(1300,120),(1350,170),(1300,200),(500,350),
         (-350,450),(-450,450),(-450,2050),(3050,2050),
         (3050,-550),(1000,-350),(100,-60),(1200,-500),
         (3500,-800),(4500,2200),S]
    DX=[A]+E+ret
    H=[A,S,B,D]
    O=[A,P,Xi]+ret+[B,D]
    eps=F(1,100000)
    def miter(i):
        p,v,q=O[i-1],O[i],O[(i+1)%len(O)]
        a,b=v[0]-p[0],v[1]-p[1]; c,d=q[0]-v[0],q[1]-v[1]
        L1,L2=a*a+b*b,c*c+d*d
        delta=a*d-b*c
        assert delta!=0
        return (v[0]+eps*F(L1*c-a*L2,delta),
                v[1]+eps*F(-b*L2+d*L1,delta))
    M=[miter(i) for i in range(len(O))]
    assert O.index(S)==18 and O.index(Xi)==2
    p1=[S]+M[2:19][::-1]+[(400,F(1,200)),W]
    p2=[E2,P if late else (100,F(1,200)),M[1],M[0],M[-1],M[-2],B]
    inner=[W,(400,-2*e),U,(1000,-2*e),(2000,-2*e),T,Y,Z,
           (0,1300),(2500,1300),(2500,-350),(1000,-270),
           (400,-115),(150,-43),E2]
    G=DX+p1[1:]+inner[1:]+p2[1:]+[D]
    assert len(G)==69

    def det(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def in_box(a,b,p):
        return all(min(a[i],b[i])<=p[i]<=max(a[i],b[i])
                   for i in (0,1))
    def hit(a,b,c,d):
        w,x,y,z=det(a,b,c),det(a,b,d),det(c,d,a),det(c,d,b)
        return (w*x<0 and y*z<0) or (
            w==0 and in_box(a,b,c)) or (x==0 and in_box(a,b,d)) or (
            y==0 and in_box(c,d,a)) or (z==0 and in_box(c,d,b))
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
    assert not self_hits(G) and not self_hits(DX)
    assert not self_hits(E) and not self_hits(O)
    assert area2(G)>0 and area2(E)>0 and area2(DX)<0
    assert all(det(a,b,c)>0 for a,b,c in zip(H,H[1:]+H[:1],H[2:]+H[:2]))
    support=[]
    for i,p in enumerate(G):
        ds=[det(a,b,p) for a,b in edges(H)]
        assert min(ds)>=0
        if min(ds)==0: support.append(i)
    assert support==[0,28,67,68]
    # Unique farthest point P from S on the terminal tail P->S.
    assert sum((P[i]-S[i])**2 for i in (0,1))==100000000
    record_tail=G[G.index(S):G.index(P)] if late else E[1:]+ret
    for p in record_tail:
        assert sum((p[i]-S[i])**2 for i in (0,1))<100000000
    assert U[0]**2+U[1]**2==1000000 and U[1]<0
    assert [wind(DX,Q) for Q in [R,T,Y,Z,U]]==[-1,0,0,0,0]
    assert wind(G,R)==0
    if late:
        assert wind(DX,P)==0 and G.index(S)<G.index(P)<G.index(B)

    def arc(i,j):
        return G[i:j+1] if j>=i else G[i:]+G[:j+1]
    def w(A,B,Q):
        return wind(arc(G.index(A),G.index(B)),Q)
    for X in [Xi,Xo]:
        labels={
            'k':w(P,X,T), 'a':w(Y,P,X), 'b':w(P,Y,Z),
            'p':w(P,X,Y), 'r':w(Z,P,Y),
            'alpha':w(X,Y,P), 'beta':w(Y,Z,P),
            'u':w(X,Y,Z), 'v':w(Y,Z,X), 'nY':w(Z,X,Y),
            'qP':w(Y,Z,R), 'qY':w(Z,P,R), 'qZ':w(P,Y,R),
            'wU':w(P,X,U)}
        assert labels==dict(k=1,a=-1,b=1,p=1,r=-1,
            alpha=0,beta=0,u=0,v=0,nY=0,
            qP=0,qY=-1,qZ=1,wU=1)
    return G
def test_local_terminal_record_shallow_angle():
    for N in (20,21,100,1000000):
        build(N)
        build(N,late=True)

def test_finite_nested_terminal_record_splice():
    # Finite exact regression for the analytic infinite-splice construction.
    eta=F(1,1000)
    lam=F(1,100000000)
    center=(6000,8000)
    a_ray=(-7500,-32000)
    b_ray=(-11000,2000)
    Astar=(-10000,-100000)
    Bstar=(-100000,100000)
    Dstar=(-100000,-100000)

    def depth_point(ray, depth):
        return tuple(F(x)*depth/(-ray[0]) for x in ray)

    def relative(p):
        return tuple(p[j]-center[j] for j in range(2))

    def scale(p,i):
        return tuple(x*lam**i for x in p)

    def det(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

    def in_box(a,b,p):
        return all(min(a[i],b[i])<=p[i]<=max(a[i],b[i]) for i in (0,1))

    def hit(a,b,c,d):
        w,x,y,z=det(a,b,c),det(a,b,d),det(c,d,a),det(c,d,b)
        return (w*x<0 and y*z<0) or (
            w==0 and in_box(a,b,c)) or (x==0 and in_box(a,b,d)) or (
            y==0 and in_box(c,d,a)) or (z==0 and in_box(c,d,b))

    def wind(poly,p):
        w=0
        for a,b in zip(poly,poly[1:]+poly[:1]):
            d=det(a,b,p)
            assert not(d==0 and in_box(a,b,p))
            if a[1]<=p[1]<b[1] and d>0: w+=1
            if b[1]<=p[1]<a[1] and d<0: w-=1
        return w

    c_modules=[]; d_modules=[]
    Ns=(20,21,100)
    for i,N in enumerate(Ns):
        G=[relative(p) for p in build(N,late=bool(i%2))]
        assert G[28]==(0,0) and G[0]==a_ray and G[67]==b_ray
        c=G[:28]+[depth_point(G[27],eta),depth_point(a_ray,eta/3),(0,0)]
        d=[(0,0),depth_point(b_ray,eta/3),depth_point(G[29],eta)]+G[29:68]
        assert all(-p[0]>=eta/3 for p in c[:-1]+d[1:])
        c_modules.append([scale(p,i) for p in c])
        d_modules.append([scale(p,i) for p in d])
    incoming=[Astar]
    for c in c_modules:
        incoming+=c[:-1]
    incoming.append((0,0))
    outgoing=[]
    for d in reversed(d_modules):
        outgoing+=d[1:]
    outgoing.append(Bstar)
    G=incoming+outgoing+[Dstar]
    assert len(set(G))==len(G)
    edges=list(zip(G,G[1:]+G[:1]))
    for i,(a,b) in enumerate(edges):
        for j in range(i+2,len(edges)):
            if i==0 and j==len(edges)-1:
                continue
            c,d=edges[j]
            if (max(a[0],b[0])<min(c[0],d[0]) or max(c[0],d[0])<min(a[0],b[0])
                or max(a[1],b[1])<min(c[1],d[1]) or max(c[1],d[1])<min(a[1],b[1])):
                continue
            assert not hit(a,b,c,d)
    assert sum(a[0]*b[1]-a[1]*b[0] for a,b in edges)>0

    def w(a,b,p):
        i,j=G.index(a),G.index(b)
        arc=G[i:j+1] if i<=j else G[i:]+G[:j+1]
        return wind(arc,p)

    for i,N in enumerate(Ns):
        def mark(p):
            return scale(relative(p),i)
        P,R,T,Y,Z=map(mark,[(0,0),(1000,0),(2000,0),(1000,1000),(0,1000)])
        Xi,Xo=map(mark,[(500,0),(1400,0)])
        U=mark((F(1000*(N*N-1),N*N+1),-F(2000*N,N*N+1)))
        assert wind(G,R)==0 and wind(incoming,R)==-1
        assert P in G
        r2=sum(x*x for x in P)
        if i%2:
            record=G[G.index((0,0)):G.index(P)]
        else:
            record=G[G.index(P)+1:G.index((0,0))+1]
        assert all(sum(x*x for x in p)<r2 for p in record)
        for X in (Xi,Xo):
            assert [w(P,X,T),w(Y,P,X),w(P,Y,Z),w(P,X,Y),w(Z,P,Y),
                    w(X,Y,P),w(Y,Z,P),w(X,Y,Z),w(Y,Z,X),w(Z,X,Y),
                    w(Y,Z,R),w(Z,P,R),w(P,Y,R),w(P,X,U)] == [
                    1,-1,1,1,-1,0,0,0,0,0,0,-1,1,1]
