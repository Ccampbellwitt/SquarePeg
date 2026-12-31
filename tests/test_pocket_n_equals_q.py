"""Exact rational local pocket-bracket countermodel; not globally square-free."""
from fractions import Fraction as F


def test_exact_local_pocket_n_equals_q():
    A=(0,0); X=(500,0); R=(1000,0); T=(2000,0)
    Y=(1000,1000); Z=(0,1000); S=(4000,-2800)
    B=(6000,5000); C=(-3000,5000); D=(-2000,1800)
    E1=(400,0); E2=(100,0)
    E=[A,(1000,-300),(3000,-500),(3000,2000),(-400,2000),
       (-400,500),(500,400),(1400,200),(1400,-100),(500,-100),X]
    ret=[(600,120),(1300,120),(1350,170),(1300,200),(500,350),
         (-350,450),(-450,450),(-450,2050),(3050,2050),(3050,-550),
         (1000,-350),(100,-60),S]
    DX=E+ret
    inner=[E1,(400,-110),(1000,-200),(2000,-200),T,Y,Z,
           (0,1300),(2500,1300),(2500,-350),(1000,-270),
           (400,-115),(150,-43),E2]
    H=[A,S,B,C,D]
    O=[A,X]+ret+[B,C,D]
    eps=F(1,100000)

    def miter(i):
        p,v,q=O[i-1],O[i],O[(i+1)%len(O)]
        a,b=v[0]-p[0],v[1]-p[1]
        c,d=q[0]-v[0],q[1]-v[1]
        L1,L2=a*a+b*b,c*c+d*d
        h=a*d-b*c
        assert h != 0
        return (v[0]+eps*F(L1*c-a*L2,h),
                v[1]+eps*F(-b*L2+d*L1,h))
    M=[miter(i) for i in range(len(O))]
    # Zero-based O indices: A=0, X=1, S=14, B=15, C=16, D=17.
    # Offset of AX has y=500*eps=1/200.
    p1=[S]+M[1:15][::-1]+[(400,F(1,200)),E1]
    p2=[E2,(100,F(1,200)),M[0],M[17],M[16],M[15],B]
    G=DX+p1[1:]+inner[1:]+p2[1:]+[C,D]
    assert len(G)==61

    def det(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def in_box(a,b,p):
        return all(min(a[i],b[i]) <= p[i] <= max(a[i],b[i])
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
    def pair_hits(p,q,cp=True,cq=False):
        return [(i,j) for i,(a,b) in enumerate(edges(p,cp))
                for j,(c,d) in enumerate(edges(q,cq)) if hit(a,b,c,d)]
    def area2(poly):
        return sum(a[0]*b[1]-a[1]*b[0] for a,b in edges(poly))
    def wind(poly,p):
        w=0
        for a,b in edges(poly):
            d=det(a,b,p)
            assert not(d==0 and in_box(a,b,p)), "observer on loop"
            if a[1]<=p[1]<b[1] and d>0: w+=1
            if b[1]<=p[1]<a[1] and d<0: w-=1
        return w
    def vals(poly,ps): return [wind(poly,p) for p in ps]
    assert not self_hits(E) and not self_hits(DX) and not self_hits(O)
    assert not self_hits(inner,False)
    assert not self_hits(p1,False) and not self_hits(p2,False)
    assert not pair_hits(p1,p2,False,False)
    assert pair_hits(O,p1)==[(0,15),(13,0),(14,0)]
    assert pair_hits(O,p2)==[(0,0),(14,5),(15,5)]
    assert vals(O,p1[1:-1])==[1]*len(p1[1:-1])
    assert vals(O,p2[1:-1])==[1]*len(p2[1:-1])
    assert pair_hits(E,inner)==[(10,0),(10,12)]
    assert [area2(p) for p in (E,DX,H,O)]==[
        13970000,-1606000,86400000,70824000]
    assert area2(G)>0 and not self_hits(G)
    assert all(det(a,b,c)>0 for a,b,c in zip(H,H[1:]+H[:1],H[2:]+H[:2]))
    support=[]
    for i,p in enumerate(G):
        ds=[det(a,b,p) for a,b in edges(H)]
        assert min(ds)>=0
        if min(ds)==0: support.append(i)
    assert support==[0,23,58,59,60]  # only A,S,B,C,D
    assert vals(E,[R,T,Y,Z])==[0,1,1,1]
    assert vals(DX,[R,T,Y,Z])==[-1,0,0,0]
    assert wind(inner[6:]+[A],Y)==-1
    assert wind(G,R)==0
    # Exact ray crossings of DX at y=0: x=0,500,1400,3000,3050.
    rx={p[0] for p in DX if p[1]==0}
    for a,b in edges(DX):
        if a[1]*b[1]<0:
            rx.add(F(a[0]*b[1]-b[0]*a[1],b[1]-a[1]))
    assert rx=={0,500,1400,3000,3050}

    def arc(i,j):
        return G[i:j+1] if j>=i else G[i:]+G[:j+1]
    def W(i,j,p): return wind(arc(i,j),p)
    iP,iX,iT,iY,iZ=map(G.index,[A,X,T,Y,Z])
    assert [iP,iX,iT,iY,iZ]==[0,10,43,44,45]
    labels={
        'k':W(iP,iX,T), 'a':W(iY,iP,X), 'b':W(iP,iY,Z),
        'p':W(iP,iX,Y), 'r':W(iZ,iP,Y),
        'alpha':W(iX,iY,A), 'beta':W(iY,iZ,A),
        'u':W(iX,iY,Z), 'v':W(iY,iZ,X), 'nY':W(iZ,iX,Y),
        'qP':W(iY,iZ,R), 'qY':W(iZ,iP,R), 'qZ':W(iP,iY,R)}
    assert labels==dict(k=1,a=-1,b=1,p=1,r=-1,
                        alpha=0,beta=0,u=0,v=0,nY=0,
                        qP=0,qY=-1,qZ=1)
