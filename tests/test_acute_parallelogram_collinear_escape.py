"""Exact local acute parallelogram angle-wall escape.
No global odd carrier or square exclusion is asserted.
"""

def test_acute_parallelogram_collinear_escape():
    from fractions import Fraction as F
    P=(0,0); X=(500,0); R=(1000,0); T=(2000,0)
    Y=(2500,50); Z=(1500,50); S=(4000,-2800)
    B=(6000,5000); C=(-3000,5000); D=(-2000,1800)
    W=(400,0); E2=(100,0)
    S1=(3000,0); S0=(3050,0)
    E=[P,(1000,-300),(3000,-500),S1,(3000,2000),(-400,2000),
       (-400,500),(500,400),(1400,200),(1400,0),(1400,-100),
       R,(500,-100),X]
    ret=[(600,120),(1300,120),(1350,170),(1300,200),(500,350),
         (-350,450),(-450,450),(-450,2050),(3050,2050),S0,
         (3050,-550),(1000,-350),(100,-60),S]
    DX=E+ret; H=[P,S,B,C,D]
    O=[P,X]+[q for q in ret if q!=S0]+[B,C,D]
    inner=[W,(400,-110),(1000,-200),(2000,-200),T,(2450,-50),(2500,-50),Y,(2500,100),(2400,150),
           (1550,150),(1500,100),Z,(1500,-50),(1450,-50),
           (1450,1300),(2750,1300),(2750,-350),(1000,-270),(400,-115),(150,-43),E2]
    eps=F(1,10000000)
    def miter(i):
        p,v,q=O[i-1],O[i],O[(i+1)%len(O)]
        a,b=v[0]-p[0],v[1]-p[1]; c,d=q[0]-v[0],q[1]-v[1]
        L1,L2=a*a+b*b,c*c+d*d
        delta=a*d-b*c
        assert delta
        return (v[0]+eps*F(L1*c-a*L2,delta),
                v[1]+eps*F(-b*L2+d*L1,delta))
    m=[miter(i) for i in range(len(O))]
    p1=[S]+m[1:1+len(ret)][::-1]+[(400,F(1,20000)),W]
    p2=[E2,(100,F(1,20000)),m[0],m[-1],m[-2],m[-3],B]
    G=DX+p1[1:]+inner[1:]+p2[1:]+[C,D]
    assert len(G)==73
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


    assert not self_hits(G) and not self_hits(DX)
    assert len(set(G))==len(G) and area2(G)>0
    assert all(det(a,b,c)>0 for a,b,c in zip(H,H[1:]+H[:1],H[2:]+H[:2]))
    for i,b in enumerate(G):
        a,c=G[i-1],G[(i+1)%len(G)]
        assert a!=b and b!=c
        if det(a,b,c)==0: assert in_box(a,c,b)
    support=[]
    for i,q in enumerate(G):
        ds=[det(a,b,q) for a,b in edges(H)]
        assert min(ds)>=0
        if min(ds)==0: support.append(i)
    assert support==[0,27,70,71,72]
    assert [G.index(q) for q in [P,S1,R,X,S0,S,W,T,Y,Z,B]] == [
        0,3,11,13,23,27,43,47,50,55,70]
    def arc(a,b):
        i,j=G.index(a),G.index(b)
        return G[i:j+1] if i<=j else G[i:]+G[:j+1]
    def w(a,b,q): return wind(arc(a,b),q)
    assert dict(k=w(P,R,T),a=w(Y,P,R),b=w(P,Y,Z),p=w(P,R,Y),
        r=w(Z,P,Y),alpha=w(R,Y,P),beta=w(Y,Z,P),u=w(R,Y,Z),
        v=w(Y,Z,R),nY=w(Z,R,Y)) == dict(
        k=1,a=-1,b=1,p=1,r=-1,alpha=0,beta=0,u=0,v=0,nY=0)
    assert w(W,T,P)==0
    assert wind(arc(P,R)+[(400,1)],W)==1
    # Both moving vertices travel on actual vertical boundary segments.
    Y0=(2500,0); Z0=(1500,0)
    assert [i for i,(a,b) in enumerate(edges(G)) if det(a,b,Y0)==0 and in_box(a,b,Y0)]==[49]
    assert [i for i,(a,b) in enumerate(edges(G)) if det(a,b,Z0)==0 and in_box(a,b,Z0)]==[55]
    # Sample exact positive acute angle; changing only the subdivision
    # points on these same segments leaves the Jordan curve unchanged.
    iY,iZ=G.index(Y),G.index(Z)
    for e in (F(1),F(1,100),F(1,100000)):
        Y=(2500,e); Z=(1500,e)
        G[iY]=Y; G[iZ]=Z
        assert (Y[0]+P[0],Y[1]+P[1])==(R[0]+Z[0],R[1]+Z[1])
        assert det(P,R,Z)==1000*e
        assert (R[0]-P[0])**2+(R[1]-P[1])**2 < (Z[0]-P[0])**2+(Z[1]-P[1])**2
        assert dict(k=w(P,R,T),a=w(Y,P,R),b=w(P,Y,Z),p=w(P,R,Y),
            r=w(Z,P,Y),alpha=w(R,Y,P),beta=w(Y,Z,P),u=w(R,Y,Z),
            v=w(Y,Z,R),nY=w(Z,R,Y)) == dict(
            k=1,a=-1,b=1,p=1,r=-1,alpha=0,beta=0,u=0,v=0,nY=0)
    assert [P[0],R[0],Z0[0],T[0],Y0[0]]==[0,1000,1500,2000,2500]

if __name__ == "__main__":
    test_acute_parallelogram_collinear_escape()
    print("acute angle-wall exact test passed")
