"""Exact local C-side wrong-order contact countermodel; no global odd carrier or square exclusion."""

def test_c_side_wrong_order_ghost():
    from fractions import Fraction as F
    P=(0,0); X=(500,0); R=(1000,0); T=(2000,0)
    Y=(1000,1000); Z=(0,1000); S=(4000,-2800); Sx=(3060,0)
    B=(6000,5000); C=(-3000,5000); D=(-2000,1800)
    W=(400,0); E2=(100,0)
    E=[P,(1000,-300),(3000,-500),(3000,2000),(-400,2000),
       (-400,500),(500,400),(1400,200),(1400,-100),(500,-100),X]
    g1=[(600,140),(1300,140),(1350,180),(1300,200),(500,360),
        (-350,460),(-460,460),(-460,2060),(3060,2060),Sx]
    g2=[(3040,0),(3040,2040),(-440,2040),(-440,480),(-350,480),
        (500,380),(1300,215),(1370,195),(1300,100),(1000,100),R]
    g3=[(1380,0),(1390,190),(1390,200),(1300,219),(500,390),
        (-350,490),(-420,490),(-420,2020),(3020,2020),(3020,-520),
        (1000,-320),(100,-50),S]
    ret=g1+g2+g3
    DX=E+ret; H=[P,S,B,C,D]; O=[P,X]+ret+[B,C,D]
    inner=[W,(400,-110),(1000,-200),(2000,-200),T,Y,Z,(0,1300),
           (2500,1300),(2500,-350),(1000,-270),(400,-115),(150,-43),E2]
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
    assert O.index(S)==35
    p1=[S]+m[1:36][::-1]+[(400,F(1,20000)),W]
    p2=[E2,(100,F(1,20000)),m[0],m[-1],m[-2],m[-3],B]
    G=DX+p1[1:]+inner[1:]+p2[1:]+[C,D]
    assert len(G)==103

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
    assert support==[0,44,100,101,102]
    assert [G.index(q) for q in [P,X,Sx,R,S,W,T,Y,Z,B]] == [
        0,10,20,31,44,81,85,86,87,100]
    def arc(a,b):
        i,j=G.index(a),G.index(b)
        return G[i:j+1] if i<=j else G[i:]+G[:j+1]
    def w(a,b,q): return wind(arc(a,b),q)
    assert dict(k=w(P,R,T),a=w(Y,P,R),b=w(P,Y,Z),
        p=w(P,R,Y),r=w(Z,P,Y),alpha=w(R,Y,P),beta=w(Y,Z,P),
        u=w(R,Y,Z),v=w(Y,Z,R),nY=w(Z,R,Y)) == dict(
        k=1,a=-1,b=1,p=1,r=-1,alpha=0,beta=0,u=0,v=0,nY=0)
    assert w(R,P,Sx)==1 and w(W,T,P)==0
    virt=[P,S]+g3[:-1][::-1]+[R]
    assert wind(virt,Sx)==0
    assert wind(arc(P,R)+[(400,1)],W)==1

    rn=(999,0); yn=(999,1000)
    prefix=E+[rn]
    tail=[rn]+arc(X,Y)+[yn]
    yp=[yn]+arc(Z,P)
    py=arc(P,Y)+[yn]
    comp=[P,S]+g3[:-1][::-1]+[R]+g2[:-1][::-1]+[Sx,(999,1)]
    assert wind(DX,rn)==-1 and wind(G,rn)==0
    assert dict(k=wind(prefix,T),wSx=wind(prefix,Sx),p=wind(prefix,yn),
        zpre=wind(prefix,Z),z=wind(tail,Z),alpha=wind(tail,P),
        a=wind(yp,rn),w=wind([yn,Z],rn),b=wind(py,Z),r=w(Z,P,yn),
        capFW=wind(prefix+[(400,1)],W),compCap=wind(comp,rn))==dict(
        k=1,wSx=0,p=1,zpre=1,z=0,alpha=0,a=-1,w=0,b=1,r=-1,
        capFW=1,compCap=1)

    # Verify the entire open X-to-R segment has no boundary intersection.
    assert [i for i,(a,b) in enumerate(edges(DX)) if hit(a,b,X,R)] == [9,10,30,31]


if __name__ == "__main__":
    test_c_side_wrong_order_ghost()
    print("C-side wrong-order contact exact test passed")
