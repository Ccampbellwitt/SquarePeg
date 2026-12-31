"""Restricted exact positive wide-label family, not a global degree class."""

def test_actual_contact_disconnect():
    from fractions import Fraction as F
    P=(0,0); X=(1000,0); S=(8000,-4000)
    B=(10000,8000); C=(-4000,8000); D=(-4000,2200)
    W=(800,0); E2=(200,0)
    E=[P,(5000,-1000),(6000,-1000),(6000,5000),
       (-2000,5000),(-2000,1200),(500,500),(3500,700),(3500,0),X]
    ret=[(1100,200),(3300,200),(3400,600),(3300,650),(500,450),
         (-1950,1140),(-2050,1150),(-2050,5050),(6050,5050),
         (6050,-1050),(5000,-1050),(100,-40),S]
    H=[P,S,B,C,D]; DX=E+ret; O=[P,X]+ret+[B,C,D]
    inner=[W,(800,-100),(4000,-500),(4000,3000),(3000,2500),
           (1000,1500),(0,2400),(-1000,2400),(-1000,1600),(0,1600),
           (200,1200),(-1400,1200),(-1500,3500),(5000,4000),
           (5000,-900),(1000,-190),(300,-50),E2]
    eps=F(1,100000)
    def miter(i):
        p,v,q=O[i-1],O[i],O[(i+1)%len(O)]
        a,b=v[0]-p[0],v[1]-p[1]; c,d=q[0]-v[0],q[1]-v[1]
        L1,L2=a*a+b*b,c*c+d*d
        delta=a*d-b*c
        assert delta
        return (v[0]+eps*F(L1*c-a*L2,delta),
                v[1]+eps*F(-b*L2+d*L1,delta))
    m=[miter(i) for i in range(len(O))]
    assert O.index(S)==14
    p1=[S]+m[1:15][::-1]+[(800,F(1,100)),W]
    p2=[E2,(200,F(1,100)),m[0],m[-1],m[-2],m[-3],B]
    G=DX+p1[1:]+inner[1:]+p2[1:]+[C,D]
    assert len(G)==64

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

    assert not self_hits(G) and not self_hits(E) and not self_hits(DX)
    assert len(set(G))==len(G) and area2(G)>0
    for i,b in enumerate(G):
        a,c=G[i-1],G[(i+1)%len(G)]
        assert a!=b and b!=c
        if det(a,b,c)==0: assert in_box(a,c,b)
    assert all(det(a,b,c)>0 for a,b,c in zip(H,H[1:]+H[:1],H[2:]+H[:2]))
    support=[]
    for i,p in enumerate(G):
        ds=[det(a,b,p) for a,b in edges(H)]
        assert min(ds)>=0
        if min(ds)==0: support.append(i)
    assert support==[0,22,61,62,63]
    assert wind(E,(2000,2000))==1
    cross=[]
    for a,b in edges(G):
        assert a[0]!=0 or b[0]!=0
        if a[0]==0: cross.append(a[1])
        elif a[0]*b[0]<0:
            cross.append(F(a[0]*b[1]-b[0]*a[1],a[0]-b[0]))
    assert sorted(v for v in cross if 1500<=v<=2500)==[1600,2400]
    assert [wind(G,(0,y)) for y in (1500,2000,2500)]==[0,1,0]

