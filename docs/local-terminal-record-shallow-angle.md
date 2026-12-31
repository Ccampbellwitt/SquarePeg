# Local terminal-record bracket with arbitrarily shallow lower marker

Independent audit countermodel to a **uniform positive lower-angle bound derived solely from local terminal-record and paired-label geometry**. This is not a counterexample to Square Peg, an original odd global degree class, or a same-curve collapsing sequence. The family varies the polygon.

## Construction

Coordinates are in units where the marked right triangle has side 1000. Put
```
A=(-1500,-24000), P=(0,0), S=(6000,8000),
B=(-5000,10000), D=(-7000,-14000),
Xi=(500,0), Xo=(1400,0), R=(1000,0), T=(2000,0),
Y=(1000,1000), Z=(0,1000), W=(400,0), E2=(100,0).
```
For rational or real \(0<h\le1/20\), put
\[
 e=1000h/(1+h^2),\quad U=(1000(1-h^2)/(1+h^2),-2e).
\]
Thus \(U\) lies on the lower radius-1000 circle centered P, with angle from PR tending to zero as h tends to zero. The actual C arc starts at A, traverses P, then the prefix E ending at Xi, then ret ending at S. Xo occurs in E. The C-pocket closed by SA is DX. The actual D arc is constructed using fixed closure paths through the complementary polygon O, and an inner path starting W and ending E2. The following standard-library Python gives the full rational construction and exact verifier for every positive integer N>=20, h=1/N. It also specifies the continuous real-parameter family, with rational miter paths independent of h.

```python
from fractions import Fraction as F

def build(N):
    assert N>=20
    A=(-1500,-24000); P=(0,0); S=(6000,8000)
    B=(-5000,10000); D=(-7000,-14000)
    Xi=(500,0); Xo=(1400,0); R=(1000,0); T=(2000,0)
    Y=(1000,1000); Z=(0,1000); W=(400,0); E2=(100,0)
    e=F(1000*N,N*N+1)
    U=(F(1000*(N*N-1),N*N+1),-2*e)
    E=[P,(1000,-300),(3000,-500),(3000,2000),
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
    p2=[E2,(100,F(1,200)),M[1],M[0],M[-1],M[-2],B]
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
    for p in E[1:]+ret:
        assert sum((p[i]-S[i])**2 for i in (0,1))<100000000
    assert U[0]**2+U[1]**2==1000000 and U[1]<0
    assert [wind(DX,Q) for Q in [R,T,Y,Z,U]]==[-1,0,0,0,0]
    assert wind(G,R)==0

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
for N in (20,100,1000000):
    build(N)
```

See [Euclid's independent full continuum audit](local-terminal-shallow-angle-audit.md). The exact rational checks were independently executed in homogeneous BigInt coordinates for the three indicated N (the Python executor was unavailable). A second independent review by Euclid also checked N=21, adjacent-edge overlaps, and 69 distinct vertices. For the entire interval 0<e≤50 the reviewer removed the two redundant collinear points U and (1000,−2e), then used fixed x and affine y(e) coordinates: exact pairwise orientation-polynomial roots and y-order critical rational roots plus intercritical midpoints gave G 4470, E 132, DX 812 and O 420 tests with no bad intersections/overlaps. This independently supports the continuum geometric argument below; the finite Python regression reproduces the displayed instances. They give no nonadjacent intersections, the stated four support vertices, unique radial record P, identical full old labels for both Xi and Xo, and winding zero of the entire curve about R. B-D and D-A are hull edges; the maximal protected open cells C=(A,S), Dcell=(S,B) have the claimed adjacent endpoints.

## Continuum validity and marker labels

These conclusions persist for every 0<h<=1/20, not merely the three verified numerical samples. To see this, use the sample h=1/20. The only variable E edges are its notch bottom and the two vertical sides below Xo and above Xi. They lie in [500,1400] x [-50,0]. The actual fixed return edges and O avoid this rectangle except at Xi (or the P--Xi chord endpoint). Shrinking e expands E into that notch, without changing its outer boundary or intersecting another C edge. All moving notch vertices satisfy the strict record disk inequality 12000 x+16000 y>x^2+y^2. All other C-tail vertices were checked exactly at the sample and do not move. By strict convexity of the record disk, P is its unique farthest terminal-tail point throughout the family.

The fixed closure paths p1 and p2 run in O except their named endpoints, on the interior side of its boundary; O is independent of e. This can also be checked by the displayed segment and winding routines. The disk E, on the other side of the P--Xi chord, stays outside O. The only changing inner path portion runs vertically from W to (400,-2e), then horizontally to (2000,-2e) through U, then vertically to T. On x in [400,2000] the lower exterior E boundary has y<=-120, whereas -100 < -2e < 0; the horizontal segment is strictly below the notch at y=-e. It is inside E. It misses the fixed later return: where that return has x in [400,2000] and is below the ray, its y is <=-115; its upper pieces and the x=2500 vertical are remote. The rest of the inner path was inside E at the sample and remains there as E expands. The positive curve remains simple and inside H. Orientation and all genuine fixed integer labels are constant along this continuous family; chord-observer incidences remain excluded (U stays strictly off ray and actual arc incidences are excluded by simplicity). The same argument applies to R, which stays off the curve and in DX.

The segment Xi-to-R, except its initial endpoint, lies inside the old exterior pocket: it encounters no actual C edge and R is strictly inside DX. Use virtual path alpha = actual P-to-Xi followed by this segment. It avoids the actual D observers. Its closed winding about U equals w(P,Xi,U)=1; the chord correction is collinear and U is off-ray. The same exact winding holds for Xo, as checked above. For W on the open P--Xi chord, the open sweep of E about W is +pi: move the observer slightly below W inside positive simple E; the total closed winding is 1, and its closing Xi-to-P chord's limit sweep is +pi. The added Xi-to-R ray part has zero sweep about W. Thus the virtual F(W)=pi=(2k-1)pi, while F(T)=2pi k=2pi, by the closed winding about T and the two endpoints on the same side of T. The actual W-to-T subarc contains U. It realizes the exact lower-half marker at the same paired configuration, with virtual m_U and both actual old cut windings equal to k=1. The true triangle prediction R is nonactual exterior.

Hence even at an actual early radial-record support of the terminal C hull, simultaneous protected paired markers and exact virtual labels allow \(\theta=2\arctan h\to0\) while the triangle size stays 1000 and both actual bracket markers remain distinct away from R. This excludes a universal local geometric lower bound independent of the curve. It does not refute a bound depending on an individual Jordan curve, a restriction from the original odd global continuation, or a proof using both terminal arms together. No unrestricted theorem or Lean verification claimed.
