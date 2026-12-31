# Actual nonzero-label right-triangle family with disconnected fourth-contact locus

Stronger geometric example extending an earlier restricted polygon and abstract degree example. This is a selected compact arc family on one Jordan polygon, with genuine nonzero true winding labels and adjacent support-free cells. It is not an inherited odd all-gap continuation, complete unrestricted configuration component, or square-free curve.

All coordinates scaled by 1000. The 64-vertex polygon is specified by this rational construction:
```python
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
```
Use the exact det,in_box,hit,edges,self_hits,wind,area2 routines from [rational vertical polygon certificate](exact-outside-strip-countermodel.md) (they apply unchanged). The verifier:
```python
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
```
Independent exact homogeneous BigInt rational tests passed: 64 vertices, all positive convex hull determinants, exact support indices stated, no adjacent or nonadjacent overlaps, and the x=0 intersection test. The selected Y midpoint winds positively in E. The additional exact tests wind(G;(0,1500))=0, wind(G;(0,2000))=1, wind(G;(0,2500))=0 pass.

## Full selected family and its true winding vector

Fix P. Restrict V to the actual horizontal C-cell segment V=(x,0), 1000<=x<=3000, on edge (3500,0)->(1000,0). Restrict Y to the actual D-cell top segment Y=(y,1000+y/2), 1000<=y<=3000, on edge (3000,2500)->(1000,1500). The exact right-angle equation at V is
    (P-V) dot (Y-V) = -x(y-x) = 0,
so y=x. Consequently the ENTIRE locus under these segment restrictions is one compact connected interval of positive, distinct, actual right triangles. Its orientation geometry and actual parameter order P,V,Y both positive. The actual curve has adjacent support-free cells (P,S) and (S,B); V,Y strictly in these respective cells. Closed actual P->V plus VP has same winding about Y as full E closed by XP, since omitted straight V->X->P equals the closing chord VP. The Y segment avoids E boundary (polygon simple and chord XP horizontal), and midpoint winds 1, hence all Y wind 1. Thus true n_Y=b=1. P support gives n_P=0, positive-order chord identity gives n_V=a=-1. Both actual V,Y intrinsically wide with SAME nonzero label vector (0,-1,1) everywhere on this connected selected family.

Prediction Q=P+Y-V=(0,1000+x/2). The exact line-edge checks show Q actual iff its height 1600 or 2400, i.e. x=1200 or 2800. Both are interior parameter points of the selected interval. Aspect difference x-(1000+x/2)=x/2-1000 has strict opposite signs at them, and vanishes only at x=2000 where Q=(0,2000) is strictly interior, not actual boundary. The scalar crossing of the actual curve along the prediction segment has genuine opposite side signs (exterior-interior-exterior by the exact winding tests); at high contact the two incident boundary edges cross x=0 from positive to negative, at low contact negative to positive. Therefore each contact is a transverse crossing in the topological signed scalar sense (no tangency or cancellation at a vertex). Four distinct actual vertices at both rectangle contacts, no square in this selected family. Its contact locus consists of two isolated points, so cannot connect the opposite aspect signs even though the ambient selected component is connected and both true wide labels remain fixed.

Scope limitation: the segment-restricted connected component is not asserted to be the full unrestricted right-triangle zero component. It does not carry the inherited old paired observer and strip labels, or establish a nonzero global marked degree with all gaps, and the polygon is not square-free. It shows that nonzero true winding labels and a genuine positive connected aspect family with signed actual contacts on both sides still do not, without more continuation structure, give a connected contact locus.
