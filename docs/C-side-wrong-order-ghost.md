# Exact C-side wrong-order contact (ghost) with predicted approach

Independent adversarial certificate for the C-side chronology wall in the actual-contact D-side parity transfer. It is a local finite polygon, not an odd global row or a square-free Jordan curve.

Set P=A=(0,0), S=(4000,-2800), R=(1000,0), T=(2000,0), S'=(3060,0), Y=(1000,1000), Z=(0,1000), W=(400,0). P<R<T<S' physically. The actual C arc visits S' BEFORE R, not after. The geometry is built by a positive E prefix around the D observers, a thin clockwise lobe X->S'->R outside E, then a closer tail R->S. Use positive affine scaling in y (e.g. by 2) at the end to make the rectangle aspect strictly unequal; all ray incidences, closed winding labels, angles that are collinear half/even levels, and support assignments are preserved.

Exact rational construction:
```python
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
```
Use exact det,in_box,hit,edges,self_hits,wind from polygon certificate a80132b3bf8a7e8c8168d0be6e943558bf40f8e0. The checks:
```python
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
```
Independent exact homogeneous BigInt rational checks passed all entries: 103-vertex simple curve, no adjacent overlap, five actual support vertices, R and S' both in open C cell, T/W/Y/Z in open D cell. Curve positive by outer hull edges. S' before R with genuine ghost G=wind(R->P+PR;S')=1. Virtual prefix P->S mouth + reverse R-tail avoids S' and has winding 0 about S', i.e. even sweep F(S')=0; actual prefix passes S', so not genuine there.

## Approach through predicted interior rows

Take Rn=(999,0), Yn=(999,1000), with Yn actual on open YZ edge and Rn in int DX. Use prefix actual P->X then straight X->Rn inside DX; suffix virtual Rn->X then actual X->S->Y->Yn. These paths avoid relevant observers in D and S',P. The virtual S' observer is avoided because actual P->X precedes S' and X->Rn is left of S'. Compensated path is P->S mouth followed by reverse C-tail S->S' (through actual R, missing Rn). Close through Rn+(0,1), a +pi return sweep. Exact checks:
```python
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
```
All checks passed with exact BigInt determinants. The capFW=1 gives F(W)=pi; compCap=1 gives compensated open sweep Phi~=pi, since the corresponding upper closing return sweep is +pi. h=0 unchanged. P fixed supports, actual S' in C before the limiting actual R, virtual F(S')=0, strict ray S'>T>Rn, Z and Yn genuine D.

These statements persist for all Rn=(x,0), Yn=(x,1000), 999<=x<1000. The open X-to-R ray segment meets no DX boundary and is in the pocket, so prefix/suffix disk paths vary continuously; Rn stays nonactual exterior; Yn on actual YZ subedge. All indicated observer and chord clearances persist, hence all exact integer windings constant and half/even sweeps likewise. The compensated path has no actual observer collision at Rn until x=1000; its open sweep fixed by endpoints collinear and continuous, thus pi. At actual R the raw compensated path hits R because S' lies before it. Its limiting value is nevertheless pi, and independent virtual prefix F(S')=0 at R is well-defined by disk homotopy and the alternative path checked above. This is precisely the C-side wrong-order/contact wall; it is not secretly a valid actual-prefix F(S') condition. The actual complementary loop label G=1 supplies the ghost condition.

Apply positive linear map (x,y)->(x,2y) to the complete polygon and marks (or (x,y/2) for the opposite aspect sign). Then predicted and contact legs remain positive perpendicular but unequal on the entire approach, all genuine winding labels and collinear angular half/even levels unchanged. These are exact pointwise and small continuous approach realizations of the ghost wall, not actual odd support-strip degree, not global square exclusion, and not an unrestricted counterexample. They verify that chronology cannot be recovered simply from physical ray order, virtual labels, or the compensated sweep at positive size.
