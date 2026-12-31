# Exact outside-strip orthogonal paired bracket with strict clearance

Independent adversarial finite polygon for the pointwise geometry in [the outside-strip vertical bracket](outside-strip-vertical-bracket.md). It realizes all original paired labels, outside P, fixed support S with Phi=-pi, h=0, the same-base opposite-aspect triangles with ALL ZERO true observer labels, and the optional L,Q,V,U markers, while the selected prediction R stays strictly exterior. It is not square-free, not a model of the actual odd global degree carrier, and not evidence against the Square Peg conjecture.

All coordinates scaled by 1000. Define the following standard-library rational certificate.
```python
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
inner=[W,(400,-110),U,J,Q,(2000,J[1]),T,Y,Z,(0,1300),
       (2500,1300),(2500,-350),(1000,-270),(400,-115),(150,-43),E2]
G=E+ret+p1[1:]+inner[1:]+p2[1:]+[C,D]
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
assert not self_hits(E) and not self_hits(DX) and not self_hits(G)
assert area2(G)>0 and area2(DX)<0
assert all(det(a,b,c)>0 for a,b,c in zip(H,H[1:]+H[:1],H[2:]+H[:2]))
support=[]
for i,p in enumerate(G):
    ds=[det(a,b,p) for a,b in edges(H)]
    assert min(ds)>=0
    if min(ds)==0: support.append(i)
assert support==[1,31,70,71,72]
assert [G.index(q) for q in [P,A,L,Xo,Xi,M,S,W,J,Q,T,Y,Z,B]] == [
    0,1,4,10,15,17,31,49,52,53,55,56,57,70]
assert [wind(DX,q) for q in [R,T,Y,Z,J,Q,P,W,U]]==[-1,0,0,0,0,0,0,0,0]
assert wind(G,R)==0
```

## Exact mark checks
```python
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
```

The certificate was executed independently in homogeneous BigInt rational arithmetic, including all nonadjacent segment tests, exact orientation/convexity, labels, circle and distance comparisons. (The Python executor unavailable; the displayed Python is a reproducible equivalent.) In particular the prediction is more than 90 units from every actual edge, i.e. more than 0.09 times the selected square side.

## Interpretation

The only supporting vertices are A,S,B,C,D; the relevant adjacent open cells are Ccell=(A,S), Dcell=(S,B). P=0 lies strictly on outside B->A (after D, before A) and P,R,S are collinear in that order. Xi,Xo,M,N,V,L are all actual Ccell, and W,T,Y,Z,J,Q,U actual Dcell. All original paired conditions and exact integer observer labels hold by the dictionary checks. Xi->R and Xo->R open ray portions are inside the exterior pocket DX: no boundary intersection between Xi and Xo, and R has index -1. Thus the old virtual path actual P->Xi followed by Xi->R is valid, with exact virtual a_R=-1, w_R=0; z_R=0 follows comparing R->Xi->Y+YR with Xi->Y+YXi (correction triangle Xi,R,Y misses Z). The virtual closed wind about U is w(P,Xi,U)=1, likewise Xo, by straight chord correction.

Each cap is the actual open arc closed by two segments through the point one unit directly above its collinear observer. The closing sweep is +pi in all four cases. Hence cap(P,S;R)=0 implies Phi=-pi, cap(P,Xi;W)=1 implies F(W)=pi (adding Xi->R contributes zero), cap(P,L;T)=1 gives the exact L half-level pi, cap(W,T;R)=1 gives the lower-bypass sweep pi. F(T)=2pi from the closed wind(P,Xi;T)=1 with zero chord sweep and collinear Xi->R. Thus k=1, I=W->T, h=0 and all retained sweeps hold exactly.

Both vertical M,Y,Z and N,Y,Z are genuine positive-order right triangles sharing side YZ; their vertical lengths are 880 and 1000+1000000/10001 respectively. Their exact true winding vectors are all zero, simultaneously with a(M)=a(N)=-1, w(M)=w(N)=z(M)=z(N)=0 and g_N=1. J is strictly below N and belongs to inner I. Q,V are actual lower S-centered radius-5000 points, in exact angular order R,V,Q; Q lies on I, V in Ccell before S, g_V=1. U is an actual P-centered lower radius-1000 point of I, distinct from all vertical and S-centered marks and carrying both old winding k and virtual m_U=1. L actual on P->Xi, ray T<L<S. This is a single positive configuration with all optional markers coexisting.

Therefore even the simultaneous vertical-bracket and full virtual-zero refinement (including the optional Q/V and U marks) admits strict exterior clearance at pointwise level. This does not model the original odd fixed-S outside row or its connected continuation, and no global square exclusion or nonzero degree of this isolated configuration is asserted. It rules out deriving a contradiction merely from those simultaneous local conditions.


Additional exact readings: the unequal rectangle-completion points Q_M=(0,120) and Q_N=(0,-1000000/10001) are both nonactual. Q_M has full boundary winding 0 (exterior), Q_N has full boundary winding 1 (interior). Both miss the old pocket. Hence even OPPOSITE predicted signs at unequal aspects can coexist in this one configuration without the unit-aspect prediction R contacting the curve. These are not the original square prediction signs or a spanning degree component.
