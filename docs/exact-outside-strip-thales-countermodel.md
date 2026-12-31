# Exact Thales-quarter addendum to outside-strip vertical countermodel

Use [the 73-vertex rational polygon certificate](exact-outside-strip-countermodel.md), unchanged. It also realizes the later full nonzero-label Thales quarters on the same actual diagonal PY, with opposite signs at their unequal rectangle predictions.

For the circle of diameter PY, the equation is x^2+y^2=1000(x+y). The original polygon contains the horizontal C-cell edge M=(1000,120) to (1300,120), and the C-cell edge N=(1000,-1000000/10001) to (500,-1000000/10001). Choose exact intersections
```
K=(500+20 sqrt(889),120)
Lc=(500+sqrt(56016001000000)/20002,-1000000/10001)
```
The first is strictly on upper quarter R->Y, x approximately 1096.322. The second is strictly on lower quarter R->P, x approximately 874.182. Thus actual edge incidences are strict, not rounded approximations. Predictions Q_K=P+Y-K, Q_Lc=P+Y-Lc.

Following pure Python extends the prior certificate after its definitions of G, DX, P,Y,Z,W,T,M,N and Fraction F. It uses pairs of rational coefficients a+b sqrt(rad); the sign is exact by comparing a^2 and rad*b^2 when a,b have opposite signs. No floating point needed.

```python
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

verify_thales(889,((F(500),F(20)),(F(120),F(0))),
              M,0,(0,0,1),1)
verify_thales(56016001000000,((F(500),F(1,20002)),(N[1],F(0))),
              N,1,(0,-1,1),0)
```

The checks were executed independently using equivalent homogeneous BigInt quadratic-field arithmetic. Original 73-vertex polygon has no duplicate vertices, no zero-length edges, and all seven collinear adjacent triples (indices 4,10,12,13,17,49,53) monotone, so no adjacent-edge overlaps. All earlier exact nonadjacent tests remain. The two Thales markers satisfy a=-1,w=0,p=1,z=0,n_P=0, lower g=1; hence true n=(0,-1,1) in both triangles P,V,Y. Their unequal right-angle aspects are opposite and diagonal PY shared. The K prediction lies interior (wind whole curve=1), q=(0,0,1); Lc prediction exterior (wind=0), q=(0,-1,1)=n. Neither is in the old DX pocket or on the actual curve (exact winding routine excludes segment incidence). All other previous optional marks unchanged and distinct from these circle roots. R retains strictly exterior clearance >0.09 of side.

This is only a pointwise polygonal example; it neither carries the extracted odd degree component nor excludes squares globally. Opposite aspect and predicted side values in separate actual triangles at one base do not themselves give a continuous single marked triangle meeting R or a positive square.
