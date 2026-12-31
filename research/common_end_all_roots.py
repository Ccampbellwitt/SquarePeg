"""Reconstructed interval enumeration of log spiral triangles, pitch -30, phi=3609/2000.
Research replay; finite interval checks plus separate analytic tail proof, not Lean.
Run: python research/common_end_all_roots.py [output.json]
"""
from mpmath import iv, mp
from fractions import Fraction as F
from collections import Counter, defaultdict
import json, time, sys
iv.dps=35; mp.dps=40
pi=iv.pi; phi=iv.mpf(3609)/2000; k=-30
I=iv.mpf; Z=I(0); O=I(1)
def ivf(x): return I(x.numerator)/x.denominator if isinstance(x,F) else I(x)
def box(a,b=None):
    a=ivf(a);b=a if b is None else ivf(b)
    return I([a.a,b.b])
def sg(x): return 1 if x.a>0 else -1 if x.b<0 else 0
def gt(x,y):return x.a>y.b
def lt(x,y):return x.b<y.a
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def sub(a,b):return add(a,neg(b))
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def conj(a):return a[0],-a[1]
def cis(t):return iv.cos(t),iv.sin(t)
def norm(a):return a[0]**2+a[1]**2

def V(t,j):
    r=iv.exp(t);x,y=cis(-30*t+j*phi);return r*x,r*y

def phase(a):
    n=norm(a)
    if n.a<=0: return None
    return mul(a,cis(15*iv.log(n)))

def pos(t,jc,ja):
    C=V(Z,jc);A=V(t,ja);p=mul((O,O),A);B=sub(p,mul((Z,O),C));Q=sub(add(B,C),A)
    return A,B,C,Q,p

def residual(t,jc,ja,jb):
    A,B,C,Q,p=pos(t,jc,ja);v=phase(B)
    if v is None: return None
    co,si=mul(v,cis(-jb*phi));d=mul(p,conj(C))[0]
    return co,si,d

def endpoint(t,*jj):
    u=residual(box(t),*jj)
    return sg(u[1]) if u is not None else 0

def argphase(q):
    return iv.atan2(q[1],q[0])+15*iv.log(norm(q))

def phaseq(q):
    v=argphase(q)
    for n in range(-100,101):
        w=v-2*n*pi
        if gt(w,Z) and lt(w,2*pi):return w
    return None

def signed_radius(m,j):return iv.sqrt(m)*(1 if j==1 else -1)

def classify(t,jc,ja,jb):
    A,B,C,Q,p=pos(t,jc,ja);aa,bb,cc,qq=[norm(v) for v in [A,B,C,Q]]
    if min(aa.a,bb.a,cc.a,qq.a)<=0:return None
    qphase=phaseq(Q)
    if qphase is None:return None
    if gt(qphase,phi): interior=True
    elif lt(qphase,phi): interior=False
    else:return None
    ph=[-15*iv.log(aa)+ja*phi+2*(1-ja)*pi,-15*iv.log(bb)+jb*phi+2*(1-jb)*pi,-15*iv.log(cc)+jc*phi+2*(1-jc)*pi,-15*iv.log(qq)+qphase]
    nn=[aa,bb,cc,qq];jj=[ja,jb,jc,2]
    rr=[signed_radius(n,j) for n,j in zip(nn,jj) if j<2]
    pairs=[(0,1),(0,2),(1,2)]
    if any(not (lt(rr[a],rr[b]) or gt(rr[a],rr[b])) for a,b in pairs):return None
    order=''.join('ABC'[i] for i in sorted(range(3),key=lambda n:float(rr[n].mid)))
    def ref(o,u):
        if gt(nn[u],nn[o]):return ph[u]
        if lt(nn[u],nn[o]):return ph[o]+pi if jj[o]==1 else ph[o]-pi
        return None
    def read(o,u,v,res):
        f,g=ref(o,u),ref(o,v)
        if f is None or g is None:return None
        d=(f-g)*180/pi-res
        for n in range(-200,201):
            if d.a>360*n-180 and d.b<360*n+180:return res+360*n
        return None
    N=tuple(read(*x) for x in [(0,1,2,-90),(1,2,0,-45),(2,0,1,-45)])
    if None in N:return None
    H=None
    if interior:
        H=tuple(read(*x) for x in [(0,1,3,-45),(1,0,3,90),(2,0,3,-90)])
        if None in H:return None
    cls='other'
    if interior and N==(-90,-45,-45) and H==(315,90,270):cls='I'
    if not interior and N==(270,-405,-45):cls='E'
    if interior and N==(270,-45,-45) and H==(-45,-270,-90):cls='R'
    return {'type':cls,'local_order':order,'arms_CAB':[jc,ja,jb],'N':N,'H':H,'interior':interior,'t':[float(t.a),float(t.b)],'radii_ABCQ':[float(iv.sqrt(n).mid) for n in nn]}

def roots(jc,ja,jb):
    jj=(jc,ja,jb); stack=[(F(-10),F(10))];coll=False
    if jc==ja==jb:
        e=F(1,10000);u=residual(box(-e,e),*jj)
        assert u and sg(u[0])==1 and sg(u[2])!=0
        assert endpoint(-e,*jj)*endpoint(e,*jj)==-1
        stack=[(F(-10),-e),(e,F(10))];coll=True
    out=[];cells=0
    while stack:
        a,b=stack.pop();cells+=1;t=box(a,b);u=residual(t,*jj)
        if u:
            co,si,d=u
            if sg(co)==-1 or sg(si)!=0:continue
            if sg(co)==1 and sg(d):
                sa,sb=endpoint(a,*jj),endpoint(b,*jj)
                if sa*sb==1:continue
                if sa*sb==-1:
                    while b-a>F(1,10**12):
                        m=(a+b)/2; sm=endpoint(m,*jj);assert sm!=0
                        if sm==sa:a=m
                        else:assert sm==sb;b=m
                    item=classify(box(a,b),*jj)
                    if item is not None:out.append(item);continue
                    raise ValueError(('classification',jj,a,b))
        if b-a<F(1,10**15):raise ValueError(('unresolved',jj,a,b,u))
        m=(a+b)/2;stack.extend([(a,m),(m,b)])
    return out,cells,coll

def main():
    st=time.time();out=[]; counts=Counter();cells=0
    for jc in [0,1]:
      for ja in [0,1]:
       for jb in [0,1]:
        rr,n,cc=roots(jc,ja,jb);out+=rr; counts[jc,ja]+=len(rr);cells+=n
        print('arms',jc,ja,jb,'roots',len(rr),'cells',n,'collapse excluded',cc,'time',round(time.time()-st,2),flush=True)
    print('all roots',len(out),dict(counts),'cells',cells,flush=True)
    print(Counter((z['type'],z['local_order']) for z in out),flush=True)
    print('selected roots',json.dumps([z for z in out if z['type']!='other'],indent=2))
    assert len(out) == 1760 and cells == 161168
    assert counts == {(0,0):409,(0,1):451,(1,0):443,(1,1):457}
    selected = Counter((z['type'],z['local_order']) for z in out if z['type'] != 'other')
    assert selected == {('I','BCA'):6,('E','ABC'):14,('E','CAB'):11,('R','BAC'):3,('R','CBA'):6}
    if len(sys.argv)>1:
        with open(sys.argv[1],'w') as f:json.dump(out,f,indent=2)
if __name__=='__main__':main()
