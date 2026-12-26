#!/usr/bin/env python3
"""Pass 27 exact cheap checks for repaired polygon designs.

Question: can the pass-23 sign-incoherent polygon be repaired
to satisfy Reading.gap (curve crosses segment P--P*R on both
arcs, phi turn nonzero) while preserving simplicity, NoExtra
endpoint-only contacts, and both predictions interior
(winding odd)?  This script checks exactly those conditions
(rational arithmetic; phi turn by float argument tracking) for
the original polygon and for the best hand design found this
pass (design11: parallel dent walls crossing the segment on
both arcs).  Original: simple, NoExtra clean, winding 1/1,
no segment crossings, phi turn 0 -- gap fails (pass 25).
Design11: NoExtra clean, winding P=1, PR=3 (both interior),
one segment crossing on each arc, phi turn -1 -- but NOT
simple: the two dent-wall strands cross each other and the
westbound corridor strand.  Every design tried this pass
failed simplicity, NoExtra, or prediction interiority; an
independent analysis reached the same pattern (simple +
NoExtra + opposite crossings gives both predictions
exterior; forcing both interior by a north return crosses a
crossing strand).  This is a computation on explicit
polygons, not a proof that no repaired design exists, and
not a Lean proof of polygon data.  Parent-locus enumeration
was not rerun: candidates already fail the cheap checks.
"""
import itertools, math
from fractions import Fraction as F
Aprof=[(-4,-2),(-3,-1),(-1,-2),(0,0),(1,1),(3,2),(F(1,2),3),(-2,5),(-4,5),(-2,4)]
Bprof=[(3,-1),(1,-1),(-1,-2),(-2,0),(0,0),(-1,1),(-3,2),(F(1,2),3),(-2,2),(0,1)]
K=F(591,2); eps=F(56,197); diag=F(7,591)
A=[(1-F(a)/K, eps*F(p)) for p,a in Aprof]
B=[(-eps*F(p), 1-F(h)/K) for p,h in Bprof]
P=(F(1),F(1)); PR=(F(167,197),F(223,197))

def build(c2, c3, c1=None):
    # c2: list of (th,pt,label) replacing C2a,C2b,C2c ; c3 replacing C3a,C3b,C3c
    # c1: optional replacement for C1a..C1e
    verts=[]
    def add(th,pt,label): verts.append((F(th),(F(pt[0]),F(pt[1])),label))
    add(0,(0,0),'d'); add(F(1,100),(diag,-diag),'diag+')
    if c1 is None:
        add(F(2,100),(F(1,2),F(-5,4)),'C1a'); add(F(3,100),(F(51,100),F(-1,2)),'C1c')
        add(F(4,100),(F(99,100),F(43,50)),'C1d'); add(F(45,1000),(F(101,100),F(41,50)),'C1e')
    else:
        for th,pt,lab in c1: add(th,pt,lab)
    for i in range(9): add(F(5,100)+F(i,30),A[i],f'A{i}')
    for th,pt,lab in c2: add(th,pt,lab)
    for i in range(8): add(F(55,100)+F(i,30),B[i],f'B{i}')
    for th,pt,lab in c3: add(th,pt,lab)
    add(F(96,100),(-diag,diag),'diag-')
    segs=[]
    for i in range(len(verts)):
        th0,p0,l0=verts[i]
        th1,p1,l1=verts[i+1] if i+1<len(verts) else (F(1),(F(0),F(0)),'d+1')
        segs.append((th0,th1,p0,p1,l0,l1))
    return verts,segs

def seg_int(p1,p2,p3,p4):
    d1=(p2[0]-p1[0],p2[1]-p1[1]); d2=(p4[0]-p3[0],p4[1]-p3[1])
    den=d1[0]*d2[1]-d1[1]*d2[0]; w=(p3[0]-p1[0],p3[1]-p1[1])
    if den!=0:
        t=(w[0]*d2[1]-w[1]*d2[0])/den; u=(w[0]*d1[1]-w[1]*d1[0])/den
        if 0<=t<=1 and 0<=u<=1: return ('point',(p1[0]+t*d1[0],p1[1]+t*d1[1]),t,u)
        return None
    if w[0]*d1[1]-w[1]*d1[0]!=0: return None
    ax=0 if abs(d1[0])>=abs(d1[1]) else 1
    a1,a2=sorted([p1[ax],p2[ax]]); b1,b2=sorted([p3[ax],p4[ax]])
    if max(a1,b1)<min(a2,b2): return ('overlap',)
    if max(a1,b1)==min(a2,b2): return ('touch',)
    return None

def check(name, verts, segs, verbose=True):
    bad=[]
    for i,j in itertools.combinations(range(len(segs)),2):
        if j==i+1 or (i==0 and j==len(segs)-1): continue
        r=seg_int(segs[i][2],segs[i][3],segs[j][2],segs[j][3])
        if r: bad.append((segs[i][4],segs[i][5],segs[j][4],segs[j][5],r[0]))
    def winding(pt):
        cnt=0
        for th0,th1,p0,p1,l0,l1 in segs:
            if (p0[1]<=pt[1]<p1[1]) or (p1[1]<=pt[1]<p0[1]):
                x=p0[0]+(pt[1]-p0[1])*(p1[0]-p0[0])/(p1[1]-p0[1])
                if x>pt[0]: cnt+=1
        return cnt
    marks={'b':F(15,100),'r':F(25,100),'c':F(55,100)+F(4,30),'s':F(55,100)+F(7,30)}
    # segment P-PR crossings per arc: r-c and c-(r+1)
    cross_rc=[]; cross_cr=[]
    for th0,th1,p0,p1,l0,l1 in segs:
        r=seg_int(p0,p1,P,PR)
        if r and r[0]=='point':
            # parameter of crossing along curve approx th0 + t*(th1-th0), t=r[2]
            th=th0+r[2]*(th1-th0)
            (cross_rc if marks['r']<th<marks['c'] else cross_cr).append((l0,l1,float(th)))
    # phi lift float: sample each segment finely, track arg cross
    def crossf(z):
        a=(z[0]-1,z[1]-1); b=(z[0]-float(PR[0]),z[1]-float(PR[1]))
        return complex(a[0]*b[0]+a[1]*b[1], a[1]*b[0]-a[0]*b[1])
    phi={}; cur=None; prev=None
    samples=[]
    for th0,th1,p0,p1,l0,l1 in segs:
        for k in range(200):
            t=k/200; th=float(th0)+t*float(th1-th0)
            z=(float(p0[0])+t*float(p1[0]-p0[0]), float(p0[1])+t*float(p1[1]-p0[1]))
            samples.append((th,z))
    samples.append((1.0,(0.0,0.0)))
    total=0.0; phis=[]
    for th,z in samples:
        ang=math.atan2(crossf(z).imag,crossf(z).real)/(2*math.pi)
        if prev is None: cur=ang
        else:
            d=ang-prev
            while d>0.5: d-=1
            while d<-0.5: d+=1
            cur+=d
        prev=ang; phis.append((th,cur))
    def phi_at(th):
        return min(phis,key=lambda q:abs(q[0]-th))[1]
    dphi=phi_at(float(marks['r']))-phi_at(float(marks['c']))
    # NoExtra: rotated wing segments vs curve, contacts only at endpoints of wing range
    ne_bad=[]
    wings=[('iA',[((-A[a][1],A[a][0]),(-A[a+1][1],A[a+1][0])) for a in range(3,6)]),
           ('-iB',[((B[a][1],-B[a][0]),(B[a+1][1],-B[a+1][0])) for a in range(4,7)])]
    for wname,wing in wings:
        for p,q in wing:
            for th0,th1,p0,p1,l0,l1 in segs:
                r=seg_int(p,q,p0,p1)
                if r and r[0]=='point':
                    t=r[2]
                    if 0<t<1: ne_bad.append((wname,l0,l1,float(t)))
                elif r: ne_bad.append((wname,l0,l1,r[0]))
    res=dict(simple_bad=bad, windP=winding(P), windPR=winding(PR),
             cross_rc=cross_rc, cross_cr=cross_cr, dphi=dphi, ne_bad=ne_bad)
    if verbose:
        print(name, 'simple_bad',bad)
        print(' windP',res['windP'],'windPR',res['windPR'],'dphi',round(dphi,4))
        print(' cross r-c',cross_rc,'cross c-r+1',cross_cr)
        print(' NoExtra interior contacts',ne_bad)
    return res


if __name__=='__main__':
    c2=[(F(41,100),(F(11,5),F(-13,10)),'C2a'),(F(46,100),(F(11,5),F(11,5)),'C2b'),(F(51,100),(F(-6,5),F(11,5)),'C2c')]
    c3=[(F(82,100),(F(1,2),F(19,20)),'C3a'),(F(86,100),(F(1,10),F(1,2)),'C3b'),(F(90,100),(F(-1,2),F(-1,2)),'C3c')]
    v,s=build(c2,c3); check('original',v,s)
    def mk(pts, th0, th1, pre):
        n=len(pts)
        return [(th0+(th1-th0)*F(i,n-1), pts[i], f'{pre}{chr(97+i)}') for i in range(n)]
    # design11: parallel dent walls crossing P--PR on both arcs
    c2=mk([(F(11,5),F(-13,10)),(F(11,5),F(1,2)),(F(8,5),F(34,25)),(F(4,5),F(19,20)),
           (F(1,2),F(18,25)),(F(1,10),F(18,25)),(F(-3,10),F(9,10)),
           (F(-1),F(9,10)),(F(-1),F(23,20))], F(41,100), F(53,100), 'C2')
    c3=mk([(F(23,25),F(41,50)),(F(17,20),F(3,5)),(F(29,50),F(18,25)),
           (F(11,10),F(27,25)),(F(29,20),F(21,20)),(F(31,20),F(27,10)),
           (F(-135,100),F(27,10)),(F(-135,100),F(-1,5)),(F(-1,2),F(-1,2))],
          F(82,100), F(95,100), 'C3')
    v,s=build(c2,c3); res=check('design11',v,s)
    assert res['simple_bad'], 'design11 expected non-simple'
    assert res['windP']%2==1 and res['windPR']%2==1
    assert res['cross_rc'] and res['cross_cr'] and not res['ne_bad']
    print('design11: gap crossings + interiority + NoExtra OK, simplicity fails as recorded')
