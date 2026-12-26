#!/usr/bin/env python3
"""Pass 33: double-spiral design / T-joining sheet separation.

Float exploration (not exact arithmetic, not a Lean proof),
validated against the exact pass-29 enumeration: original
polygon 37 pred-interior subpieces, L/Rr components 2/11 not
joined; split-lobe 418-420 subpieces, 4/2 not joined;
original+bulge 39 subpieces, joined component 15.  The float
analyzer below reproduces those numbers.

Design attempt: split-lobe (gap holds, segment crossings one
per arc, predictions interior, T not joined, reversed contact
violating NoExtra) with the wing vertex moved to (0.45,0.35),
which removes the interior contact (left contacts endpoints
only), then a grid of c--s bulge insertions searched for
T-joining.  Every admissible candidate (simple, NoExtra
contacts endpoint-only, predictions interior, one segment
crossing per arc) kept the wall parents in different locus
components.  This is search evidence about this design family
only; the sheet-separation mechanism is formalized in
SquarePeg/SheetSeparation.lean conditional on the winding
hypothesis WingLoopWinding.
"""
import itertools, math
import numpy as np

def make_segs(verts):
    segs=[]
    n=len(verts)
    for i in range(n):
        t0,p0=verts[i]; t1,p1=verts[(i+1)%n]
        if i==n-1: t1=1.0
        segs.append((t0,t1,np.array(p0,float),np.array(p1,float)))
    return segs

def seg_int(p1,p2,p3,p4):
    d1=p2-p1; d2=p4-p3
    den=d1[0]*d2[1]-d1[1]*d2[0]; w=p3-p1
    if abs(den)<1e-12:
        return None
    t=(w[0]*d2[1]-w[1]*d2[0])/den; u=(w[0]*d1[1]-w[1]*d1[0])/den
    if -1e-9<=t<=1+1e-9 and -1e-9<=u<=1+1e-9:
        return p1+t*d1
    return None

def simple(segs):
    n=len(segs); bad=[]
    for i,j in itertools.combinations(range(n),2):
        if abs(i-j)<=1 or {i,j}=={0,n-1}: continue
        if seg_int(segs[i][2],segs[i][3],segs[j][2],segs[j][3]) is not None:
            bad.append((i,j))
    return bad

def winding(segs,pt):
    pt=np.array(pt,float); w=0
    for t0,t1,p0,p1 in segs:
        y0,y1=p0[1]-pt[1],p1[1]-pt[1]
        if (y0>0)==(y1>0): continue
        xc=p0[0]+(p1[0]-p0[0])*(-y0)/(y1-y0)
        if pt[0]<xc: w+= 1 if y1>0 else -1
    return w

def gamma_at(segs,t):
    t=t%1.0
    for t0,t1,p0,p1 in segs:
        if t0-1e-12<=t<=t1+1e-12:
            u=(t-t0)/(t1-t0); return p0+u*(p1-p0)
    raise ValueError(t)

def contacts(segs,lo,hi,fun):
    # t in (lo,hi) with fun(gamma(t)) on curve; fun = rot or rotm
    hits=[]
    for t0,t1,p0,p1 in segs:
        a,b=max(t0,lo),min(t1,hi)
        if a>=b: continue
        qa=fun(p0+(a-t0)/(t1-t0)*(p1-p0)); qb=fun(p0+(b-t0)/(t1-t0)*(p1-p0))
        for s0,s1,q0,q1 in segs:
            r=seg_int(qa,qb,q0,q1)
            if r is not None:
                # parameter along qa-qb
                d=qb-qa
                u=np.dot(r-qa,d)/max(np.dot(d,d),1e-18)
                hits.append(a+u*(b-a))
    # dedupe
    hits=sorted(hits); out=[]
    for h in hits:
        if not out or abs(h-out[-1])>1e-6: out.append(h)
    return out

def seg_crossings(segs,lo,hi,P,PR):
    cnt=0; pts=[]
    for t0,t1,p0,p1 in segs:
        a,b=max(t0,lo),min(t1,hi)
        if a>=b: continue
        qa=p0+(a-t0)/(t1-t0)*(p1-p0); qb=p0+(b-t0)/(t1-t0)*(p1-p0)
        r=seg_int(qa,qb,np.array(P,float),np.array(PR,float))
        if r is not None:
            cnt+=1; pts.append(r)
    return cnt,pts

def pieces(segs,plo=-0.6,phi=0.6):
    # parent equation gamma_y-gamma_p = i(gamma_x-gamma_p), order p<x<y<p+1
    out=[]
    # segment affine: gamma(t)=A+v*t for t in [t0,t1]
    aff=[]
    for t0,t1,p0,p1 in segs:
        v=(p1-p0)/(t1-t0); A=p0-v*t0
        aff.append((A,v,t0,t1))
    for sx in aff:
     for sy in aff:
      for sp in aff:
       for shp in (-1,0,1):
        for relx in (0,1):
         for rely in (0,1):
            shx,shy=shp+relx,shp+rely
            # gamma_x(tx) with tx in [sx.t0+shx, sx.t1+shx], gamma periodic: A_x+v_x*(tx-shx)
            Ax,vx=sx[0]-sx[1]*shx,sx[1]; bx=(sx[2]+shx,sx[3]+shx)
            Ay,vy=sy[0]-sy[1]*shy,sy[1]; by=(sy[2]+shy,sy[3]+shy)
            Ap,vp=sp[0]-sp[1]*shp,sp[1]; bp=(sp[2]+shp,sp[3]+shp)
            if bp[0]<plo-1 or bp[1]>phi+1: pass
            if bx[1]<=bp[0] or by[1]<=bx[0] or by[0]>=bp[1]+1: continue
            if bp[1]<plo or bp[0]>phi: continue
            # eq: Ay+vy*ty-Ap-vp*tp = i(Ax+vx*tx-Ap-vp*tp)
            # i(z)=(-z1,z0)
            # row0: -vx[1]*tx + vy[0]*ty + (-vp[0]-vp[1])*tp = -(Ay[0]-Ap[0]+Ax[1]-Ap[1])
            # row1:  vx[0]*tx + vy[1]*ty + (vp[0]-vp[1])*tp = -(Ay[1]-Ap[1]-Ax[0]+Ap[0])
            M=np.array([[vx[1],vy[0],-vp[0]-vp[1]],[-vx[0],vy[1],vp[0]-vp[1]]])
            rhs=np.array([-(Ay[0]-Ap[0]+Ax[1]-Ap[1]),-(Ay[1]-Ap[1]-Ax[0]+Ap[0])])
            n=np.cross(M[0],M[1])
            if np.linalg.norm(n)<1e-10: continue
            k=int(np.argmax(np.abs(n))); ij=[i for i in range(3) if i!=k]
            det=M[0,ij[0]]*M[1,ij[1]]-M[0,ij[1]]*M[1,ij[0]]
            if abs(det)<1e-12: continue
            t0=np.zeros(3)
            t0[ij[0]]=(rhs[0]*M[1,ij[1]]-rhs[1]*M[0,ij[1]])/det
            t0[ij[1]]=(M[0,ij[0]]*rhs[1]-M[1,ij[0]]*rhs[0])/det
            lo,hi=-1e18,1e18; ok=True
            ineqs=[]
            for i,bnd in enumerate([bx,by,bp]):
                e=np.zeros(3); e[i]=1; ineqs.append((e,bnd[1]))
                e=np.zeros(3); e[i]=-1; ineqs.append((e,-bnd[0]))
            ineqs+=[(np.array([-1.,0,1]),0),(np.array([1.,-1,0]),0),(np.array([0.,1,-1]),1)]
            ineqs+=[(np.array([0.,0,1]),phi),(np.array([0.,0,-1]),-plo)]
            for coeff,lim in ineqs:
                c0=coeff@t0; cn=coeff@n
                if abs(cn)<1e-12:
                    if c0>lim+1e-9: ok=False;break
                elif cn>0: hi=min(hi,(lim-c0)/cn)
                else: lo=max(lo,(lim-c0)/cn)
            if not ok or lo>hi: continue
            e0=t0+lo*n; e1=t0+hi*n
            if np.linalg.norm(e1-e0)<1e-9: continue
            out.append((e0,e1))
    return out

def pred(segs,tr):
    x,y,p=tr
    return gamma_at(segs,x)+gamma_at(segs,y)-gamma_at(segs,p)

def dist_boundary(segs,q):
    best=1e18
    for t0,t1,p0,p1 in segs:
        d=p1-p0; L=np.dot(d,d)
        u=0 if L==0 else max(0,min(1,np.dot(q-p0,d)/L))
        best=min(best,np.linalg.norm(q-(p0+u*d)))
    return best

def valid(segs,tr,iw):
    x,y,p=tr
    if not (p+1e-9<x<y<p+1-1e-9): return False
    q=pred(segs,tr)
    return winding(segs,q)==iw and dist_boundary(segs,q)>1e-7

def analyze(verts,marks,iw,plo=-0.6,phi=0.6,verbose=True):
    # marks dict d,b,r,c,s params; P,PR points
    segs=make_segs(verts)
    bad=simple(segs)
    P=marks['P']; PR=marks['PR']
    wP,wPR=winding(segs,P),winding(segs,PR)
    rot=lambda q: np.array([-q[1],q[0]]); rotm=lambda q: np.array([q[1],-q[0]])
    lc=contacts(segs,marks['b'],marks['r'],rot)
    rc=contacts(segs,marks['c'],marks['s'],rotm)
    cr1,_=seg_crossings(segs,marks['r'],marks['c'],P,PR)
    cr2,_=seg_crossings(segs,marks['c'],marks['r']+1,P,PR)
    if verbose:
        print('simple bad',bad,'wind P,PR',wP,wPR,'left contacts',[round(x,4) for x in lc],
              'right contacts',[round(x,4) for x in rc],'seg crossings r-c,c-r+1',cr1,cr2)
    pcs=pieces(segs,plo,phi)
    # subdivide by pred crossing boundary; keep subpieces midpoint valid
    keep=[]
    for e0,e1 in pcs:
        # pred affine along piece: sample pred at ends via gamma affine? gamma_at is PL in each coord, but on a piece each coord stays in one segment+shift, so pred affine: compute via two interior samples
        def pred_at(u):
            return pred(segs,e0+u*(e1-e0))
        q0=pred_at(0.001); q1=pred_at(0.999)
        # affine approx q(u)=qa+u*qv
        qv=(q1-q0)/0.998; qa=q0-0.001*qv
        cuts=[0.0,1.0]
        for s0,s1,r0,r1 in segs:
            # qa+u qv = r0+v(r1-r0)
            d=r1-r0; den=qv[0]*(-d[1])-qv[1]*(-d[0])
            # solve [qv, -d][u,v]=r0-qa
            det=qv[0]*(-d[1])-qv[1]*(-d[0])
            if abs(det)<1e-12: continue
            rhs=r0-qa
            u=(rhs[0]*(-d[1])-rhs[1]*(-d[0]))/det
            v=(qv[0]*rhs[1]-qv[1]*rhs[0])/det
            if 0<u<1 and 0<=v<=1: cuts.append(u)
        cuts=sorted(cuts)
        for a,b in zip(cuts,cuts[1:]):
            if b-a<1e-9: continue
            mid=e0+(a+b)/2*(e1-e0)
            if valid(segs,mid,iw):
                keep.append((e0+a*(e1-e0),e0+b*(e1-e0)))
    pcs=keep
    if verbose: print('pieces pred-interior(mid)',len(pcs))
    # adjacency via shared endpoints valid, or endpoint on other piece
    parent=list(range(len(pcs)))
    def find(a):
        while parent[a]!=a: parent[a]=parent[parent[a]]; a=parent[a]
        return a
    def union(a,b):
        ra,rb=find(a),find(b)
        if ra!=rb: parent[ra]=rb
    def on_piece(pt,e0,e1):
        d=e1-e0; L=np.dot(d,d)
        if L<1e-18: return np.linalg.norm(pt-e0)<1e-7
        u=np.dot(pt-e0,d)/L
        if u<-1e-7 or u>1+1e-7: return False
        return np.linalg.norm(pt-(e0+u*d))<1e-7
    # bucket endpoints
    from collections import defaultdict
    buckets=defaultdict(list)
    for i,(e0,e1) in enumerate(pcs):
        for e in (e0,e1):
            key=tuple(np.round(e/0.02).astype(int))
            for dx in (-1,0,1):
             for dy in (-1,0,1):
              for dz in (-1,0,1):
                buckets[(key[0]+dx,key[1]+dy,key[2]+dz)].append(i)
    pairs=set()
    for i,(e0,e1) in enumerate(pcs):
        cand=set()
        for e in (e0,e1):
            cand.update(buckets[tuple(np.round(e/0.02).astype(int))])
        for j in cand:
            if j<=i: continue
            pairs.add((i,j))
    for i,j in pairs:
        ei,ej=pcs[i],pcs[j]
        joined=False
        for pt in ei:
            if on_piece(pt,*ej) and valid(segs,pt,iw): joined=True
        for pt in ej:
            if on_piece(pt,*ei) and valid(segs,pt,iw): joined=True
        if joined: union(i,j)
    comps={}
    for i in range(len(pcs)): comps.setdefault(find(i),[]).append(i)
    L=np.array([marks['b'],marks['c'],marks['d']]); Rr=np.array([marks['r'],marks['s'],marks['d']])
    def comps_of(target,half=None):
        out=set()
        for i,(e0,e1) in enumerate(pcs):
            if on_piece(target,e0,e1):
                out.add(find(i))
        return out
    lc2,rc2=comps_of(L),comps_of(Rr)
    joined=bool(lc2&rc2)
    if verbose:
        print('comp sizes largest',sorted((len(v) for v in comps.values()),reverse=True)[:8],
              'L comps',[len(comps[c]) for c in lc2],'Rr comps',[len(comps[c]) for c in rc2],'joined',joined)
    # halves: restrict pieces to p>=d / p<=d by clipping? approximate: piece usable if segment intersects half; adjacency via valid point in half.
    # simpler: BFS over pieces with adjacency points; track reachable piece set from L using adjacency points with p sign constraint, piece traversal allowed if piece has points in half connecting entry to exit (interval of p on piece)
    def half_joined(sign):
        # nodes pieces; start pieces containing L; traverse piece if p-interval intersects half; adjacency if shared valid point in half (p*sign>=-eps) ; goal piece containing Rr reachable with entry... approximate
        from collections import deque
        adj=defaultdict(list)
        for i,j in pairs:
            ei,ej=pcs[i],pcs[j]; pts=[]
            for pt in ei:
                if on_piece(pt,*ej) and valid(segs,pt,iw): pts.append(pt)
            for pt in ej:
                if on_piece(pt,*ei) and valid(segs,pt,iw): pts.append(pt)
            pts=[pt for pt in pts if sign*(pt[2]-marks['d'])>=-1e-9]
            if pts:
                adj[i].append(j); adj[j].append(i)
        starts=[i for i,(e0,e1) in enumerate(pcs) if on_piece(L,e0,e1)]
        goals={i for i,(e0,e1) in enumerate(pcs) if on_piece(Rr,e0,e1)}
        seen=set(starts); dq=deque(starts)
        while dq:
            i=dq.popleft()
            if i in goals: return True
            for j in adj[i]:
                if j not in seen:
                    # piece j must have p range intersecting half
                    e0,e1=pcs[j]
                    if sign*(max(e0[2],e1[2])-marks['d'])>=-1e-9 if sign>0 else sign*(min(e0[2],e1[2])-marks['d'])>=-1e-9:
                        seen.add(j); dq.append(j)
        return bool(seen&goals)
    hj=(half_joined(1),half_joined(-1))
    if verbose: print('half joined p>=d, p<=d (approx)',hj)
    return dict(bad=bad,wP=wP,wPR=wPR,lc=lc,rc=rc,cr=(cr1,cr2),pieces=len(pcs),
                joined=joined,halves=hj,segs=segs,pcs=pcs)

import math
from multiprocessing import Pool
s3=math.sqrt(3)
a=(s3/4,1/4); ia=(-1/4,s3/4); R=(1/2,s3/2); iR=(-s3/2,1/2)
P=(1,1); PR=(R[0]+iR[0],R[1]+iR[1])
marks=dict(d=0,b=.30,r=.50,c=.60,s=.70,P=P,PR=PR)
HEAD=[(0,(0,0)),(.15,ia),(.30,(1,0)),(.40,a),(.50,R)]
ORIGINAL=HEAD+[(.60,(0,1)),(.70,iR),(.80,(-3,3)),(.90,(3,3)),(.95,(3,-.1))]
SPLIT=HEAD+[(.53,(.55,1.15)),(.56,(-.1,1.8)),(.58,(-.85,1.2)),(.60,(0,1)),(.70,iR),
 (.74,(-1.5,.8)),(.78,(-1.5,-.5)),(.82,(-.7,-.35)),(.84,(.6,-.8)),(.86,(1.6,-.35)),
 (.89,(1.6,1.6)),(.92,(.75,1.6)),(.94,(.6,1.1)),(.96,(.9,.55)),(.97,(1.25,.1)),(.98,(1.25,-.45))]
M=(-s3/4-1/40,3/4+s3/40)
BULGE=ORIGINAL[:6]+[(.65,M)]+ORIGINAL[6:]

def cheap_ok(v):
    segs=make_segs(v)
    if simple(segs): return False
    if winding(segs,P)!=1 or winding(segs,PR)!=1: return False
    rot=lambda q: np.array([-q[1],q[0]]); rotm=lambda q: np.array([q[1],-q[0]])
    if len(contacts(segs,.3,.5,rot))!=2: return False
    if len(contacts(segs,.6,.7,rotm))!=2: return False
    cr1,_=seg_crossings(segs,.5,.6,P,PR); cr2,_=seg_crossings(segs,.6,1.5,P,PR)
    return cr1==1 and cr2==1

def trial(args):
    mx,my=args
    v=list(SPLIT); v[3]=(.40,(0.45,0.35))
    v=v[:10]+[(.65,(mx,my))]+v[10:]
    if not cheap_ok(v): return (args,'inadmissible')
    r=analyze(v,marks,1,verbose=False)
    return (args,'joined',r['joined'],'halves',r['halves'],'pieces',r['pieces'])

if __name__=='__main__':
    for name,v,iw in [('original',ORIGINAL,-1),('split-lobe',SPLIT,1),
                      ('original+bulge',BULGE,-1)]:
        print('===',name); analyze(v,marks,iw)
    v=list(SPLIT); v[3]=(.40,(0.45,0.35))
    print('=== split-lobe, wing vertex moved (contact removed)')
    r=analyze(v,marks,1)
    assert not r['joined'] and len(r['lc'])==2 and len(r['rc'])==2
    grid=[(x/10,y/10) for x in range(-14,3,2) for y in range(6,22,2)]
    with Pool(4) as pool:
        results=list(pool.imap_unordered(trial,grid))
    adm=[r for r in results if r[1]=='joined']
    print('bulge grid',len(grid),'admissible analyzed',len(adm),
          'joined',sum(1 for r in adm if r[2]))
    for r in sorted(adm): print(r)
    assert adm and not any(r[2] for r in adm)
