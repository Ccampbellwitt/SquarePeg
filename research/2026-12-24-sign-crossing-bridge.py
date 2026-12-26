#!/usr/bin/env python3
"""Pass 24 exact computational verification (rational arithmetic).

Extends the pass-23 polygon enumeration from the parent locus
(prediction interior) to the full equation locus: all
segment-triple pieces with prediction interior (sign +1),
exterior (sign -1), or on the boundary (sign 0), exact
adjacency through equation-locus points, and the connected
component of the left wall parent L in the equation locus.
Question: does a sign-crossing bridge at positive leg exist
in this model, i.e. does L's equation component reach
negative-height pieces, and through what height-zero points
and leg bottleneck?  Leg values are float diagnostics; sign,
adjacency, and component structure are exact rational.
This is a computation on an explicit polygon, not a Lean
proof; the Reading/Sectors/Calibrated bundle is not
constructed here, and the polygon has inscribed squares, so
square exclusion is not realized.
"""
import itertools, math
from fractions import Fraction as F
Aprof=[(-4,-2),(-3,-1),(-1,-2),(0,0),(1,1),(3,2),(F(1,2),3),(-2,5),(-4,5),(-2,4)]
Bprof=[(3,-1),(1,-1),(-1,-2),(-2,0),(0,0),(-1,1),(-3,2),(F(1,2),3),(-2,2),(0,1)]
K=F(591,2); eps=F(56,197); diag=F(7,591)
A=[(1-F(a)/K, eps*F(p)) for p,a in Aprof]
B=[(-eps*F(p), 1-F(h)/K) for p,h in Bprof]
verts=[]
def add(th,pt,label): verts.append((F(th),(F(pt[0]),F(pt[1])),label))
add(0,(0,0),'d'); add(F(1,100),(diag,-diag),'diag+')
add(F(2,100),(F(1,2),F(-5,4)),'C1a')
add(F(3,100),(F(51,100),F(-1,2)),'C1c'); add(F(4,100),(F(99,100),F(43,50)),'C1d')
add(F(45,1000),(F(101,100),F(41,50)),'C1e')
for i in range(9): add(F(5,100)+F(i,30),A[i],f'A{i}')
add(F(41,100),(F(11,5),F(-13,10)),'C2a'); add(F(46,100),(F(11,5),F(11,5)),'C2b')
add(F(51,100),(F(-6,5),F(11,5)),'C2c')
for i in range(8): add(F(55,100)+F(i,30),B[i],f'B{i}')
add(F(82,100),(F(1,2),F(19,20)),'C3a'); add(F(86,100),(F(1,10),F(1,2)),'C3b')
add(F(90,100),(F(-1,2),F(-1,2)),'C3c'); add(F(96,100),(-diag,diag),'diag-')
segs=[]
for i in range(len(verts)):
    th0,p0,l0=verts[i]
    th1,p1,l1=verts[i+1] if i+1<len(verts) else (F(1),(F(0),F(0)),'d+1')
    segs.append((th0,th1,p0,p1,l0,l1))
print('segments',len(segs))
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
bad=0
for i,j in itertools.combinations(range(len(segs)),2):
    if j==i+1 or (i==0 and j==len(segs)-1): continue
    r=seg_int(segs[i][2],segs[i][3],segs[j][2],segs[j][3])
    if r: print('SIMPLE FAIL',segs[i][4],segs[i][5],'x',segs[j][4],segs[j][5],r[0],
                tuple(float(x) for x in r[1]) if r[0]=='point' else ''); bad+=1
for i in range(len(segs)):
    j=(i+1)%len(segs); r=seg_int(segs[i][2],segs[i][3],segs[j][2],segs[j][3])
    if r and r[0]=='overlap': print('adjacent overlap',segs[i][4]); bad+=1
print('simplicity bad',bad)
def winding(pt):
    cnt=0
    for th0,th1,p0,p1,l0,l1 in segs:
        if (p0[1]<=pt[1]<p1[1]) or (p1[1]<=pt[1]<p0[1]):
            x=p0[0]+(pt[1]-p0[1])*(p1[0]-p0[0])/(p1[1]-p0[1])
            if x>pt[0]: cnt+=1
    return cnt
for name,pt in [('P',(F(1),F(1))),('PR',(F(167,197),F(223,197))),
                ('predE',(A[2][0]+B[2][0],A[2][1]+B[2][1])),('far',(F(5),F(5))),
                ('origin-ish',(F(0),F(1,2)))]:
    print(name,'winding',winding(pt))
for name,wing in [('iA',[( (-A[a][1],A[a][0]),(-A[a+1][1],A[a+1][0])) for a in range(3,6)]),
                  ('-iB',[((B[a][1],-B[a][0]),(B[a+1][1],-B[a+1][0])) for a in range(4,7)])]:
    print('-- NoExtra',name)
    for p,q in wing:
        for th0,th1,p0,p1,l0,l1 in segs:
            r=seg_int(p,q,p0,p1)
            if r: print(name,'x',l0,l1,r[0],tuple(float(x) for x in r[1]) if r[0]=='point' else '','t',float(r[2]) if r[0]=='point' else '')

def seg_av(seg,s):
    th0,th1,p0,p1,l0,l1=seg
    v=((p1[0]-p0[0])/(th1-th0),(p1[1]-p0[1])/(th1-th0))
    a=(p0[0]-v[0]*(th0+s),p0[1]-v[1]*(th0+s))
    return a,v,(th0+s,th1+s)
def winding(pt):
    cnt=0
    for th0,th1,p0,p1,l0,l1 in segs:
        if (p0[1]<=pt[1]<p1[1]) or (p1[1]<=pt[1]<p0[1]):
            x=p0[0]+(pt[1]-p0[1])*(p1[0]-p0[0])/(p1[1]-p0[1])
            if x>pt[0]: cnt+=1
    return cnt%2==1
def on_boundary(pt):
    for th0,th1,p0,p1,l0,l1 in segs:
        d=(p1[0]-p0[0],p1[1]-p0[1]); w=(pt[0]-p0[0],pt[1]-p0[1])
        if w[0]*d[1]-w[1]*d[0]==0 and min(p0[0],p1[0])<=pt[0]<=max(p0[0],p1[0]) and min(p0[1],p1[1])<=pt[1]<=max(p0[1],p1[1]):
            return True
    return False

pieces=[]; degenerate=[]
for sx in segs:
 for sy in segs:
  for sp in segs:
   for shp in (-1,0,1):
    for relx in (0,1):
     for rely in (0,1):
        shx,shy=shp+relx,shp+rely
        ax,vx,bx=seg_av(sx,shx); ay,vy,by=seg_av(sy,shy); ap,vp,bp=seg_av(sp,shp)
        if bx[1]<=bp[0] or by[1]<=bx[0] or by[0]>=bp[1]+1: continue
        M=[[vx[1],vy[0],-vp[0]-vp[1]],[-vx[0],vy[1],vp[0]-vp[1]]]
        rhs=[-(ay[0]-ap[0]+ax[1]-ap[1]),-(ay[1]-ap[1]-ax[0]+ap[0])]
        r1,r2=M
        n=(r1[1]*r2[2]-r1[2]*r2[1],r1[2]*r2[0]-r1[0]*r2[2],r1[0]*r2[1]-r1[1]*r2[0])
        if n==(0,0,0):
            degenerate.append((sx[4]+sx[5],sy[4]+sy[5],sp[4]+sp[5],shx,shy,shp))
            continue
        # particular solution: choose free variable k with n[k]!=0, set t[k]=0, solve other two
        k=max(range(3),key=lambda i:abs(n[i]))
        i,j=[i for i in range(3) if i!=k]
        det=M[0][i]*M[1][j]-M[0][j]*M[1][i]
        ti=(rhs[0]*M[1][j]-rhs[1]*M[0][j])/det
        tj=(M[0][i]*rhs[1]-M[1][i]*rhs[0])/det
        t0=[F(0)]*3; t0[i]=ti; t0[j]=tj; t0=tuple(t0)
        lo,hi=None,None; ok=True
        bounds=[bx,by,bp]
        ineqs=[]
        for i in range(3):
            ineqs.append((tuple(1 if q==i else 0 for q in range(3)),bounds[i][1],False))
            ineqs.append((tuple(-1 if q==i else 0 for q in range(3)),-bounds[i][0],False))
        # strict order: tp-tx<0, tx-ty<0, ty-tp<1
        ineqs += [((-1,0,1),F(0),True),((1,-1,0),F(0),True),((0,1,-1),F(1),True)]
        lo,hi,lo_strict,hi_strict=None,None,False,False
        for coeff,lim,strict in ineqs:
            c0=sum(coeff[q]*t0[q] for q in range(3)); cn=sum(coeff[q]*n[q] for q in range(3))
            if cn==0:
                if c0>lim or (strict and c0==lim): ok=False;break
            elif cn>0:
                bound=(lim-c0)/cn
                if hi is None or bound<hi: hi,hi_strict=bound,strict
                elif bound==hi and strict: hi_strict=True
            else:
                bound=(lim-c0)/cn
                if lo is None or bound>lo: lo,lo_strict=bound,strict
                elif bound==lo and strict: lo_strict=True
        if not ok or lo is None or hi is None: continue
        if lo>hi or (lo==hi and (lo_strict or hi_strict)): continue
        def pt(s): return tuple(t0[q]+s*n[q] for q in range(3))
        # pred(s) affine
        def gamma(a,v,theta): return (a[0]+v[0]*theta,a[1]+v[1]*theta)
        def pred(s):
            q=pt(s); gx=gamma(ax,vx,q[0]); gy=gamma(ay,vy,q[1]); gp=gamma(ap,vp,q[2])
            return (gx[0]+gy[0]-gp[0],gx[1]+gy[1]-gp[1])
        p_lo,p_hi=pred(lo),pred(hi)
        # critical s where pred on polygon boundary: pred segment vs polygon segments
        crit={lo,hi}
        d=(p_hi[0]-p_lo[0],p_hi[1]-p_lo[1])
        for th0,th1,q0,q1,l0,l1 in segs:
            e=(q1[0]-q0[0],q1[1]-q0[1]); w=(q0[0]-p_lo[0],q0[1]-p_lo[1])
            den=d[0]*e[1]-d[1]*e[0]
            if den!=0:
                t=(w[0]*e[1]-w[1]*e[0])/den; u=(w[0]*d[1]-w[1]*d[0])/den
                if 0<=t<=1 and 0<=u<=1: crit.add(lo+t*(hi-lo))
            elif w[0]*d[1]-w[1]*d[0]==0:
                # collinear overlap: endpoints of polygon seg projected
                if d==(0,0): continue
                axx=0 if abs(d[0])>=abs(d[1]) else 1
                for qq in (q0,q1):
                    t=(qq[axx]-p_lo[axx])/d[axx]
                    if 0<=t<=1: crit.add(lo+t*(hi-lo))
        crit=sorted(crit)
        # subintervals between crit points, plus crit points themselves if pred interior & strict order
        intervals=[]
        for a,b in zip(crit,crit[1:]):
            if a<b: intervals.append((a,b))
        if lo==hi: intervals=[(lo,hi)]
        for a,b in intervals:
            mid=(a+b)/2 if a<b else a
            q=pt(mid)
            if not (q[2]<q[0]<q[1]<q[2]+1): continue
            pr=pred(mid)
            sgn=0 if on_boundary(pr) else (1 if winding(pr) else -1)
            def leg_at(s):
                qq=pt(s); gx=gamma(ax,vx,qq[0]); gp=gamma(ap,vp,qq[2])
                return math.hypot(float(gx[0]-gp[0]),float(gx[1]-gp[1]))
            # leg norm is convex in s; min at projection or endpoints (float diagnostic)
            cand=[leg_at(a),leg_at(b)]
            if a<b:
                # ternary-free: sample projection via derivative sign bisection on squared leg
                def leg2(s):
                    qq=pt(s); gx=gamma(ax,vx,qq[0]); gp=gamma(ap,vp,qq[2])
                    return float((gx[0]-gp[0])**2+(gx[1]-gp[1])**2)
                lo_s,hi_s=a,b
                for _ in range(60):
                    m1=lo_s+(hi_s-lo_s)/3; m2=hi_s-(hi_s-lo_s)/3
                    if leg2(m1)<leg2(m2): hi_s=m2
                    else: lo_s=m1
                cand.append(math.sqrt(leg2((lo_s+hi_s)/2)))
            pieces.append({'s':(a,b),'ends':(pt(a),pt(b)),'segs':(sx[4]+sx[5],sy[4]+sy[5],sp[4]+sp[5]),
                           'shifts':(shx,shy,shp),'mid':q,'sign':sgn,
                           'leg_min':min(cand),'leg_max':max(leg_at(a),leg_at(b))})
print('exact pieces',len(pieces),'degenerate triples (order-feasible)',len(degenerate))
print('degenerate sample',degenerate[:10])
# adjacency exact with float bbox prefilter
def bbox(c):
    e=c['ends']; return tuple((min(e[0][i],e[1][i]),max(e[0][i],e[1][i])) for i in range(3))
boxes=[bbox(c) for c in pieces]
from collections import defaultdict
buckets=defaultdict(list)
for idx,c in enumerate(pieces):
    key=tuple(int(math.floor(float(v)/0.25)) for v in c['mid'])
    buckets[key].append(idx)
def seg_intersect_3d(c1,c2):
    # solve p+ s d = q + t e exact; return point or None; overlapping collinear handled by endpoint-on-segment
    p,d=c1['ends'][0],tuple(c1['ends'][1][i]-c1['ends'][0][i] for i in range(3))
    q,e=c2['ends'][0],tuple(c2['ends'][1][i]-c2['ends'][0][i] for i in range(3))
    # choose two coordinates with nonzero minor of [d,-e]
    for i,j in [(0,1),(0,2),(1,2)]:
        det=d[i]*(-e[j])-d[j]*(-e[i])
        if det!=0:
            rhs=(q[i]-p[i],q[j]-p[j])
            s=(rhs[0]*(-e[j])-rhs[1]*(-e[i]))/det
            t=(d[i]*rhs[1]-d[j]*rhs[0])/det
            if 0<=s<=1 and 0<=t<=1:
                pt1=tuple(p[k]+s*d[k] for k in range(3))
                pt2=tuple(q[k]+t*e[k] for k in range(3))
                if pt1==pt2: return pt1
            return None
    # parallel: check endpoint on other segment
    def on(pt,c):
        a,b=c['ends']; dd=tuple(b[i]-a[i] for i in range(3)); w=tuple(pt[i]-a[i] for i in range(3))
        # cross w x dd =0 and between
        cross=(w[1]*dd[2]-w[2]*dd[1],w[2]*dd[0]-w[0]*dd[2],w[0]*dd[1]-w[1]*dd[0])
        return cross==(0,0,0) and all(min(a[i],b[i])<=pt[i]<=max(a[i],b[i]) for i in range(3))
    for pt in c1['ends']:
        if on(pt,c2): return pt
    for pt in c2['ends']:
        if on(pt,c1): return pt
    return None
def in_locus_point(pt):
    # strict order; pred interior needs gamma values: reconstruct from theta via polygon lookup
    if not (pt[2]<pt[0]<pt[1]<pt[2]+1): return False
    def gamma_theta(theta):
        # find segment copy
        base=theta-math.floor(theta)
        for th0,th1,p0,p1,l0,l1 in segs:
            if th0<=base<=th1:
                f=(base-th0)/(th1-th0)
                return (p0[0]+f*(p1[0]-p0[0]),p0[1]+f*(p1[1]-p0[1]))
        raise ValueError(theta)
    gx,gy,gp=gamma_theta(pt[0]),gamma_theta(pt[1]),gamma_theta(pt[2])
    # equation check
    if not (gy[0]-gp[0]==-(gx[1]-gp[1]) and gy[1]-gp[1]==gx[0]-gp[0]): return False
    return True
def pred_of_point(pt):
    def gamma_theta(theta):
        base=theta-math.floor(theta)
        for th0,th1,p0,p1,l0,l1 in segs:
            if th0<=base<=th1:
                f=(base-th0)/(th1-th0)
                return (p0[0]+f*(p1[0]-p0[0]),p0[1]+f*(p1[1]-p0[1]))
        raise ValueError(theta)
    gx,gy,gp=gamma_theta(pt[0]),gamma_theta(pt[1]),gamma_theta(pt[2])
    return (gx[0]+gy[0]-gp[0],gx[1]+gy[1]-gp[1]),gx,gp
def sign_of_point(pt):
    pr,_,_=pred_of_point(pt)
    return 0 if on_boundary(pr) else (1 if winding(pr) else -1)
def leg_of_point(pt):
    _,gx,gp=pred_of_point(pt)
    return math.hypot(float(gx[0]-gp[0]),float(gx[1]-gp[1]))
adj=[[] for _ in pieces]; adj_pt={}
for idx,c in enumerate(pieces):
    key=tuple(int(math.floor(float(v)/0.25)) for v in c['mid'])
    cand=set()
    # bucket radius: piece length could exceed .25; use bbox-based candidate via all buckets overlapping bbox expanded
    lo_key=[int(math.floor(float(boxes[idx][i][0])/0.25))-1 for i in range(3)]
    hi_key=[int(math.floor(float(boxes[idx][i][1])/0.25))+1 for i in range(3)]
    for kx in range(lo_key[0],hi_key[0]+1):
     for ky in range(lo_key[1],hi_key[1]+1):
      for kz in range(lo_key[2],hi_key[2]+1):
        cand.update(buckets.get((kx,ky,kz),[]))
    for j in cand:
        if j<=idx: continue
        if any(boxes[idx][i][1]<boxes[j][i][0] or boxes[j][i][1]<boxes[idx][i][0] for i in range(3)): continue
        pt=seg_intersect_3d(c,pieces[j])
        if pt is not None and in_locus_point(pt):
            adj[idx].append(j); adj[j].append(idx); adj_pt[(idx,j)]=pt; adj_pt[(j,idx)]=pt
print('exact adjacency pairs',len(adj_pt)//2)
# All-pairs adjacency audit via sweep on first bbox coordinate;
# merge any pairs bucket candidate generation missed, so the
# adjacency used below is the sweep-verified one.
order=sorted(range(len(pieces)),key=lambda i: boxes[i][0][0])
active=[]; audit_pairs={}
for idx in order:
    active=[j for j in active if boxes[j][0][1]>=boxes[idx][0][0]]
    for j in active:
        if any(boxes[idx][k][1]<boxes[j][k][0] or boxes[j][k][1]<boxes[idx][k][0] for k in (1,2)):
            continue
        pt=seg_intersect_3d(pieces[idx],pieces[j])
        if pt is not None and in_locus_point(pt):
            audit_pairs[(min(idx,j),max(idx,j))]=pt
    active.append(idx)
orig_pairs=set((i,j) for i in range(len(pieces)) for j in adj[i] if i<j)
missed=[p for p in audit_pairs if p not in orig_pairs]
print('adjacency audit: sweep pairs',len(audit_pairs),'bucket pairs',len(orig_pairs),
      'missed',len(missed),'extra',len(orig_pairs-set(audit_pairs)))
for i,j in missed:
    adj[i].append(j); adj[j].append(i)
    adj_pt[(i,j)]=audit_pairs[(i,j)]; adj_pt[(j,i)]=audit_pairs[(i,j)]
L=(F(15,100),F(55,100)+F(4,30),F(0)); R=(F(25,100),F(55,100)+F(7,30),F(0))
def pieces_containing(pt):
    out=[]
    for idx,c in enumerate(pieces):
        a,b=c['ends']; d=tuple(b[i]-a[i] for i in range(3)); w=tuple(pt[i]-a[i] for i in range(3))
        cross=(w[1]*d[2]-w[2]*d[1],w[2]*d[0]-w[0]*d[2],w[0]*d[1]-w[1]*d[0])
        if cross==(0,0,0) and all(min(a[i],b[i])<=pt[i]<=max(a[i],b[i]) for i in range(3)):
            out.append(idx)
    return out
Lc,Rc=pieces_containing(L),pieces_containing(R)
print('L pieces',len(Lc),'R pieces',len(Rc))
def component(starts,half=None):
    seen=set(starts); stack=list(starts)
    while stack:
        i=stack.pop()
        for j in adj[i]:
            if j in seen: continue
            if half is not None:
                pt=adj_pt[(i,j)]
                if half>0 and pt[2]<0: continue
                if half<0 and pt[2]>0: continue
                # piece j has locus points in half: its segment p-range intersects half with interior points near adjacency pt (pt itself in locus and half, and piece contains pt in closure; need points of piece arbitrarily close / pt in piece interior or endpoint with piece extending into half)
                # check existence of point on piece segment in half satisfying strict order/pred: sample segment clipped
                a,b=pieces[j]['ends']
                # parametrize p(s); find s interval in half
                # sample candidate s values: endpoints clipped + midpoint of clipped interval
                # compute s range where p in half
                lo_s,hi_s=F(0),F(1)
                dp=b[2]-a[2]
                if half>0:
                    if dp>0: lo_s=max(lo_s,-a[2]/dp)
                    elif dp<0: hi_s=min(hi_s,-a[2]/dp)
                    elif a[2]<0: continue
                else:
                    if dp>0: hi_s=min(hi_s,-a[2]/dp)
                    elif dp<0: lo_s=max(lo_s,-a[2]/dp)
                    elif a[2]>0: continue
                if lo_s>hi_s: continue
                found=False
                for s in [lo_s,hi_s,(lo_s+hi_s)/2]:
                    q=tuple(a[k]+s*(b[k]-a[k]) for k in range(3))
                    if in_locus_point(q): found=True;break
                if not found:
                    # pt itself may be the only half point but pt in locus+half and pt in closure of piece; if pt not on piece segment interior... adjacency pt is on both segments, so pt on piece j segment; in_locus_point(pt) true. So found should hold via s of pt. Keep fallback:
                    if not in_locus_point(pt): continue
            seen.add(j); stack.append(j)
    return seen
from collections import Counter
print('pieces by sign',Counter(c['sign'] for c in pieces))
print('L signs',[pieces[i]['sign'] for i in Lc],'R signs',[pieces[i]['sign'] for i in Rc])
def overlap_points(i,j):
    a,b=pieces[i]['ends']; c,d=pieces[j]['ends']; pts=[]
    for pt,seg in [(a,(c,d)),(b,(c,d)),(c,(a,b)),(d,(a,b))]:
        u,v=seg; dd=tuple(v[k]-u[k] for k in range(3)); w=tuple(pt[k]-u[k] for k in range(3))
        cross=(w[1]*dd[2]-w[2]*dd[1],w[2]*dd[0]-w[0]*dd[2],w[0]*dd[1]-w[1]*dd[0])
        if cross==(0,0,0) and all(min(u[k],v[k])<=pt[k]<=max(u[k],v[k]) for k in range(3)):
            pts.append(pt)
    return pts
def edge_candidates(i,j):
    pts=overlap_points(i,j) or [adj_pt[(i,j)]]
    cand=list(pts)
    if len(pts)>=2:
        for f in (F(1,4),F(1,2),F(3,4)):
            cand.append(tuple(pts[0][k]+f*(pts[-1][k]-pts[0][k]) for k in range(3)))
    return [q for q in cand if in_locus_point(q)]
def component_filtered(starts,piece_ok,edge_ok):
    seen=set(i for i in starts if piece_ok(i)); stack=list(seen)
    while stack:
        i=stack.pop()
        for j in adj[i]:
            if j not in seen and piece_ok(j) and edge_ok(i,j):
                seen.add(j); stack.append(j)
    return seen
comp_all=component_filtered(Lc,lambda i: True,lambda i,j: True)
print('equation component of L: pieces',len(comp_all),'by sign',Counter(pieces[i]['sign'] for i in comp_all),
      'R reached',any(i in comp_all for i in Rc))
comp_pos=component_filtered(Lc,lambda i: pieces[i]['sign']==1,
    lambda i,j: any(sign_of_point(q)==1 for q in edge_candidates(i,j)))
print('positive (parent) component of L: pieces',len(comp_pos),'R reached',any(i in comp_pos for i in Rc))
neg=[i for i,c in enumerate(pieces) if c['sign']==-1]
print('negative pieces total',len(neg),'leg_min range',
      (min(pieces[i]['leg_min'] for i in neg),max(pieces[i]['leg_max'] for i in neg)) if neg else None)
if neg:
    comp_neg=component_filtered([neg[0]],lambda i: pieces[i]['sign']==-1,
        lambda i,j: any(sign_of_point(q)==-1 for q in edge_candidates(i,j)))
    print('a negative component: pieces',len(comp_neg))
# height-zero adjacency points inside equation component of L (square points: pred on curve)
zero_pts={}
for i in comp_all:
    for j in adj[i]:
        if j<=i or j not in comp_all: continue
        for q in edge_candidates(i,j):
            if sign_of_point(q)==0:
                zero_pts[q]=leg_of_point(q)
print('distinct height-zero adjacency points in L equation component',len(zero_pts),
      'leg range',(min(zero_pts.values()),max(zero_pts.values())) if zero_pts else None)
# widest-path (max bottleneck leg) from L to negative piece and to R, float diagnostic
import heapq
def widest(targets):
    best={i:pieces[i]['leg_min'] for i in Lc}
    pq=[(-v,i) for i,v in best.items()]; heapq.heapify(pq)
    while pq:
        negv,i=heapq.heappop(pq); v=-negv
        if v<best.get(i,0): continue
        if i in targets: return v
        for j in adj[i]:
            w=min(v,pieces[j]['leg_min'],leg_of_point(adj_pt[(i,j)]))
            if w>best.get(j,0):
                best[j]=w; heapq.heappush(pq,(-w,j))
    return None
print('widest leg bottleneck L -> negative piece (float)',widest(set(neg)))
print('widest leg bottleneck L -> R in equation locus (float)',widest(set(Rc)))
for floor in (0.5,0.25,0.1,0.05,0.01):
    cf=component_filtered(Lc,lambda i,f=floor: pieces[i]['leg_min']>=f,
        lambda i,j,f=floor: leg_of_point(adj_pt[(i,j)])>=f)
    print('leg floor',floor,'component pieces',len(cf),'by sign',Counter(pieces[i]['sign'] for i in cf),
          'R reached',any(i in cf for i in Rc))

# Explicit shortest bridge path L -> negative piece in equation component
from collections import deque
parent={i:None for i in Lc}; dq=deque(Lc); target=None
while dq:
    i=dq.popleft()
    if pieces[i]['sign']==-1:
        target=i; break
    for j in adj[i]:
        if j not in parent:
            parent[j]=i; dq.append(j)
path=[]; cur=target
while cur is not None:
    path.append(cur); cur=parent[cur]
path.reverse()
signs=[pieces[i]['sign'] for i in path]
compressed=[s for k,s in enumerate(signs) if k==0 or s!=signs[k-1]]
edge_legs=[leg_of_point(adj_pt[(path[k],path[k+1])]) for k in range(len(path)-1)]
zero_on_path=sorted({(leg_of_point(q),tuple(float(x) for x in q))
              for k in range(len(path)-1)
              for q in edge_candidates(path[k],path[k+1]) if sign_of_point(q)==0})
print('shortest bridge path pieces',len(path),'sign sequence compressed',compressed,
      'min piece leg_min',min(pieces[i]['leg_min'] for i in path),
      'min edge leg',min(edge_legs) if edge_legs else None)
print('height-zero points on bridge path (leg, triple float)',zero_on_path)
neg_comp=[i for i in comp_all if pieces[i]['sign']==-1]
print('negative pieces in L equation component leg_min range',
      (min(pieces[i]['leg_min'] for i in neg_comp),max(pieces[i]['leg_max'] for i in neg_comp)))
