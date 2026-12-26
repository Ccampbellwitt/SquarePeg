"""Pass 31 bounded tentacle probe (numerical evidence only).

Naive spiral wing arc b=1 -> r=R winding k extra turns around
P=1+i, completed by outer arcs r->c, c->s, s->d=0, d->b.
Checks (floating point, sampled polyline): self-crossings,
winding around P and P*R, phase increments alpha (wing),
beta (c->s), gap arc increment, and NoExtra rotated-arc
crossing counts.  Result: every k=0..3 fails simplicity and
left NoExtra, winding around P is not 1, and alpha grows
only every other turn (the spiral also winds P*R).  This is
search evidence about the naive design, not a proof that a
tentacle design cannot exist.
"""
import cmath, math
P=1+1j; R=cmath.exp(1j*math.pi/6); PR=P*R
def spiral(k, n=400):
    # b=1 to r=R around P, k extra turns CCW
    a0=math.atan2((1-P).imag,(1-P).real); a1=math.atan2((R-P).imag,(R-P).real)
    while a1<a0: a1+=2*math.pi
    a1+=2*math.pi*k
    pts=[]
    for i in range(n+1):
        t=i/n; ang=a0+(a1-a0)*t; rad=(1-t)*1.0+t*abs(R-P)
        pts.append(P+rad*cmath.exp(1j*ang))
    pts[0]=1; pts[-1]=R
    return pts
def arc(p,q,bulge,n=60):
    mid=(p+q)/2+bulge
    return [ (1-t)**2*p+2*t*(1-t)*mid+t*t*q for t in [i/n for i in range(n+1)] ]
def seg_int(a,b,c,d):
    def cr(u,v): return u.real*v.imag-u.imag*v.real
    d1,d2=cr(b-a,c-a),cr(b-a,d-a); d3,d4=cr(d-c,a-c),cr(d-c,b-c)
    return ((d1>0)!=(d2>0)) and ((d3>0)!=(d4>0))
def crossings(pts,closed=True):
    n=len(pts); cnt=0
    m=n if closed else n-1
    for i in range(m):
        a,b=pts[i],pts[(i+1)%n]
        for j in range(i+2,m):
            if closed and i==0 and j==m-1: continue
            c,d=pts[j],pts[(j+1)%n]
            if seg_int(a,b,c,d): cnt+=1
    return cnt
def winding(pts,z):
    tot=0
    for i in range(len(pts)):
        a=pts[i]-z; b=pts[(i+1)%len(pts)]-z
        tot+=cmath.phase(b/a)
    return tot/(2*math.pi)
def phi_turn(pts):
    # arg increment of (z-P)/(z-PR) along pts (open)
    tot=0
    for i in range(len(pts)-1):
        a=(pts[i]-P)/(pts[i]-PR); b=(pts[i+1]-P)/(pts[i+1]-PR)
        tot+=cmath.phase(b/a)
    return tot/(2*math.pi)
for k in range(0,4):
    wing=spiral(k)
    rc=arc(R,1j,2+2j)          # r->c outer
    cs=arc(1j,1j*R,-1+1j)      # c->s
    sd=arc(1j*R,0,-2+0j)       # s->d
    db=arc(0,1,-0.5j)          # d->b
    gamma=wing[:-1]+rc[:-1]+cs[:-1]+sd[:-1]+db[:-1]
    # NoExtra left: i*wing interior vs gamma
    iw=[1j*z for z in wing[1:-1]]
    def arc_cross(A,B):
        cnt=0
        for i in range(len(A)-1):
            for j in range(len(B)):
                if seg_int(A[i],A[i+1],B[j],B[(j+1)%len(B)]): cnt+=1
        return cnt
    left=arc_cross(iw,gamma)
    ics=[-1j*z for z in cs[1:-1]]
    right=arc_cross(ics,gamma)
    print(f"k={k} crossings={crossings(gamma)} windP={winding(gamma,P):.2f} windPR={winding(gamma,PR):.2f} "
          f"alpha={phi_turn(wing):.3f} beta={phi_turn(cs):.3f} gap_n={phi_turn([R]+rc[1:]+[1j]):.3f} "
          f"NoExtraL_cross={left} NoExtraR_cross={right}")
