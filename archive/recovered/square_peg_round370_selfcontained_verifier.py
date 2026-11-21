# Square Peg project / Round 370: Self-contained exact rational local winding verifier.
# No numerical root searches, no square enumeration, no external dependencies.
"""Exactly computes two-point-map winding for rational convex polygons.
All inputs, knots, map vertices, and ray crossings use fractions.Fraction.
No solving square equations, enumerating inscribed squares, or floating point computations.
"""
from fractions import Fraction as Q
from itertools import combinations

def V(x,y):return (Q(x),Q(y))
def add(u,v):return (u[0]+v[0],u[1]+v[1])
def sub(u,v):return (u[0]-v[0],u[1]-v[1])
def scale(c,u):return (c*u[0],c*u[1])
def J(u):return (-u[1],u[0])
def cross(u,v):return u[0]*v[1]-u[1]*v[0]
def ccw(P):
    return sum(cross(P[i],P[(i+1)%len(P)]) for i in range(len(P)))>0

def poly_point(P,t):
    m=len(P);t=t%m
    i=int(t);lam=t-i
    return add(scale(1-lam,P[i]),scale(lam,P[(i+1)%m]))

def completion(P,t,delta):
    a=poly_point(P,t);b=poly_point(P,t+delta)
    v=J(sub(b,a))
    return add(a,v),add(b,v)

def edges(P):
    return [(P[i],sub(P[(i+1)%len(P)],P[i])) for i in range(len(P))]

def signed_constraints(P,z):
    # Negative on the interior of a convex counterclockwise polygon
    return [-cross(v,sub(z,p)) for p,v in edges(P)]

def F(P,z):return max(signed_constraints(P,z))

def G(P,t,delta):
    c,d=completion(P,t,delta)
    return (F(P,c),F(P,d))

def knotted_loop(P,delta):
    m=len(P)
    assert ccw(P) and 0<delta<1
    base=sorted({Q(0),Q(m)} | {Q(i) for i in range(m)} | {(Q(i)-delta)%m for i in range(m)})
    out=set(base)
    for lo,hi in zip(base[:-1],base[1:]):
        # On (lo,hi), a and b are affine, and so are both completed corners
        c0,d0=completion(P,lo,delta)
        c1,d1=completion(P,hi,delta)
        for z0,z1 in ((c0,c1),(d0,d1)):
            fl=signed_constraints(P,z0);fr=signed_constraints(P,z1)
            for i,j in combinations(range(m),2):
                g0=fl[i]-fl[j];g1=fr[i]-fr[j]
                if g0*g1<0:
                    t=lo+(hi-lo)*(-g0)/(g1-g0)
                    out.add(t)
    tt=sorted(out)
    pts=[G(P,t,delta) for t in tt]
    assert pts[0]==pts[-1]
    return tt,pts

def exact_winding(pts):
    """Use rational generic target-plane ray; exact crossing and exact zero-exclusion."""
    assert pts[0]==pts[-1]
    for i,(p,q) in enumerate(zip(pts[:-1],pts[1:])):
        assert p!=(Q(0),Q(0)) and q!=(Q(0),Q(0)),f'vertex zero at {i}'
        if cross(p,q)==0 and p[0]*q[0]+p[1]*q[1]<0:
            raise AssertionError(f'target zero on segment {i}')
    ray=None
    for slope in (Q(0),Q(1,11),Q(1,7),Q(1,3),Q(2,5),Q(1),Q(-1,3)):
        if all(p[1]-slope*p[0]!=0 for p in pts[:-1]):
            ray=slope;break
    assert ray is not None,'Need another ray direction'
    wind=0;events=[]
    for i,(p,q) in enumerate(zip(pts[:-1],pts[1:])):
        h0=p[1]-ray*p[0];h1=q[1]-ray*q[0]
        if h0*h1<0:
            lam=-h0/(h1-h0)
            xx=p[0]+lam*(q[0]-p[0])
            if xx>0:
                contribution=1 if h0<0 else -1
                wind+=contribution
                events.append((i,contribution))
    quadrants=set()
    for p in pts[:-1]:
        if p[0] and p[1]:quadrants.add(('+' if p[0]>0 else '-')+('+' if p[1]>0 else '-'))
    return wind,ray,events,quadrants


"""Exact local winding decomposition for convex rational polygons.

Every input and target is Fraction; this counts winding of 3-point completion
loops, not four-vertex inscribed squares. Each removed corner window has
endpoints in the negative quadrant and is closed by an exact straight segment.
"""


def corner_data(P,delta,M):
    n=len(P);half=delta*M
    assert 2*half<Q(1) and delta>0
    ts,vs=knotted_loop(P,delta)
    result=[]
    for i in range(n):
        lo=Q(i)-half;hi=Q(i)+half
        arc_ts=[lo]+[t for t in ts if lo<t<hi]+[hi]
        # Handle wrap near 0: use t+period (identical G)
        if lo<0:
            arc_ts=[lo]+[t-n for t in ts if lo<t-n<hi]+[t for t in ts if lo<t<hi]+[hi]
        arc_ts=sorted(set(arc_ts))
        pts=[G(P,t,delta) for t in arc_ts]
        assert all(x<0 for x in pts[0]+pts[-1]), ('collar endpoints',i,pts[0],pts[-1])
        deg,ray,events,quadrants=exact_winding(pts+[pts[0]])
        result.append({'corner':i,'local_degree':deg,'knots':len(pts),'endpoints':(pts[0],pts[-1])})
    # Check every knot in the outside-collar arcs has both components negative,
    # including collar endpoints, using piecewise-affine G and exact numbers.
    boundary=set(ts)
    for i in range(n):
        boundary.add((Q(i)-half)%n);boundary.add((Q(i)+half)%n)
    for t in sorted(boundary):
        if all(min(abs(t-Q(i)),n-abs(t-Q(i)))>=half for i in range(n)):
            assert all(x<0 for x in G(P,t,delta)),('bad outside collar',t,G(P,t,delta))
    # Existing global knots + added endpoints exhaust all facets where max-affine G can change.
    wind=exact_winding(vs)[0]
    assert sum(x['local_degree'] for x in result)==wind,(result,wind)
    return {'delta':str(delta),'M':M,'global_degree':wind,'local':result,'global_knots':len(ts)}


def main():
    ordinary=[V(0,0),V(2,0),V(Q(7,4),1)]
    extremely_thin=[V(0,0),V(2,0),V(Q(1999,1000),Q(1,1000))]
    for name,P,d,M in [('ordinary triangle',ordinary,Q(1,20),4),('ordinary triangle',ordinary,Q(1,1000),4),('needle triangle',extremely_thin,Q(1,100000),4000),('needle triangle',extremely_thin,Q(1,1000000),4000)]:
        x=corner_data(P,d,M)
        print(name,'separation',d,'collar in units of delta',M,'total',x['global_degree'],'local',[p['local_degree'] for p in x['local']],'knots',[p['knots'] for p in x['local']])
        for z in x['local']:
            print('  vertex',z['corner'],'target ends',z['endpoints'])
    needle=extremely_thin
    print('\nExact scale transition for the needle triangle:')
    for d,expected in [(Q(1,1000),2),(Q(1,2000),1),(Q(1,3000),0)]:
        tt,gg=knotted_loop(needle,d)
        w=exact_winding(gg)[0]
        assert w==expected, (d,w,expected)
        print('  separation',d,'full winding',w,'exact knots',len(tt))

if __name__=='__main__':main()