"""Exact fixed-polygon obstruction to connected transition-bridge selection.

True translated E triangles on a positive-size band; not square-free.
Coordinates use scale 1000. Python not rerun after executor loss;
independent integer polygon checks and ray cuts were run in JS.
"""
from fractions import Fraction as F
from test_observer_markers import arc, det, sub, winding, on, edges, simple_positive

P=[(1010,-10),(990,10),(10,-10),(-10,10),(-4000,-4000),
   (6000,-4000),(6000,2000),(2700,2700),(6000,3000),(6000,5000),
   (-4000,5000),(-10,1010),(10,990),(2000,4000),(3500,3500),
   (2500,3000),(2000,2000)]

def line_cut(u,v,h,k):
    """Point where affine coordinate h equals k, or no hit."""
    a,b=h(u)-k,h(v)-k
    assert a or b  # no collinear edge in the tested directions
    if a*b>0:return None
    t=F(a,a-b)
    return tuple(x+t*(y-x) for x,y in zip(u,v))

def point(t,lam):
    return t+1000*lam,-t+1000*lam

def split_polygon(t):
    A,B,C=(t,-t),(1000+t,-t),(t,1000-t)
    out=[]
    for a,b in edges(P):
        out.append(a)
        out.extend(m for m in (A,B,C) if m not in (a,b) and on(m,a,b))
    assert all(m in out for m in (A,B,C))
    return out,A,B,C

def ray_table(t):
    p,A,B,C=split_polygon(t)
    Q=point(t,F(1))
    S=arc(p,C,B,1)
    L=arc(p,B,C,1)
    AC=arc(p,A,C,1)
    BA=arc(p,B,A,1)
    assert tuple(winding(r,v) for r,v in zip((S,AC,BA),(A,B,C)))==(0,1,0)
    assert tuple(winding(r,Q) for r in (S,AC,BA))==(-1,1,0)
    assert winding(p,Q)==0
    k=2*t
    hits=set()
    for u,v in edges(P):
        z=line_cut(u,v,lambda v:v[0]-v[1],k)
        if z is not None:
            lam=(z[0]+z[1])/2000
            if lam>1:hits.add(lam)
    cuts=sorted(hits)
    # All beyond-ray boundary hits belong to exactly one arc.
    colors=[]
    for lam in cuts:
        R=point(t,lam)
        sh=any(on(R,u,v) for u,v in zip(S,S[1:]))
        lg=any(on(R,u,v) for u,v in zip(L,L[1:]))
        assert sh!=lg
        if sh:
            assert winding(L,R)==1
            colors.append("N")
        else:
            assert winding(S,R)==0
            colors.append("P")
    # Determine off-boundary ray intervals exactly.
    stops=[F(1),*cuts,cuts[-1]+1]
    gap=[]
    for a,b in zip(stops,stops[1:]):
        R=point(t,(a+b)/2)
        ws,wl=winding(S,R),winding(L,R)
        assert ws+wl==winding(p,R)
        gap.append({(-1,1):"N",(0,1):"G",(0,0):"P"}[(ws,wl)])
    return cuts,colors,gap

def test_two_tangency_bridge_switch():
    simple_positive(P)
    # Entire Q(t) sweep is clear, not just the sampled t.
    # Its supporting line is x+y=2000 and x-y in [-20,20].
    for u,v in edges(P):
        z=line_cut(u,v,lambda v:v[0]+v[1],2000)
        if z is not None:assert abs(z[0]-z[1])>20
    # Base labels then persist over the whole translated band:
    # arcs are continuous in endpoint parameters, true/chord
    # nonincidences follow from translation, Q stays off Gamma.
    for t in (-10,-1,0,1,10):
        k=2*t
        cuts,colors,gap=ray_table(t)
        if t<0:
            expected=[(4000-3*k)/F(2000),
                      (7000+3*k)/F(2000),
                      (7000+F(k,2))/2000,
                      (10000+k)/F(2000)]
            assert cuts==expected
            assert colors==list("NNNP") and gap==list("NGNGP")
        elif t>0:
            expected=[(4000-F(50,17)*k)/2000,
                      (5400+F(13,20)*k)/2000,
                      (5400+F(6,5)*k)/2000,
                      (10000+k)/F(2000)]
            assert cuts==expected
            assert colors==list("NPPP") and gap==list("NGPGP")
        else:
            assert cuts==[2,F(27,10),F(7,2),5]
            assert colors==list("NPNP") and gap==list("NGGGP")
    # These formulas extend over each entire half-band:
    # the line x-y=k crosses the same edge list for k<0 or >0,
    # because no vertex has coordinate strictly between -20 and 0
    # or between 0 and 20. The only endpoints at ±20 are base
    # vertices below Q; explicitly verified above. The listed
    # affine cuts have the stated strict order throughout.
    # For t<0: only N-to-P transition gap lies above 3.4.
    # For t>0: only transition gap lies below 2.8.
    # For t=0: three transition gaps separated by two boundary
    # tangencies. The transition-interior relation splits into
    # three disjoint relatively clopen pieces, so no connected
    # subfamily of it can project to the full base band.

if __name__=="__main__":
    test_two_tangency_bridge_switch()
