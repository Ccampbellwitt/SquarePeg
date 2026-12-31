"""Nested half-plane strips: a universal ordered marker component need not be bridges.

Exact local polygon, not globally square-free. Python transcription
not yet run after executor loss; independent exact BigInt rational
checks passed all nine representative directions.
"""
from fractions import Fraction as F
from test_observer_markers import arc, det, winding, edges, simple_positive

# Twice the integer/half-integer outward-normal coordinates in the note.
P=[(-2,-2),(-4,0),(-6,-8),(0,-8),(8,-8),(8,8),(0,8),(-1,8),
   (-1,16),(0,16),(16,16),(16,-16),(0,-16),(-1,-16),(-1,-24),
   (0,-24),(24,-24),(24,24),(0,24),(-8,24),(-8,2),(-2,2),(4,0)]
B,A,C,Q=P[0],P[1],P[-2],(0,0)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def ray_cut(a,b,d):
    h,j=det(d,a),det(d,b)
    if h==j or h*j>0:return None
    t=F(j*dot(d,a)-h*dot(d,b),(j-h)*dot(d,d))
    return t if t>0 else None

def ray_cuts(p,d):
    return sorted({t for a,b in edges(p)
                   if (t:=ray_cut(a,b,d)) is not None})

def signed_open_hits(p,d):
    out=[]
    for a,b in zip(p,p[1:]):
        h,j=det(d,a),det(d,b)
        sign=1 if h<=0<j else -1 if j<=0<h else 0
        t=ray_cut(a,b,d)
        if sign and t is not None:out.append((t,sign))
    return sorted(out)

def test_nested_outward_components():
    simple_positive(P)
    S,L=arc(P,C,B,1),arc(P,B,C,1)
    AC,BA=arc(P,A,C,1),arc(P,B,A,1)
    assert tuple(winding(r,o) for r,o in zip((S,AC,BA),(A,B,C)))==(0,1,0)
    assert tuple(winding(r,Q) for r in (S,AC,BA))==(-1,1,0)
    assert winding(P,Q)==0

    # These directions test both tangent endpoints, the axis,
    # square corners and open sectors. The formula proof works
    # for every real nonzero d=(u,v) with u>=0: the short sides
    # are x +/- 3y = 4, and each long spanning strip is the
    # three outer sides of x>=0, max(x,|y|)=R.
    for d in ((0,-1),(1,-2),(1,-1),(2,-1),(1,0),
              (2,1),(1,1),(1,2),(0,1)):
        u,v=d
        cuts=[F(4,u+3*abs(v))]+[F(R,max(u,abs(v))) for R in (8,16,24)]
        assert ray_cuts(P,d)==cuts
        y,z1,z2,z3=cuts
        assert signed_open_hits(S,d)==[(y,-1)]
        assert signed_open_hits(L,d)==[(z1,1),(z2,-1),(z3,1)]
        point=lambda t:tuple(t*x for x in d)
        assert winding(L,point(y))==1
        assert all(winding(S,point(t))==0 for t in (z1,z2,z3))
        stops=[F(0),*cuts,z3+1]
        assert [winding(P,point((a+b)/2))
                for a,b in zip(stops,stops[1:])]==[0,1,0,1,0]
        # Unique wide Y. All three ordered narrow graphs are
        # universal over direction and have signed local fiber
        # degrees -1,+1,-1, respectively. The last graph in
        # particular has nonzero degree but its interval crosses
        # the strict exterior gap (z1,z2) for EVERY direction.
        # Only the first graph consists of genuine bridges.

if __name__=="__main__":
    test_nested_outward_components()
