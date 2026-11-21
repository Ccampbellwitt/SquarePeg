"""Exact check of local/mixed square-index cancellation under polygonal insertion.

Uses Fraction; no numerical tolerance. Run: python square_peg_insertion_certificate.py
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from square_peg_exact_certificate import (VERTICES, detector, solve4, check_simple_polygon)

L=1971
TOP=(L,117887)
BOTTOM=(L,-103319)
LOWER_RIGHT=(208561,-115310)
UPPER_RIGHT=(199009,123179)


def polygon(scale=None):
    if scale is None:
        pts=[TOP,BOTTOM,LOWER_RIGHT,UPPER_RIGHT]
    else:
        lam=F(scale)
        insert=[(F(L)+lam*(x-L),lam*y) for x,y in VERTICES]
        pts=[TOP]+insert+[BOTTOM,LOWER_RIGHT,UPPER_RIGHT]
    check_simple_polygon(pts)
    return pts+[pts[0]]


def all_squares(points):
    n=len(points)-1
    squares=[]
    singular=[]
    for edges in combinations_with_replacement(range(n),4):
        starts=[points[k] for k in edges]
        dirs=[(points[k+1][0]-points[k][0],points[k+1][1]-points[k][1]) for k in edges]
        constant=detector(starts)
        cols=[detector([dirs[k] if k==j else (0,0) for k in range(4)]) for j in range(4)]
        mat=[[cols[j][i] for j in range(4)] for i in range(4)]
        parameters, det=solve4(mat,[-a for a in constant])
        if parameters is None:
            # These cases must be collinear. If not, abort instead of discarding.
            allpts=[points[k] for k in edges]+[points[k+1] for k in edges]
            p0=allpts[0]
            v=next(((p[0]-p0[0],p[1]-p0[1]) for p in allpts if p!=p0),None)
            assert v is not None
            assert all(v[0]*(p[1]-p0[1])-v[1]*(p[0]-p0[0])==0 for p in allpts), ('unresolved singular cell', edges)
            singular.append(edges)
            continue
        if not all(F(0)<=u<=F(1) for u in parameters): continue
        if any(edges[k]==edges[k+1] and parameters[k]>=parameters[k+1] for k in range(3)): continue
        q=tuple((F(starts[j][0])+parameters[j]*dirs[j][0],F(starts[j][1])+parameters[j]*dirs[j][1]) for j in range(4))
        if len(set(q))<4: continue
        assert detector(q)==(0,0,0,0)
        assert all(F(0)<u<F(1) for u in parameters), ('boundary square, check duplicates', edges)
        squares.append((edges,parameters,det,q))
    assert len(set(q for *_,q in squares))==len(squares)
    return squares,singular


def sign(x):return 1 if x>0 else -1

if __name__=='__main__':
    for scale in [None,F(1),F(1,10),F(1,100)]:
        squares,singular=all_squares(polygon(scale))
        print('\nscale',scale,'edges',len(polygon(scale))-1,'squares',len(squares),'singular collinear cells',len(singular),'index sum',sum(sign(q[2]) for q in squares))
        for edges,parameters,det,points in squares:
            if scale is not None:
                typ='internal' if all(1<=e<=8 for e in edges) else ('mixed' if any(1<=e<=8 for e in edges) else 'outer')
            else:typ='outer'
            s2=sum((points[1][j]-points[0][j])**2 for j in range(2))
            print(typ,'edges',edges,'sign',sign(det),'side squared',s2)
        if scale is None:
            assert len(squares)==1 and sum(sign(q[2]) for q in squares)==-1
        else:
            assert len(squares)==3 and sum(sign(q[2]) for q in squares)==-1
            assert sorted(sign(q[2]) for q in squares)==[-1,-1,1]
            assert sum(1 for e,_,_,_ in squares if all(1<=i<=8 for i in e))==1
            assert sum(1 for e,_,_,_ in squares if any(1<=i<=8 for i in e) and not all(1<=i<=8 for i in e))==1