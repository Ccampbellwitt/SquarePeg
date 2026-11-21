"""Square Peg long-arc cancellation: exact rational certificates.

Run: python square_peg_long_arc_certificate.py
No third-party packages. Tests finite straight-ended Jordan polygonal arcs.
The mathematical zero-degree theorem is explained separately; this script
checks example configurations (not the theorem for all curves).
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement

VERTICES = [
    (1971, 169), (1223, 791), (-170, 996), (-1473, 676),
    (-2000, 0), (-1473, -676), (-170, -996),
    (1223, -791), (1971, -169),
]


def detector(z):
    a,b,c,d=z
    return (b[0]-a[0]+d[0]-c[0], b[1]-a[1]+d[1]-c[1],
            c[0]-b[0]+b[1]-a[1], c[1]-b[1]-b[0]+a[0])


def solve(matrix, rhs):
    a=[[Q(matrix[i][j]) for j in range(4)]+[Q(rhs[i])] for i in range(4)]
    det=Q(1)
    for j in range(4):
        row=next((k for k in range(j,4) if a[k][j]),None)
        if row is None:
            return None,Q(0)
        if row!=j:
            a[j],a[row]=a[row],a[j]
            det=-det
        pivot=a[j][j]
        det*=pivot
        for k in range(j,5):a[j][k]/=pivot
        for i in range(j+1,4):
            factor=a[i][j]
            for k in range(j,5):a[i][k]-=factor*a[j][k]
    x=[Q(0)]*4
    for i in reversed(range(4)):
        x[i]=a[i][4]-sum(a[i][j]*x[j] for j in range(i+1,4))
    return x,det


def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def inside(a,b,p):
    return orient(a,b,p)==0 and all(min(a[j],b[j])<=p[j]<=max(a[j],b[j]) for j in range(2))


def intersects(a,b,c,d):
    v=[orient(a,b,c),orient(a,b,d),orient(c,d,a),orient(c,d,b)]
    if ((v[0]>0>v[1] or v[0]<0<v[1]) and
        (v[2]>0>v[3] or v[2]<0<v[3])):return True
    return (v[0]==0 and inside(a,b,c) or v[1]==0 and inside(a,b,d) or
            v[2]==0 and inside(c,d,a) or v[3]==0 and inside(c,d,b))


def assert_simple_arc(v):
    assert all(v[i]!=v[i+1] for i in range(len(v)-1))
    for i in range(len(v)-1):
        for j in range(i+2,len(v)-1):
            assert not intersects(v[i],v[i+1],v[j],v[j+1]),('crossing',i,j)


def enumerate_squares(v):
    cells=0; singular=[]; squares=[]
    for e in combinations_with_replacement(range(len(v)-1),4):
        cells+=1
        base=[v[k] for k in e]
        directions=[(v[k+1][0]-v[k][0],v[k+1][1]-v[k][1]) for k in e]
        b=detector(base)
        columns=[detector([directions[k] if j==k else (0,0) for j in range(4)])
                 for k in range(4)]
        a=[[columns[j][i] for j in range(4)] for i in range(4)]
        u,det=solve(a,[-x for x in b])
        if u is None:
            pts=[v[k] for k in e]+[v[k+1] for k in e]
            o=pts[0]; w=next(((p[0]-o[0],p[1]-o[1]) for p in pts if p!=o),None)
            assert w is not None
            assert all(w[0]*(p[1]-o[1])-w[1]*(p[0]-o[0])==0 for p in pts),('unresolved singular',e)
            singular.append(e)
            continue
        if any(x<0 or x>1 for x in u):continue
        if any(e[j]==e[j+1] and u[j]>=u[j+1] for j in range(3)):continue
        pts=tuple((Q(base[j][0])+u[j]*directions[j][0],
                   Q(base[j][1])+u[j]*directions[j][1]) for j in range(4))
        if len(set(pts))!=4:continue
        assert detector(pts)==(0,0,0,0)
        assert all(0<x<1 for x in u),('vertex square needs special handling',e,u)
        squares.append((e,u,det,pts))
    assert len(set(z[3] for z in squares))==len(squares)
    return cells,singular,squares


def long_detour(scale=Q(1),changes=None):
    changes=changes or {}
    verts=[changes.get(i,p) for i,p in enumerate(VERTICES)]
    return ([(1971,10000)]+
            [(Q(1971)+scale*(x-1971),scale*y) for x,y in verts]+
            [(1971,-10000)])


def check(title,vertices,expected):
    assert_simple_arc(vertices)
    cells,singular,squares=enumerate_squares(vertices)
    signs=tuple(1 if det>0 else -1 for _,_,det,_ in squares)
    assert len(squares)==expected and sum(signs)==0
    print(f'{title}: {len(vertices)-1} edges; {cells} cells; {len(singular)} collinear singular cells; '
          f'{len(squares)} transverse ordered squares; indices={signs}; signed total=0')
    return squares


if __name__=='__main__':
    for lam in (Q(1),Q(1,10),Q(1,100)):
        check(f'Symmetric detour lambda={lam}',long_detour(lam),2)
    check('Asymmetric detour (two squares)',long_detour(changes={
        1:(1101,720),4:(-1977,23),7:(1300,-807)}),2)
    four=[
        (1971,10000),(1971,169),(1320,1063),(-58,714),(-1469,604),
        (-2108,1),(-1531,-472),(-352,-1016),(1497,-660),
        (1971,-169),(1971,-10000)
    ]
    check('Asymmetric detour (four squares)',four,4)