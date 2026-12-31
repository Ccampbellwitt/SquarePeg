"""Exact starting ray order and endpoint alternation for 180 model.
Requires local project/tests on PYTHONPATH.
"""
from math import isqrt
from fractions import Fraction as F
from itertools import product
from spiral_intervals import S,R
from test_all_gap_markers import q_labels
from test_spiral_closure import triangle_data
from test_spiral_degrees import roots

def rad(v):
 return R(isqrt(S*v[0].a),isqrt(S*v[0].b)+1).scale(v[1])

def test_exact_start_orders():
    minority=[];exterior=[]
    for start,j,inside,positive,sign,b,a,c,hit in roots(5,-1,'diagonal'):
     n,mid=triangle_data(start,j,inside,b,a,c,hit)
     if n!=(0,1,0):continue
     order,q,Q,rho2,theta=q_labels((a,b,c), interior=positive)
     x,y,z=map(rad,(a,b,c))
     if positive and q==(0,1,0) and mid==0:
      assert y.b<0<x.a and x.b<z.a
      minority.append((x*(z-x).inv(),y*(z-y).inv(),sign))
     elif not positive and q==(-1,1,0):
      assert mid==1 and z.b<y.a and y.b<x.a
      exterior.append((y*(x-y).inv(),z*(y-z).inv(),sign))
    assert len(minority)==2 and len(exterior)==9
    assert sum(v[2] for v in minority)==0
    assert all(e[1].b<i[1].a for i in minority for e in exterior)
    earlier=[e for e in exterior if all(e[0].b<i[0].a for i in minority)]
    later=[e for e in exterior if all(i[0].b<e[0].a for i in minority)]
    assert len(earlier)==8 and len(later)==1 and later[0][2]==1
    assert sum(v[2] for v in earlier)==0
    assert all(e[1].b<later[0][1].a for e in earlier)
    print("exact minority/E starts: E earlier=8 (sum0), E later=1 (+1, last E)")

# B/A/C indicate middle parameter in local collapse.
# Edge flags 0 lower, 1 upper; horizontal coordinate first parameter.
def ends(mode,w):
 return {'BA':((1,w) if mode=='C' else (0,w)),
 'AC':((1,w) if mode=='B' else (0,w+(mode=='C'))),
 'CB':((1,w-1) if mode=='A' else (0,w)),
 'BC':((1,w) if mode=='B' else (0,w))}
def boundary_order(x):
 return (x[0],x[1] if x[0]==0 else -x[1])
def alternates(u,v):
 z=sorted([(boundary_order(a),0) for a in u]+[(boundary_order(a),1) for a in v])
 if len(set(i for i,j in z))<4:return False
 return [j for i,j in z] in [[0,1,0,1],[1,0,1,0]]
pairs=[('BA','AC'),('AC','BA'),('CB','BC')]
orders=[(F(1,10),F(3,10)),(F(3,10),F(1,10)),(F(7,10),F(9,10)),(F(9,10),F(7,10)),(F(3,10),F(7,10)),(F(7,10),F(3,10))]
def row(start,m,n,eBefore=True):
 p=F(1,2)
 si,se=ends(start,p),ends('B',p)
 if start=='A':
  se['BA']=(0,p+(F(-1,100) if eBefore else F(1,100)))
  se['BC']=(1,p-F(1,100))
 out=''
 for w,v in orders:
  er,ee=ends(m,w),ends(n,v)
  hits=[]
  for x,y in pairs:
   for k in range(-3,4):
    u=[si[x],er[x]]
    t=[(a,b+k) for a,b in [se[y],ee[y]]]
    if alternates(u,t):hits.append((x,y,k))
  out+='Y' if hits else '-'
 return out
expected={
 ('B',True):['------','Y--Y--','Y--Y--','-YY---','YYYYYY','YYYYYY','-YY---','YYYY--','Y-YYYY'],
 ('A',True):['--YYY-','YYYYYY','YYYYYY','-Y-YY-','YY-YY-','YY-YY-','-YYYY-','YYYYYY','-YYYYY'],
 ('A',False):['YYYYYY','YY-Y-Y','YY-Y-Y','YYYYYY','YYYYYY','YYYYYY','YYYYYY','YYYY-Y','YYYYYY'],
}
def test_endpoint_tables():
    for (st,eb),expect in expected.items():
     out=[row(st,m,n,eb) for m,n in product('BAC',repeat=2)]
     assert out==expect,(st,eb,out)
     print('start',st,'E earlier',eb,out)


if __name__ == '__main__':
    test_exact_start_orders()
    test_endpoint_tables()
