"""Exact fixed-size slopes and strict endpoint-order test for the late I block.

Conditional seed isolation uses an actual E remote continuation.
No square-free or global contact claim.
"""
from fractions import Fraction as F
from itertools import product
from test_exterior_marker_wide_180 import (
    S, signed_radius, labels, physical_index, roots, triangle_data,
)

def test_late_seed_profile():
    late=[];other=[];minor=[];ext=[]
    for start,j,inside,positive,sign,b,a,c,hit in roots(5,-1,'diagonal'):
        n,mid=triangle_data(start,j,inside,b,a,c,hit)
        if n!=(0,1,0):continue
        order,q,Q,rho2=labels((a,b,c),positive,-1)
        x,y,z=map(signed_radius,(a,b,c))
        if positive and q==(0,1,0):
            if mid==0:
                assert order==[1,0,2]
                minor.append(sign)
                continue
            assert mid==1 and order==[2,1,0]
            ba=y*(x-y).inv()
            cb=z*(y-z).inv()
            ca=z*(x-z).inv()
            if y.a>0:
                assert x.a>0
                assert 5*cb.a>-3*S
                assert ba.a>20*S
                assert 50*ca.b<-29*S
                assert sign==physical_index(a,b,c,-1)==-1
                late.append((ba,cb,ca,sign))
            else:
                assert 2*cb.b<-7*S
                other.append(sign)
        elif not positive and q==(-1,1,0):
            assert mid==1 and order==[2,1,0]
            ba=y*(x-y).inv()
            cb=z*(y-z).inv()
            ca=z*(x-z).inv()
            assert ba.b<2*S
            assert -2*S<cb.a and 3*cb.b<-2*S
            assert 50*ca.a>-29*S
            ext.append(sign)
    assert len(late)==1 and len(other)==10 and len(minor)==2 and len(ext)==9
    assert sum(other)==0 and sum(minor)==0 and sum(ext)==1

def ends(m,w):
    # first coordinates use c'<b<a<c'+1
    return {
        'BA':(1,w) if m=='C' else (0,w),
        'CB':(1,w-1) if m=='A' else (0,w),
        'CA':(1,w-1) if m=='A' else (1,w) if m=='C' else (0,w),
        'AC':(1,w) if m=='B' else (0,w+(m=='C')),
        'BC':(1,w) if m=='B' else (0,w),
    }
def alternates(u,v):
    boundary=lambda x:(x[0],x[1] if x[0]==0 else -x[1])
    z=sorted((boundary(x),i) for i,p in enumerate((u,v)) for x in p)
    return len({x for x,i in z})==4 and [i for x,i in z] in ([0,1,0,1],[1,0,1,0])

def test_late_seed_endpoint_order():
    p=F(1,2);h=F(1,100)
    a=ends('B',p)|{'BA':(0,p+h),'CB':(0,p+h),'CA':(0,p-h)}
    e=ends('B',p)
    other={'CB':(0,p-h)}
    minor={'CB':(1,p-1),'CA':(1,p-1)}
    for n,v in product('BAC',(F(1,4),F(3,4))):
        v_end=ends(n,v)
        assert alternates((a['CB'],other['CB']),(e['CB'],v_end['CB']))
        if n=='C' and v<p:
            # Use square-complementary I_CB/E_BC here.
            assert alternates((a['CB'],minor['CB']),(e['BC'],v_end['BC']))
        else:
            x='CB' if v>p else 'CA'
            assert alternates((a[x],minor[x]),(e[x],v_end[x]))
    orders=[(F(1,10),F(3,10)),(F(3,10),F(1,10)),
            (F(7,10),F(9,10)),(F(9,10),F(7,10)),
            (F(3,10),F(7,10)),(F(7,10),F(3,10))]
    pairs=[('BA','BA'),('CB','CB'),('CA','CA'),
           ('BA','AC'),('AC','BA'),('CB','BC')]
    for m,n in product('BAC',repeat=2):
      for w,v in orders:
        wi=ends(m,w);ve=ends(n,v)
        assert any(alternates((a[x],wi[x]),
                              ((e[y][0],e[y][1]+k),(ve[y][0],ve[y][1]+k)))
                   for x,y in pairs for k in range(-2,3)),(m,n,w,v)
if __name__=='__main__':
    test_late_seed_profile()
    test_late_seed_endpoint_order()

