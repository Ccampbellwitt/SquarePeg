"""Exact checks for the examples in the signed area note. Python 3."""
from fractions import Fraction as F
from itertools import product

def vertices(rows):
    return [(F(x), F(y)) for x,y in rows]

def segments(points):
    return [(x,z,(v-y)/(z-x),y-x*(v-y)/(z-x))
            for (x,y),(z,v) in zip(points,points[1:])]

upper=vertices([('1','.005'),('3.98','.0199'),('4','.0299'),
                ('4.02','.0201'),('10','.05')])
lower=vertices([('1','.005'),('1.99','.00995'),('2','.015'),
                ('1.99999','.005'),('2.01','.01005'),('10','.05')])
assert all(0<y<x/100 for x,y in upper+lower)
for pts in (upper,lower):
    assert pts[-1]==tuple(10*x for x in pts[0])
slopes=[p for _,_,p,_ in segments(upper)]
assert (min(slopes),max(slopes))==(F('-0.49'),F('0.5'))
assert 1+min(slopes)-max(slopes)+min(slopes)*max(slopes)==F(-47,200)
for (t,u),(z,v) in zip(lower,lower[1:]):
    if z<t:
        assert F('0.8')*z>1 and F('1.2')*t<F('3.98')
        rates=[F('0.005')]
    else:
        rates=slopes
    assert all(z-t-q*(v-u)>0 for q in rates)
    assert z-t-F('0.005')*(v-u)>0
print('Thin folded cell passes the cone and local slope checks.')

# Solve R_w(r) = x on every affine pair using exact arithmetic.
# Flatten to the left and right of this single cell for this diagnostic.
pieces=segments(upper)
pieces=[(None,F(1),F(0),F('.005'))]+pieces+[(F(10),None,F(0),F('.05'))]
def within(t,l,u):
    return (l is None or l<=t) and (u is None or t<=u)
x,w=F('3.98765'),F('.0001')
hits=[]
for (l,u,q,k),(i,j,p,m) in product(pieces,repeat=2):
    J=1+p-q+p*q
    assert J!=0
    r=(x-p*(k+w)-m+k)/J
    s=(1+q)*r+k+w
    if within(r,l,u) and within(s,i,j):
        assert r not in (l,u) and s not in (i,j)
        D=p*s+m-q*r-k
        assert r+D==x and s-r-q*r-k==w and s>r
        hits.append((r,s+D,w-D,J))
hits.sort()
assert len(hits)==3
assert [j>0 for r,t,v,j in hits]==[True,False,True]
assert hits[1][-1]==F(-47,200)
assert all(A[1]<B[1] and A[2]<B[2] for A,B in zip(hits,hits[1:]))
print('Same output (depth, height) =',x,w)
for r,t,v,J in hits:
    print('r =',r,'  P =',t,v,'  J =',J)
for n in range(4):
    count=sum(1 if j>0 else -1 for r,t,v,j in hits[:n])
    assert count==n%2
    print('First',n,'roots have signed sum',count)

# Intermittent annuli. The same cell boundary values match at every scale.
fold=vertices([('2','.010'),('2.5','.015'),('2.4','.017'),('3','.015')])
assert all(0<y<x/100 for x,y in fold)
assert fold[1][0]>fold[2][0] and fold[2][1]>fold[3][1]
assert max(x for x,y in fold)<2*min(x for x,y in fold)
assert all(y==x/200 for x,y in [fold[0],fold[-1]])
a,b,delta=F(1),F(10**6),F(30000)
assert F(3*10**6,10**7)<a and b<2*10**6
assert delta<=b/32 and delta/200>=64*a
assert (delta/200/8)**2>(64*a)**2/100
print('Two folded arms, graph band and omitted-area comparison pass.')

