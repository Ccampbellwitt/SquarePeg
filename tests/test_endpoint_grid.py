"""Exact oriented edge-chain regression with a nonisolated zero set.

The continuous residual has a selected zero disk and a rejected
boundary zero. This checks a piecewise-linear sampled boundary, not
the general continuous degree theorem.
"""
from fractions import Fraction as F
from collections import defaultdict
from test_observer_markers import det,on

def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])

def residual(p):
    x,y=p
    z=(x-F(2,5),y-F(1,2))
    w=(x-1,y-F(1,2))
    s=max(F(0),z[0]**2+z[1]**2-F(9,400))
    return mul((s*z[0],s*z[1]),w)

def crossing(a,b):
    # Same forward edge reused by both neighboring cells, even at
    # a zero. Surviving edge paths are checked separately.
    if a[1]<=0<b[1] and det(a,b)>0: return 1
    if b[1]<=0<a[1] and det(a,b)<0: return -1
    return 0

def test_endpoint_grid():
    for n in (16,23,32,47):
        weight=defaultdict(int)
        def val(i,j): return residual((F(i,n),F(j,n)))
        def edge(a,b,s):
            weight[(a,b)]+=s
            return s*crossing(val(*a),val(*b))
        total=0
        for i in range(n):
            if F(i,n)>=F(3,4): continue
            for j in range(n):
                a,b,c,d=(i,j),(i+1,j),(i,j+1),(i+1,j+1)
                total+=edge(a,b,1)+edge(b,d,1)+edge(c,d,-1)+edge(a,c,-1)
        boundary=0
        for (a,b),s in weight.items():
            if not s: continue
            x,y=val(*a),val(*b)
            assert not on((0,0),x,y)
            boundary+=s*crossing(x,y)
        assert total==boundary==1
        if n%2==0:
            assert val(n,n//2)==(0,0)

if __name__=="__main__":
    test_endpoint_grid()
