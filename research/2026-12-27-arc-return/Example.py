"""Rational checks of the dyadic example in Proof.md. Standard library only."""
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("Enable assertions.")
def height(t):
    assert 0 <= t <= F(1,2)
    if t == 0:
        return F(0)
    d = F(1,2)
    while 2*t < d:
        d /= 2
    # Knots (1/2,1/20), (3/4,1/4), (1,1/10) multiplied by d.
    if 4*t <= 3*d:
        return d/20 + F(4,5)*(t-d/2)
    return d/4 - F(3,5)*(t-3*d/4)
def on_curve(p):
    x,y=p
    return abs(y)==height(min(x,1-x))
for n in range(1,201):
    d=F(1,2**n)
    w=3*d/4
    assert height(d)==d/10 and height(d/2)==d/20 and height(w)==d/4
    assert w+height(d)<d and height(w)>height(d)
    for p in (d,d/2,w):
        assert 0<height(p)<p
        for x in (p,1-p):
            for y in (height(p),-height(p)):
                assert on_curve((x,y))
print("Exact checks of both ends and both arms passed for 200 dyadic scales.")
points=[(F(3,8),-F(1,8)),(F(5,8),-F(1,8)),(F(5,8),F(1,8)),(F(3,8),F(1,8))]
assert all(map(on_curve,points))
edges=[(b[0]-a[0],b[1]-a[1]) for a,b in zip(points,points[1:]+points[:1])]
for a,b in zip(edges,edges[1:]+edges[:1]):
    assert a[0]**2+a[1]**2==F(1,16)
    assert (-a[1],a[0])==b
print("A square of side 1/4 has the four indicated vertices on the curve.")
