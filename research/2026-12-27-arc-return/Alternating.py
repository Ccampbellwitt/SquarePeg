"""Exact checks used in the alternating example of Proof.md."""
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")

def dec(x):
    return F(str(x))

# A cell with coordinates measured in units of d. Output is (x, lower, upper).
knots = [tuple(map(dec, p)) for p in [
    (.5, .03, .03), (.625, .3, .0375), (.75, .045, .045),
    (.85, .051, .3), (.875, .061, .061), (.885, .061, .061), (1, .06, .06)]]

def heights(t):
    assert 0 <= t <= F(1,2)
    if t == 0:
        return (F(0),F(0))
    d = F(1,4)
    if t > d:
        a = dec(.015) + (min(t, F(3,8))-d)*F(22,25)
        return a,a
    while t < d/2:
        d /= 2
    for p,q in zip(knots,knots[1:]):
        if d*p[0] <= t <= d*q[0]:
            u = (t/d-p[0])/(q[0]-p[0])
            return tuple(d*((1-u)*p[j]+u*q[j]) for j in (1,2))
    raise AssertionError("uncovered point")

assert tuple(2*x for x in knots[0]) == knots[-1]
# Linear inequalities checked at both ends of each affine piece.
for p,q in zip(knots,knots[1:]):
    assert p[0] < q[0]
    for j in (1,2):
        assert all(0 < v[j] < v[0] for v in (p,q))
    assert any(all(v[j] <= dec(.11)*v[0] for v in (p,q)) for j in (1,2))
# For any t in [d/2,d], a peak in the preceding cell works on the lower arm
# or the upper arm, whichever has height <= .11 t at the given slice.
assert dec(.85)/2 < (1-dec(.11))/2
assert dec(.11) < dec(.3)/2 < F(1,2)
print("All affine pieces pass the strict reversal test at every small slice.")
for n in range(2,202):
    d=F(1,2**n)
    assert heights(dec(.625)*d/2)[0]==dec(.15)*d
    assert heights(dec(.85)*d/2)[1]==dec(.15)*d
    a,b=heights(d)
    x=d-a-b
    assert a == b == dec(.06)*d
    assert x==dec(.88)*d
    assert heights(x)==(dec(.061)*d,)*2
    assert heights(dec(.875)*d)==heights(x)==heights(dec(.885)*d)
    # Both predicted corners lie under horizontal plateaus. Any part of the
    # boundary off these plateaus is at horizontal distance >= .005 d.
    assert dec(.061)*d-a==dec(.001)*d < min(x-dec(.875)*d,dec(.885)*d-x)
print("Equal interior clearances and vertical placements pass at 200 scales.")
for x in (F(3,8),F(5,8)):
    assert heights(min(x,1-x))==(F(1,8),)*2
assert F(5,8)-F(3,8)==2*F(1,8)==F(1,4)
print("The curve has a square of side 1/4.")
