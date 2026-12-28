"""Exact arithmetic checks for section 8. No curve sampling is used."""
from fractions import Fraction as F

xs = list(map(F, ['0.5','0.52','0.60','0.8','1']))
upper = list(map(F, ['0.05','0.05','0.003','0.60','0.10']))
lower = list(map(F, ['0.05','0.05','0.003','0.57','0.10']))
a = max(h/x for arm in [upper,lower] for x,h in zip(xs,arm))
assert a == F(3,4)
assert a*(2*a**3-a**2+3*a-2)/(1+a) == F(51,224)
for heights in [upper,lower]:
    assert heights[0] == heights[1] == heights[-1]/2
    assert all(0 < h < x for x,h in zip(xs,heights))
    assert min(h/x for x,h in zip(xs,heights)) <= a*((1-a)/(1+a))**2
    assert heights[3] > heights[-1]
    assert 2*xs[0] == 1 and 2*xs[1] >= F(101,100)
    assert 1-2*heights[-1] == xs[3]
# These inequalities are affine in e, hence checking both endpoints suffices.
for e in [F(0), F(1,100)]:
    assert 0 < upper[-1]-e < upper[3]
    q_cap = lower[3] + e*(lower[4]-lower[3])/(xs[4]-xs[3])
    assert 0 < lower[-1]+e < q_cap
# At e=0 the difference is -lambda/50. For e=1/100 it is
# decreasing in lambda, so its minimum is attained at lambda=1/4.
lam, e = F(1,4), F(1,100)
assert e*(1-lam*(1+e))-lam/50 > 0
print('PASS: cell ratios, fold obstruction, horizontal and radial returns')
