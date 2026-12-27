"""Exact classification on a full dyadic cell of the example in SplitEnds.md."""
from fractions import Fraction as F
from Alternating import heights, knots

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def profile(x):
    # Work in units of d, taking the outer cell d = 1/4.
    return tuple(4*a for a in heights(x/4))


def shift(x):
    return x - sum(profile(x))


def gains(x):
    return tuple(h - k for h, k in zip(profile(shift(x)), profile(x)))


def root(x, y, u, v):
    assert u != v
    return x + (y-x)*u/(u-v)


def cells(cuts):
    xs = sorted(cuts)
    return list(zip(xs, xs[1:]))


# First subdivide until the shifted coordinate stays in one piece of the
# lower and upper profiles. Both use all knots scaled by 2^(-n), n >= 0.
base = [p[0] for p in knots]
cuts = set(base)
for x, y in cells(base):
    u, v = shift(x), shift(y)
    assert 0 < min(u,v) <= max(u,v) < 1
    for t in base:
        while t >= min(u,v):
            if min(u,v) < t < max(u,v):
                cuts.add(root(x,y,u-t,v-t))
            t /= 2

# Gains are now affine. Split at every interior zero of a nonconstant gain.
for x, y in cells(cuts):
    for u, v in zip(gains(x), gains(y)):
        if u*v < 0:
            cuts.add(root(x,y,u,v))

left, right = F(2161,4320), F(9491,9560)
assert len(cuts) == 35 and {left,right} <= cuts


def check(x):
    a, b = gains(x)
    assert (min(a,b) >= 0) == (x <= left or x >= right)
    if min(a,b) >= 0:
        assert b > 0
        assert (a == 0) == (x == left or x == right)


for x in cuts:
    check(x)
for x, y in cells(cuts):
    for a,b in zip(gains(x),gains(y)):
        assert a*b >= 0  # no zero crossing in the open cell
    mid = (x+y)/2
    assert gains(mid) == tuple((a+b)/2 for a,b in zip(gains(x),gains(y)))
    check(mid)  # the signs on this open cell are constant, including flat zeros
print(f"Exact vertical test with {len(cuts)} partition points and {len(cuts)-1} open cells.")
print(f"Both gains are nonnegative exactly on [1/2, {left}] and [{right}, 1].")
print("The upper gain is strictly positive on both intervals.")
print("Only the lower gain vanishes there, at the two inner endpoints.")
