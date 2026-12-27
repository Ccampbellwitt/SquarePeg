"""Exact checks for a compact maximal component of genuine parents.
Coordinates use 1/10000 units. Parameters use 1/30 of a period.
Run with Python 3 and assertions enabled.
"""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions for these checks.")

from compact_parent_data import (
    S, W, add, check_boundary, check_square, dist2, edges, proj, rot, scale,
    separate, sub, unrot, wind,
)


def interp(v, q):
    for a, b in edges(v):
        if proj(a) <= q <= proj(b):
            t = F(q-proj(a), proj(b)-proj(a))
            return add(a, scale(t, sub(b, a)))
    raise ValueError("Outside projection range")


O = (0, 0)
v = (5, -3)
P, Q = check_boundary(W, 9, 12, 17, 20)

# X and U are written in increasing projection order on each branch.
X = (W[9:13], W[9:5:-1])
U = (list(map(unrot, W[17:21])), list(map(unrot, W[23:19:-1])))
levels = [-10000, -3000, 2000, 26000]
for track in X+U:
    assert all(proj(a) < proj(b) for a, b in edges(track))
    assert [proj(z) for z in track[1:-1]] == levels[1:-1]
assert X[0][0] == X[1][0] and U[0][-1] == U[1][-1]
assert list(map(proj, X[0])) == list(map(proj, U[0])) == levels
assert proj(X[1][-1]) > levels[-1] and proj(U[1][0]) < levels[0]
assert proj(W[13]) > levels[-1] and proj(unrot(W[16])) < levels[0]

# All four branches of the component. Within each level interval every
# checked point, vector and pivot coefficient varies affinely.
w = scale(-1, add(v, rot(v)))
assert proj(w) == 0
leg2, clearance2 = [], []
for j, xtrack in enumerate(X):
    for k, utrack in enumerate(U):
        predicted, legs, lambdas = [], [], []
        for q in levels:
            x, u = interp(xtrack, q), interp(utrack, q)
            lam = F(u[0]-x[0], w[0])
            assert -6 < lam < 6 and sub(u, x) == scale(lam, w)
            h, y = scale(lam, v), rot(u)
            assert sub(y, h) == rot(sub(x, h))
            predicted.append(sub(add(x, y), h))
            legs.append(sub(x, h))
            lambdas.append(lam)
        if j == k == 0:
            assert lambdas == [0, 1, 1, 0]
            assert predicted[0] == P and predicted[-1] == Q
        else:
            assert all(x < 0 for x in lambdas[1:3])
            assert lambdas[0] <= 0 and (lambdas[0] == 0) == (k == 0)
            assert lambdas[3] <= 0 and (lambdas[3] == 0) == (j == 0)
        leg2.extend(dist2(a, b, O) for a, b in edges(legs))
        for a, b in edges(predicted):
            for c, d in edges(W):
                assert separate(a, b, c, d)
                clearance2.extend([dist2(a, b, c), dist2(a, b, d),
                                   dist2(c, d, a), dist2(c, d, b)])
        assert wind(W, predicted[0]) == 1
assert min(leg2) > (S//5)**2 and min(clearance2) > (S//100)**2
print("Minimum squared leg", min(leg2)/S**2)
print("Minimum squared clearance", min(clearance2)/S**2)


# A square elsewhere on this polygon.
check_square(W, [(10, F(821, 2118)), (14, F(16903, 40242)),
                 (16, F(227, 1059)), (16, F(4123, 4236))])
print("Verified all 4 tracks, both wing signs, Reading gap -1 and separate square.")
