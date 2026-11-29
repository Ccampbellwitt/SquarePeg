"""Independent re-checks for docs/review-v0.0.1.md.

Every check here is computed from scratch with sympy, numpy or plain fractions. None of
them imports the ``square_peg`` package, except check 4 and check 5, which compare an
independent computation against the package's answer. Run from the repository root:

    python scripts/review_checks.py

Each check prints ``[ok]`` or ``[FAIL]`` and the script exits non-zero on any failure.
"""

from __future__ import annotations

import itertools
import math
import random
import sys
from fractions import Fraction as Q

import numpy as np
import sympy as sp

FAILURES: list[str] = []


def report(name: str, ok: bool, detail: str = "") -> None:
    print(f"[{'ok' if ok else 'FAIL'}] {name}" + (f": {detail}" if detail else ""))
    if not ok:
        FAILURES.append(name)


# 1. Square detector (Geometry.lean): soundness and the converse Lean does not state.
def check_detector() -> None:
    a, b, u, v = sp.symbols("a b u v", real=True)
    p = [sp.Matrix([a, b]), sp.Matrix([a + u, b + v]), sp.Matrix([a + u - v, b + v + u]), sp.Matrix([a - v, b + u])]
    Ax = p[0][0] + p[2][0] - p[1][0] - p[3][0]
    Ay = p[0][1] + p[2][1] - p[1][1] - p[3][1]
    Bx = p[2][0] - p[0][0] - (p[3][1] - p[1][1])
    By = p[2][1] - p[0][1] + (p[3][0] - p[1][0])
    report("detector vanishes on parametrized squares", all(sp.simplify(e) == 0 for e in (Ax, Ay, Bx, By)))
    # Converse: four free points with all four detectors zero are a (possibly degenerate) square.
    xs = sp.symbols("x0:4 y0:4", real=True)
    P = [(xs[i], xs[4 + i]) for i in range(4)]
    eqs = [
        P[0][0] + P[2][0] - P[1][0] - P[3][0],
        P[0][1] + P[2][1] - P[1][1] - P[3][1],
        P[2][0] - P[0][0] - (P[3][1] - P[1][1]),
        P[2][1] - P[0][1] + (P[3][0] - P[1][0]),
    ]
    sol = sp.solve(eqs, [xs[2], xs[6], xs[3], xs[7]], dict=True)[0]
    uu, vv = xs[1] - xs[0], xs[5] - xs[4]
    ok = (sp.simplify(sol[xs[2]] - (xs[0] + uu - vv)) == 0 and sp.simplify(sol[xs[6]] - (xs[4] + vv + uu)) == 0
          and sp.simplify(sol[xs[3]] - (xs[0] - vv)) == 0 and sp.simplify(sol[xs[7]] - (xs[4] + uu)) == 0)
    report("detector zero set is exactly the parametrized squares (converse, not in Lean)", ok)


# 2. Width bounds (WidthBounds.lean): width of a square in direction phi is s(|cos|+|sin|) >= s,
#    and a right isosceles triangle with legs s has min width s/sqrt 2.
def check_widths() -> None:
    s = 1.0
    sq = np.array([[0, 0], [s, 0], [s, s], [0, s]])
    tri = np.array([[0, 0], [s, 0], [0, s]])
    phis = np.linspace(0, math.pi, 200001)
    d = np.stack([np.cos(phis), np.sin(phis)], 1)
    wsq = np.ptp(sq @ d.T, axis=0)
    wtri = np.ptp(tri @ d.T, axis=0)
    report("square: min width over directions equals the side", abs(wsq.min() - s) < 1e-12, f"min {wsq.min():.12f}")
    report("right isosceles: min width = s/sqrt2 (so s <= sqrt2 * width)", abs(wtri.min() - s / math.sqrt(2)) < 1e-9,
           f"min {wtri.min():.12f} vs {s / math.sqrt(2):.12f}")


# 3. FTC manuscript (research/final-ftc-manuscript.md), Section 3 and Section 5 algebra.
def check_manuscript_algebra() -> None:
    k = 1 / sp.sqrt(3)
    J = sp.Matrix([[-1, 0, k, 0], [1, -1, 1, 0], [0, -1, 0, -k], [1, -1, 0, 1]])
    det = sp.simplify(J.det())
    report("Section 3 Jacobian determinant is -(1+2k), k = 1/sqrt3", sp.simplify(det + 1 + 2 * k) == 0, f"det = {det}")
    # Side of the inscribed square of the unit equilateral triangle with a side on the base.
    s = sp.symbols("s", positive=True)
    side = sp.solve(sp.Eq(s, 1 - 2 * s / sp.sqrt(3)), s)[0]
    report("equilateral triangle square side is 2sqrt3 - 3", sp.simplify(side - (2 * sp.sqrt(3) - 3)) == 0, f"s = {sp.nsimplify(side)}")
    # Geometric check: corners (x,0),(x+s,0),(x+s,s),(x,s) with the top corners on the slanted edges.
    x = (1 - side) / 2
    on_left = sp.simplify(side - sp.sqrt(3) * x)            # y = sqrt3 x
    on_right = sp.simplify(side - sp.sqrt(3) * (1 - x - side))
    report("that square really touches all three edges", on_left == 0 and on_right == 0)
    # Section 5: X -> (4 U.X, 2 JU.X) has |det| = 8|U|^2; lambda step.
    u1, u2, lam, t = sp.symbols("u1 u2 lambda t", real=True)
    Jc = sp.Matrix([[0, 1], [-1, 0]])  # clockwise quarter turn
    U = sp.Matrix([u1, u2])
    M = sp.Matrix([(4 * U).T, (2 * (Jc * U)).T])
    report("Section 5 linear residual |det| = 8|U|^2", sp.simplify(sp.Abs(M.det()) - 8 * (u1**2 + u2**2)) == 0, f"det = {sp.factor(M.det())}")
    # O_t = (2 lam + t lam^2)|U|^2 with |lam| < 1, 0 <= t <= 1 vanishes only at lam = 0.
    roots = sp.solve(sp.Eq(2 * lam + t * lam**2, 0), lam)
    others = [r for r in roots if r != 0]
    ok = all(sp.simplify(r + 2 / t) == 0 for r in others)  # -2/t has |.| >= 2 for t in (0, 1]
    report("Section 5 lambda step: only lambda = 0 has |lambda| < 1", ok, f"roots {roots}")


# 4. Section 2/4 of the manuscript: fixed-point bounds and the ray model, numerically.
def check_contact_bounds() -> None:
    rng = random.Random(20261129)
    worst = 0.0
    for _ in range(4000):
        e = rng.uniform(0.01, 0.49)
        # random Lipschitz-e graphs f > g on [0, 1]: piecewise linear with slopes in [-e, e]
        def make(sign: int):
            xs = np.linspace(0, 1, 9)
            sl = np.array([rng.uniform(-e, e) for _ in range(8)])
            ys = np.concatenate([[0], np.cumsum(sl * np.diff(xs))])
            return lambda z: np.interp(z, xs, ys)
        f, g = make(1), make(-1)
        a = rng.uniform(0.05, 0.5)
        H = f(a) - g(a)
        if H <= 0:
            continue
        sv = rng.uniform(-e, e)
        w = 0.0
        for _ in range(200):  # contraction with constant e^2
            w = f(a) - g(a + sv * w)
        lo, hi = H / (1 + e * e), H / (1 - e * e)
        worst = max(worst, lo - w, w - hi)
    report("Section 2: H/(1+e^2) <= W_s <= H/(1-e^2) on 4000 random Lipschitz pairs", worst <= 1e-12, f"worst violation {worst:.2e}")
    # Ray model of Section 4: f = p x, g = q x. L solves l = f(a) - g(a + f(a+l) - f(a)).
    p, q, a, l = sp.symbols("p q a l", real=True)
    Lsol = sp.solve(sp.Eq(l, p * a - q * (a + p * l)), l)[0]
    D = sp.simplify(p * (a + Lsol) - Lsol - q * (a + Lsol + p * Lsol))
    report("Section 4 ray model: L = (p-q)a/(1+pq)", sp.simplify(Lsol - (p - q) * a / (1 + p * q)) == 0)
    report("Section 4 ray model: D = (p-q)L", sp.simplify(D - (p - q) * Lsol) == 0, f"D = {sp.factor(D)}")


# 5. Round 24 ellipse-type family: first-order coefficient 2C_n - 1 + t.
def check_round24_expansion() -> None:
    eps, th, t = sp.symbols("epsilon theta t", positive=True)
    for n in (2, 3, 4):
        Cn = sp.binomial(2 * n, n) / sp.Integer(4) ** n
        f = 1 - sp.cos(2 * th) ** (2 * n) + t * sp.sin(2 * th)
        mean_f = sp.simplify(sp.integrate(f, (th, 0, 2 * sp.pi)) / (2 * sp.pi))
        # area to first order: pi + eps * int f; diameter: 2 + 2 eps max f with max f = 1 + t at theta = pi/4.
        A1 = sp.integrate(f, (th, 0, 2 * sp.pi))
        maxf = f.subs(th, sp.pi / 4)
        ratio1 = (2 * maxf) / 2 - A1 / sp.pi       # first-order coefficient of M D / A over 2sqrt2/pi
        ok = sp.simplify(ratio1 - (2 * Cn - 1 + t)) == 0 and sp.simplify(mean_f - (1 - Cn)) == 0
        # numeric check that theta = pi/4 maximizes f for a sample t
        fn = sp.lambdify(th, f.subs(t, sp.Rational(1, 10)), "numpy")
        grid = np.linspace(0, 2 * np.pi, 400001)
        ok = ok and abs(fn(grid).max() - float(maxf.subs(t, sp.Rational(1, 10)))) < 1e-9
        report(f"Round 24 first-order coefficient, n = {n}: 2C_n - 1 + t with C_n = {Cn}", ok)


# 6. Polygon squares: independent exact enumeration vs the package.
def _edges(poly):
    return [(poly[i], poly[(i + 1) % len(poly)]) for i in range(len(poly))]


def independent_squares(poly):
    """All squares with corners on the boundary, by solving every 4-tuple of edges exactly."""
    poly = [(Q(x), Q(y)) for x, y in poly]
    E = _edges(poly)
    found = set()
    for cell in itertools.product(range(len(E)), repeat=4):
        # corner i = A_i + s_i (B_i - A_i); corner1 - corner0 = (u, v); corner3 = corner0 + J(u, v); corner2 = corner1 + J(u, v)
        s = sp.symbols("s0:4")
        pts = [(E[c][0][0] + s[i] * (E[c][1][0] - E[c][0][0]), E[c][0][1] + s[i] * (E[c][1][1] - E[c][0][1])) for i, c in enumerate(cell)]
        ux, uy = pts[1][0] - pts[0][0], pts[1][1] - pts[0][1]
        eqs = [pts[3][0] - (pts[0][0] - uy), pts[3][1] - (pts[0][1] + ux),
               pts[2][0] - (pts[1][0] - uy), pts[2][1] - (pts[1][1] + ux)]
        sol = sp.solve(eqs, s, dict=True)
        if len(sol) != 1 or len(sol[0]) != 4:
            continue
        vals = [sol[0][si] for si in s]
        if not all(0 <= vv <= 1 for vv in vals):
            continue
        corners = [(sp.nsimplify(px.subs(sol[0])), sp.nsimplify(py.subs(sol[0]))) for px, py in pts]
        if corners[0] == corners[1]:
            continue
        found.add(frozenset(corners))
    return found


def check_polygon_squares() -> None:
    from square_peg.squares import inscribed_squares

    for name, poly, expected in (("acute triangle", [(0, 0), (4, 0), (2, 3)], 3),
                                 ("obtuse triangle", [(0, 0), (6, 0), (1, 1)], 1)):
        mine = independent_squares(poly)
        theirs = inscribed_squares([(Q(x), Q(y)) for x, y in poly])
        report(f"{name}: independent enumeration finds {expected} squares, package agrees",
               len(mine) == expected and len(theirs) == expected, f"independent {len(mine)}, package {len(theirs)}")


# 7. Needle triangle windings with a *different* defining function (Euclidean signed distance)
#    and floating-point sampling, against the exact certificate 2, 1, 0.
def _signed_distance(poly, z):
    P = np.asarray(poly, float)
    n = len(P)
    d = np.full(z.shape[0], np.inf)
    inside = np.ones(z.shape[0], bool)
    for i in range(n):
        A, B = P[i], P[(i + 1) % n]
        AB = B - A
        w = z - A
        tt = np.clip((w @ AB) / (AB @ AB), 0, 1)
        d = np.minimum(d, np.linalg.norm(w - np.outer(tt, AB), axis=1))
        inside &= (AB[0] * w[:, 1] - AB[1] * w[:, 0]) > 0
    return np.where(inside, -d, d)


def _point(poly, t):
    P = np.asarray(poly, float)
    m = len(P)
    t = np.mod(t, m)
    i = np.floor(t).astype(int)
    lam = (t - i)[:, None]
    return (1 - lam) * P[i] + lam * P[(i + 1) % m]


def _angles(poly, delta, t):
    a, b = _point(poly, t), _point(poly, t + delta)
    v = b - a
    Jv = np.stack([-v[:, 1], v[:, 0]], 1)
    G1, G2 = _signed_distance(poly, a + Jv), _signed_distance(poly, b + Jv)
    return np.arctan2(G2, G1), np.hypot(G1, G2)


def sampled_winding(poly, delta, base=400_000, h=1e-9, tol=0.2, rounds=10):
    """Winding of t -> G(t, delta) by sampling. One parameter unit is one edge, so on the
    needle's short edge the chord is about 1e-6 long and G changes on that scale near the
    corners. The grid is therefore uniform plus a 1e-9 grid within 3 delta of each corner
    parameter (and of corner - delta); then every step whose angle jump exceeds ``tol`` is
    subdivided 32-fold until none does. A coarse uniform grid gives wrong answers here."""
    pieces = [np.linspace(0, len(poly), base + 1)]
    for v in range(len(poly) + 1):
        for c in (v, v - delta):
            pieces.append(np.clip(np.arange(c - 3 * delta, c + 3 * delta, h), 0, len(poly)))
    t = np.unique(np.concatenate(pieces))
    for _ in range(rounds):
        ang, _ = _angles(poly, delta, t)
        step = np.abs((np.diff(ang) + np.pi) % (2 * np.pi) - np.pi)
        bad = np.nonzero(step > tol)[0]
        if bad.size == 0:
            break
        extra = (t[bad, None] + (t[bad + 1] - t[bad])[:, None] * np.linspace(0, 1, 33)[None, 1:-1]).ravel()
        t = np.unique(np.concatenate([t, extra]))
    ang, r = _angles(poly, delta, t)
    steps = (np.diff(ang) + np.pi) % (2 * np.pi) - np.pi
    return steps.sum() / (2 * np.pi), np.abs(steps).max(), r.min(), t.size


def check_needle() -> None:
    needle = [(0.0, 0.0), (2.0, 0.0), (1.999, 0.001)]
    for delta, expected in ((1 / 1000, 2), (1 / 2000, 1), (1 / 3000, 0)):
        w, step, rmin, npts = sampled_winding(needle, delta)
        report(f"needle triangle delta = {delta:.6f}: adaptive sampled winding with signed-distance f",
               abs(w - expected) < 1e-6 and step < 0.2,
               f"{w:.6f} (expected {expected}; {npts} samples, max angle step {step:.3f}, min |G| {rmin:.2e})")


# 8. BVPotential.signed_contact_ratio_bound on random inputs (a sanity check of the statement).
def check_bv_bound() -> None:
    rng = random.Random(7)
    bad = 0
    for _ in range(200000):
        e = rng.uniform(0, 0.999)
        m, s_, t_ = (rng.uniform(-e, e) for _ in range(3))
        y = rng.uniform(1e-3, 10)
        x = y * (1 + m * t_) / (1 + m * s_) * rng.uniform(0, 1)  # forces x(1+ms) <= y(1+mt)
        if x > y * (1 + (e / (1 - e * e)) * abs(t_ - s_)) + 1e-9:
            bad += 1
    report("BVPotential.signed_contact_ratio_bound holds on 200000 random admissible inputs", bad == 0, f"{bad} violations")


# 9. UniformChartRegularAt is coordinate dependent: on the line y = x no point is regular.
def check_chart_axis_dependence() -> None:
    # GraphLipschitz S L : |p.y - q.y| <= L |p.x - q.x| for p, q in S. On y = x near any point the
    # best constant is exactly 1, so no L < 1 works, although the line is a 1-Lipschitz graph
    # with constant 0 after a 45 degree rotation.
    xs = np.linspace(-1e-3, 1e-3, 101)
    ratios = [abs(y1 - y2) / abs(x1 - x2) for (x1, y1), (x2, y2) in itertools.combinations(zip(xs, xs), 2)]
    rot = np.array([[math.cos(-math.pi / 4), -math.sin(-math.pi / 4)], [math.sin(-math.pi / 4), math.cos(-math.pi / 4)]])
    pts = (rot @ np.stack([xs, xs])).T
    rot_ratio = max(abs(p[1] - q[1]) / abs(p[0] - q[0]) for p, q in itertools.combinations(pts, 2))
    report("line y = x: x-axis slope ratio is 1 (not < 1), rotated chart ratio is 0",
           abs(min(ratios) - 1) < 1e-12 and rot_ratio < 1e-12, f"min ratio {min(ratios):.3f}, rotated {rot_ratio:.1e}")


def main() -> int:
    check_detector()
    check_widths()
    check_manuscript_algebra()
    check_contact_bounds()
    check_round24_expansion()
    check_polygon_squares()
    check_needle()
    check_bv_bound()
    check_chart_axis_dependence()
    print(f"\n{len(FAILURES)} failure(s)")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
