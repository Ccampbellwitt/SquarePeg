#!/usr/bin/env python3
"""Pass 41: chart bundle for a polygon -- split-lobe checks.

Exact arithmetic in Q(sqrt(3)) for the split-lobe polygon of
pass 29 (research/2026-12-24-reversed-minimizer.py), plus
clearly labelled numerical argument tracking.

Exact checks:
* marks gamma(r) = R, gamma(c) = i, |R|^2 = 1, R != 1;
* avoidance: P = 1+i and P*R are not on any segment;
* winding of gamma around P and around P*R is +1 (ray casting);
* exactly one interior segment P--P*R crossing on the r--c arc
  and exactly one on the far arc;
* cross(z) = (z-P) conj(z-P*R) agrees at z = R and z = i and
  lies in the third quadrant there;
* the single-crossing criterion hypotheses of
  PolygonChart.change_eq_neg_two_pi_of_crossing for the cross
  path on the r--c arc: negative-real contact, no positive-real
  value up to the contact, no negative-real value after it,
  and an upper-half-plane exit point t1.  Im(cross(z)) is
  affine in z, hence affine along each segment, so its zeros
  are exact; Re(cross) at those zeros is evaluated exactly.

Numerical checks (float argument tracking, dense sampling):
* change of cross along r--c is -2*pi, along c--r+1 is +2*pi,
  full period 0.  These are the Reading winding conditions
  hgap != 0 and hwind = 0 for this polygon, modulo the
  polygon curve data (continuity, periodicity, period
  injectivity), which are NOT formalized in Lean here.

Status reminder: split-lobe fails NoExtra (reversed contact)
and T-joining (pass 29), so no UnitPair + NoExtra promotion
is claimed.  ChartData for this polygon is not constructed;
pass 41 proves its Jordan content necessary and isolates the
remaining lift data (PolygonChart.lean).
"""
from fractions import Fraction as F
import math

class Q3:
    __slots__ = ("a", "b")
    def __init__(self, a=0, b=0):
        self.a = F(a); self.b = F(b)
    def __add__(self, o): o = q3(o); return Q3(self.a + o.a, self.b + o.b)
    __radd__ = __add__
    def __sub__(self, o): o = q3(o); return Q3(self.a - o.a, self.b - o.b)
    def __rsub__(self, o): return q3(o) - self
    def __neg__(self): return Q3(-self.a, -self.b)
    def __mul__(self, o):
        o = q3(o)
        return Q3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__
    def inv(self):
        d = self.a * self.a - 3 * self.b * self.b
        assert d != 0
        return Q3(self.a / d, -self.b / d)
    def __truediv__(self, o): return self * q3(o).inv()
    def sign(self):
        if self.b == 0: return (self.a > 0) - (self.a < 0)
        if self.a == 0: return (self.b > 0) - (self.b < 0)
        if (self.a > 0) == (self.b > 0): return 1 if self.a > 0 else -1
        c = self.a * self.a - 3 * self.b * self.b
        if c == 0: return 0
        return (1 if self.a > 0 else -1) if c > 0 else (1 if self.b > 0 else -1)
    def __eq__(self, o): o = q3(o); return self.a == o.a and self.b == o.b
    def __lt__(self, o): return (self - o).sign() < 0
    def __le__(self, o): return (self - o).sign() <= 0
    def approx(self): return float(self.a) + float(self.b) * 3 ** 0.5
    def __repr__(self): return f"({self.a}+{self.b}sqrt3)"

def q3(o):
    return o if isinstance(o, Q3) else Q3(o)

ZERO, ONE = Q3(0), Q3(1)

def pt(x, y): return (q3(x), q3(y))
def padd(p, q): return (p[0] + q[0], p[1] + q[1])
def psub(p, q): return (p[0] - q[0], p[1] - q[1])
def cross2(p, q): return p[0] * q[1] - p[1] * q[0]
def rot(p): return (-p[1], p[0])

a_pt = pt(Q3(0, F(1, 4)), F(1, 4))
ia_pt = rot(a_pt)
R_pt = pt(F(1, 2), Q3(0, F(1, 2)))
iR_pt = rot(R_pt)
P_pt = pt(1, 1)
PR_pt = padd(R_pt, iR_pt)

HEAD = [
    (F(0), pt(0, 0)),
    (F(15, 100), ia_pt),
    (F(30, 100), pt(1, 0)),
    (F(40, 100), a_pt),
    (F(50, 100), R_pt),
]
SPLIT_LOBE = HEAD + [
    (F(53, 100), pt(F(55, 100), F(115, 100))),
    (F(56, 100), pt(F(-1, 10), F(9, 5))),
    (F(58, 100), pt(F(-85, 100), F(6, 5))),
    (F(60, 100), pt(0, 1)),
    (F(70, 100), iR_pt),
    (F(74, 100), pt(F(-3, 2), F(4, 5))),
    (F(78, 100), pt(F(-3, 2), F(-1, 2))),
    (F(82, 100), pt(F(-7, 10), F(-35, 100))),
    (F(84, 100), pt(F(3, 5), F(-4, 5))),
    (F(86, 100), pt(F(8, 5), F(-35, 100))),
    (F(89, 100), pt(F(8, 5), F(8, 5))),
    (F(92, 100), pt(F(3, 4), F(8, 5))),
    (F(94, 100), pt(F(3, 5), F(11, 10))),
    (F(96, 100), pt(F(9, 10), F(11, 20))),
    (F(97, 100), pt(F(5, 4), F(1, 10))),
    (F(98, 100), pt(F(5, 4), F(-9, 20))),
]

SEGS = []
for i in range(len(SPLIT_LOBE)):
    t0, p0 = SPLIT_LOBE[i]
    t1, p1 = SPLIT_LOBE[(i + 1) % len(SPLIT_LOBE)]
    if i == len(SPLIT_LOBE) - 1:
        t1 = F(1)
    SEGS.append((t0, t1, p0, p1))

def cross_val(z):
    """(z-P) conj(z-P*R) as a Q3 pair (re, im)."""
    u = psub(z, P_pt)
    v = psub(z, PR_pt)
    return (u[0] * v[0] + u[1] * v[1], u[1] * v[0] - u[0] * v[1])

def seg_int_params(p1, p2, p3, p4):
    d1, d2 = psub(p2, p1), psub(p4, p3)
    det = cross2(d1, d2)
    rhs = psub(p3, p1)
    if det.sign() == 0:
        return "coll" if cross2(rhs, d1).sign() == 0 else None
    u = cross2(rhs, d2) / det
    v = cross2(rhs, d1) / det
    if ZERO <= u <= ONE and ZERO <= v <= ONE:
        return (u, v)
    return None

def winding(point):
    """Exact ray casting: ray in +x direction, half-open rule."""
    count = 0
    for _, _, p0, p1 in SEGS:
        y0, y1 = p0[1] - point[1], p1[1] - point[1]
        if (y0.sign() > 0) == (y1.sign() > 0):
            continue
        # x-coordinate of segment at height point.y, exact
        t = y0 / (y0 - y1)
        x = p0[0] + t * (p1[0] - p0[0])
        if point[0] < x:
            count += 1 if y1.sign() > 0 else -1
    return count

def main():
    print("=== exact checks (Q(sqrt3))")
    # marks
    assert SPLIT_LOBE[4] == (F(1, 2), R_pt)
    assert (F(60, 100), pt(0, 1)) in SPLIT_LOBE
    assert R_pt[0] * R_pt[0] + R_pt[1] * R_pt[1] == ONE
    assert R_pt != pt(1, 0)
    print("marks gamma(1/2)=R, gamma(3/5)=i, |R|^2=1, R!=1: exact")

    # avoidance
    for name, point in [("P", P_pt), ("P*R", PR_pt)]:
        for t0, t1, p0, p1 in SEGS:
            d = psub(p1, p0)
            if cross2(d, psub(point, p0)).sign() == 0:
                # collinear: check betweenness by dot products
                assert (cross2(d, psub(point, p0)).sign() != 0
                        or (psub(point, p0)[0] * d[0]
                            + psub(point, p0)[1] * d[1]).sign() < 0
                        or (psub(point, p1)[0] * d[0]
                            + psub(point, p1)[1] * d[1]).sign() > 0)
    print("P and P*R avoid every segment: exact")

    # winding
    wP, wPR = winding(P_pt), winding(PR_pt)
    print(f"winding around P = {wP}, around P*R = {wPR}: exact")
    assert wP == 1 and wPR == 1

    # segment crossings per arc
    rc = [(t0, t1, p0, p1) for t0, t1, p0, p1 in SEGS
          if F(1, 2) <= t0 and t1 <= F(3, 5)]
    far = [(t0, t1, p0, p1) for t0, t1, p0, p1 in SEGS
           if not (F(1, 2) <= t0 and t1 <= F(3, 5))]
    def crossings(segs):
        out = []
        for t0, t1, p0, p1 in segs:
            hit = seg_int_params(p0, p1, P_pt, PR_pt)
            if hit not in (None, "coll"):
                u, v = hit
                out.append((t0, t1, u, v))
        return out
    rc_hits, far_hits = crossings(rc), crossings(far)
    print(f"segment P--P*R crossings: r--c arc {len(rc_hits)}, "
          f"far arc {len(far_hits)}: exact")
    assert len(rc_hits) == 1 and len(far_hits) == 1
    for _, _, u, v in rc_hits + far_hits:
        assert ZERO < u < ONE and ZERO < v < ONE

    # cross at marks
    cR, ci = cross_val(R_pt), cross_val(pt(0, 1))
    print(f"cross(R) = ({cR[0].approx():.6f}, {cR[1].approx():.6f}), "
          f"cross(i) equal: {cR == ci}: exact")
    assert cR == ci and cR[0].sign() < 0 and cR[1].sign() < 0

    # single-crossing criterion on r--c arc
    t0c, t1c, uc, _ = rc_hits[0]
    contact_param = t0c + uc * (t1c - t0c)  # Q3 parameter value
    print(f"contact segment [{t0c}, {t1c}], contact parameter "
          f"approx {contact_param.approx():.6f}: exact")
    # Im(cross) affine along each segment; collect its zeros
    # with exact Re(cross) there.
    zeros = []
    for t0, t1, p0, p1 in rc:
        im0, im1 = cross_val(p0)[1], cross_val(p1)[1]
        if im0.sign() == 0:
            zeros.append((q3(t0), cross_val(p0)[0]))
        if (im1 - im0).sign() != 0:
            u = im0 / (im0 - im1)
            if ZERO < u < ONE:
                z = (p0[0] + u * (p1[0] - p0[0]),
                     p0[1] + u * (p1[1] - p0[1]))
                re, im = cross_val(z)
                assert im.sign() == 0
                zeros.append((q3(t0) + u * (t1 - t0), re))
    zeros.sort(key=lambda w: w[0].approx())
    print("Im(cross)=0 points on r--c arc (param approx, Re sign):",
          [(round(p.approx(), 6), re.sign()) for p, re in zeros])
    for param, re in zeros:
        if param < contact_param:
            assert re.sign() < 0, "positive-real value before contact"
        elif contact_param < param:
            assert re.sign() > 0, "negative-real value after contact"
        else:
            assert re.sign() < 0, "contact not negative-real"
    print("hbefore/hafter/contact sign conditions: exact")

    # upper-half-plane exit: vertex Im signs after contact
    verts_rc = [(t, p) for t, p in SPLIT_LOBE if F(1, 2) <= t <= F(3, 5)]
    im_signs = [(t, cross_val(p)[1].sign()) for t, p in verts_rc]
    print("vertex Im(cross) signs on r--c arc:", im_signs)
    # contact segment end vertex
    end_idx = [i for i, (t, _) in enumerate(verts_rc) if t == t1c][0]
    assert im_signs[end_idx][1] > 0
    print(f"t1 = vertex at parameter {t1c} has Im(cross) > 0 and "
          "Im(cross) >= 0 from contact to t1 (affine): exact")

    print("=== numerical checks (float argument tracking)")
    def gamma_float(t):
        t = t % 1.0
        for t0, t1, p0, p1 in SEGS:
            if float(t0) <= t <= float(t1):
                u = (t - float(t0)) / float(t1 - t0)
                return complex(p0[0].approx() + u * (p1[0].approx() - p0[0].approx()),
                               p0[1].approx() + u * (p1[1].approx() - p0[1].approx()))
        raise ValueError(t)
    Pf = complex(1, 1)
    PRf = complex(PR_pt[0].approx(), PR_pt[1].approx())
    def change_numeric(a, b, n=200000):
        total = 0.0
        prev = None
        for i in range(n + 1):
            t = a + (b - a) * i / n
            z = gamma_float(t)
            w = (z - Pf) * (z - PRf).conjugate()
            ang = math.atan2(w.imag, w.real)
            if prev is not None:
                d = ang - prev
                while d > math.pi: d -= 2 * math.pi
                while d < -math.pi: d += 2 * math.pi
                total += d
            prev = ang
        return total
    for name, a, b, expect in [("r--c", 0.5, 0.6, -2 * math.pi),
                               ("c--r+1", 0.6, 1.5, 2 * math.pi),
                               ("full period", 0.5, 1.5, 0.0)]:
        val = change_numeric(a, b)
        print(f"change cross {name}: {val:.6f} (expected {expect:.6f})")
        assert abs(val - expect) < 1e-3
    print("all checks passed")

if __name__ == "__main__":
    main()
