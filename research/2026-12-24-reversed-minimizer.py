#!/usr/bin/env python3
"""Pass 29: reversed-minimizer polygons, exact arithmetic in Q(sqrt(3)).

Marks: R = e^{i pi/3}, a = (1/2) e^{i pi/6}; parameter order
0=d, ia (.15), 1=b (.30), a=t0 (.40), R=r (.50), i=c (.60), iR=s (.70),
then a far arc back to 0.  Left contact set C = {b, t0, r}, partner of
t0 is .15 < t0 (reversed), leg 1/2 unique minimizer; right contacts are
the endpoints only.  NoExtra fails by the single contact t0.

Two far/r-c arc designs are verified exactly (simplicity, contacts,
prediction winding, segment P--P*R crossings, parent-locus components
by segment-triple enumeration with prediction interior throughout each
subpiece and adjacency only through valid parent triples):

* original (pass 22): far arc -3+3i, 3+3i, 3-i/10; r-c arc straight.
  Predictions P, P*R interior (winding -1), (1+i)a exterior, and NO
  segment P--P*R contact on either arc, so by
  GapWinding.segment_contacts_of_reading no Reading exists for this
  curve.  Wall parents L=(b,c,d), Rr=(r,s,d) lie in DIFFERENT
  pred-interior locus components; their closures meet at a height-zero
  triple with prediction R on the curve (a square point), so T joining
  would have to cross that square point.

* split-lobe: r-c arc loops around P*R only, far arc loops around P
  only.  Predictions interior (winding +1), exactly one segment
  P--P*R crossing on each arc, phi turn -1 on r-c (numerical, float
  argument tracking), contacts unchanged.  So gap + interior
  predictions + reversed minimizer are compatible at polygon level.
  Wall parents again lie in different pred-interior locus components
  (pivot restricted to [-3/5, 3/5]; rank-deficient segment triples
  and collinear prediction overlaps are not enumerated).

* original + northwest bulge of the c--s arc (vertex
  M = (-sqrt3/4 - 1/40, 3/4 + sqrt3/40) at parameter .65):
  contacts, interior predictions, and no segment crossings are
  preserved, and now the wall parents DO lie in one
  pred-interior locus component: T joining is gained while
  Reading still fails.  The bulge shifts the bottleneck
  prediction northeast of R, into the interior.

Conclusion: T alone (bulge) and gap alone (split-lobe) are each
compatible with the reversed minimizer at polygon level; both
together were not obtained.  NoExtra would exclude the reversed
contact trivially (Clear forbids any interior wing contact), so
the discriminating package input is the conjunction of T joining
with the Reading/chart bundle, not sector/gap data alone.
"""
from fractions import Fraction as F
import itertools, math

# ---- Q(sqrt(3)): element a + b*sqrt(3), a,b Fraction ----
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
    def __hash__(self): return hash((self.a, self.b))
    def __repr__(self): return f"({self.a}+{self.b}√3)"
    def approx(self): return float(self.a) + float(self.b) * 3 ** 0.5

def q3(o):
    return o if isinstance(o, Q3) else Q3(o)

ZERO, ONE = Q3(0), Q3(1)

def pt(x, y): return (q3(x), q3(y))
def padd(p, q): return (p[0] + q[0], p[1] + q[1])
def psub(p, q): return (p[0] - q[0], p[1] - q[1])
def pmul(p, t): return (p[0] * t, p[1] * t)
def cross2(p, q): return p[0] * q[1] - p[1] * q[0]
def rot(p): return (-p[1], p[0])
def rotm(p): return (p[1], -p[0])

a_pt = pt(Q3(0, F(1, 4)), F(1, 4))
ia_pt = rot(a_pt)
R_pt = pt(F(1, 2), Q3(0, F(1, 2)))
iR_pt = rot(R_pt)
P_pt = pt(1, 1)
PR_pt = padd(R_pt, iR_pt)          # (1+i)R
pred_t0 = padd(a_pt, rot(a_pt))    # (1+i)a

HEAD = [
    (F(0), pt(0, 0)),
    (F(15, 100), ia_pt),
    (F(30, 100), pt(1, 0)),
    (F(40, 100), a_pt),
    (F(50, 100), R_pt),
]
ORIGINAL = HEAD + [
    (F(60, 100), pt(0, 1)),
    (F(70, 100), iR_pt),
    (F(80, 100), pt(-3, 3)),
    (F(90, 100), pt(3, 3)),
    (F(95, 100), pt(3, F(-1, 10))),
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

def analyze(name, verts, interior_winding, expect_crossings):
    print(f"=== {name}")
    segs = []
    for i in range(len(verts)):
        t0, p0 = verts[i]
        t1, p1 = verts[(i + 1) % len(verts)]
        if i == len(verts) - 1: t1 = F(1)
        segs.append((t0, t1, p0, p1))

    def gamma_at(t):
        for t0, t1, p0, p1 in segs:
            if t0 <= t <= t1:
                u = Q3((t - t0) / (t1 - t0))
                return padd(p0, pmul(psub(p1, p0), u))
        raise ValueError(t)

    def gamma_q3(t):
        q = math.floor(t.approx() + 1e-9)
        f = t - q
        for t0, t1, p0, p1 in segs:
            if Q3(t0) <= f <= Q3(t1):
                u = (f - t0) / Q3(t1 - t0)
                return padd(p0, pmul(psub(p1, p0), u))
        raise ValueError(t)

    def winding(ptq):
        w = 0
        for t0, t1, p0, p1 in segs:
            y0, y1 = p0[1] - ptq[1], p1[1] - ptq[1]
            if (y0.sign() > 0) == (y1.sign() > 0):
                continue
            xc = p0[0] + (p1[0] - p0[0]) * (-y0) / (y1 - y0)
            if ptq[0] < xc:
                w += 1 if y1.sign() > 0 else -1
        return w

    # simplicity
    bad = []
    n = len(segs)
    for i, j in itertools.combinations(range(n), 2):
        if abs(i - j) <= 1 or {i, j} == {0, n - 1}:
            continue
        if seg_int_params(segs[i][2], segs[i][3],
                          segs[j][2], segs[j][3]) is not None:
            bad.append((i, j))
    print("nonadjacent intersections:", bad)
    assert not bad

    def contacts(lo, hi, fun):
        hits = set()
        for t0, t1, p0, p1 in segs:
            aa, bb = max(t0, lo), min(t1, hi)
            if aa >= bb: continue
            qa, qb = fun(gamma_at(aa)), fun(gamma_at(bb))
            if qa == qb: continue
            for u0, u1, q0, q1 in segs:
                r = seg_int_params(qa, qb, q0, q1)
                if r and r != "coll":
                    u, v = r
                    hits.add((Q3(aa) + u * Q3(bb - aa),
                              Q3(u0) + v * Q3(u1 - u0)))
                elif r == "coll":
                    hits.add(("coll", aa, bb, u0, u1))
        return hits

    left = contacts(F(30, 100), F(50, 100), rot)
    right = contacts(F(60, 100), F(70, 100), rotm)
    print("left contacts:", sorted(left, key=str))
    print("right contacts:", sorted(right, key=str))
    assert left == {(Q3(F(3, 10)), Q3(F(3, 5))),
                    (Q3(F(2, 5)), Q3(F(3, 20))),
                    (Q3(F(1, 2)), Q3(F(7, 10)))}
    assert right == {(Q3(F(3, 5)), Q3(F(3, 10))),
                     (Q3(F(7, 10)), Q3(F(1, 2)))}

    print("winding P, PR, (1+i)a:",
          winding(P_pt), winding(PR_pt), winding(pred_t0))
    assert winding(P_pt) == interior_winding
    assert winding(PR_pt) == interior_winding

    for arc, lo, hi in [("r-c", F(1, 2), F(3, 5)),
                        ("c-r+1", F(3, 5), F(3, 2))]:
        hits = []
        for t0, t1, p0, p1 in segs:
            for sh in (0, 1):
                aa, bb = max(t0 + sh, lo), min(t1 + sh, hi)
                if aa >= bb: continue
                r = seg_int_params(gamma_at(aa % 1), gamma_at(bb % 1),
                                   P_pt, PR_pt)
                if r is not None:
                    hits.append((aa, bb))
        print("P-PR crossings", arc, len(hits))
        assert len(hits) == expect_crossings[arc]

    # phi turn, numerical float argument tracking (labelled numerical)
    def phi_turn(lo, hi, steps=20000):
        tot, prev = 0.0, None
        Pf = (1.0, 1.0)
        PRf = (PR_pt[0].approx(), PR_pt[1].approx())
        for k in range(steps + 1):
            t = lo + (hi - lo) * k / steps
            z = gamma_q3(Q3(F(t).limit_denominator(10 ** 6)))
            zf = (z[0].approx(), z[1].approx())
            cr = (zf[0] - Pf[0] + 1j * (zf[1] - Pf[1])) * \
                 ((zf[0] - PRf[0]) - 1j * (zf[1] - PRf[1]))
            ang = math.atan2(cr.imag, cr.real)
            if prev is not None:
                d = ang - prev
                while d > math.pi: d -= 2 * math.pi
                while d < -math.pi: d += 2 * math.pi
                tot += d
            prev = ang
        return tot / (2 * math.pi)
    print("phi turn r-c (numerical):", round(phi_turn(0.5, 0.6), 4),
          "c-r+1:", round(phi_turn(0.6, 1.5), 4))

    # ---- parent locus enumeration ----
    ES = []
    for sh in (-1, 0, 1):
        for t0, t1, p0, p1 in segs:
            ES.append((t0 + sh, t1 + sh, p0, p1))

    def solve_piece(sp, sx, sy):
        Ap, up = sp[2], psub(sp[3], sp[2])
        Ax, ux = sx[2], psub(sx[3], sx[2])
        Ay, uy = sy[2], psub(sy[3], sy[2])
        cols = [padd(pmul(up, Q3(-1)), rot(up)),
                pmul(rot(ux), Q3(-1)), uy]
        rhs = pmul(psub(psub(Ay, Ap), rot(psub(Ax, Ap))), Q3(-1))
        M = [[cols[0][0], cols[1][0], cols[2][0]],
             [cols[0][1], cols[1][1], cols[2][1]]]
        nv = [M[0][1] * M[1][2] - M[0][2] * M[1][1],
              M[0][2] * M[1][0] - M[0][0] * M[1][2],
              M[0][0] * M[1][1] - M[0][1] * M[1][0]]
        if all(v.sign() == 0 for v in nv):
            return None
        z0 = None
        for i, j in [(0, 1), (0, 2), (1, 2)]:
            det = M[0][i] * M[1][j] - M[0][j] * M[1][i]
            if det.sign() != 0:
                z0 = [ZERO, ZERO, ZERO]
                z0[i] = (rhs[0] * M[1][j] - rhs[1] * M[0][j]) / det
                z0[j] = (M[0][i] * rhs[1] - M[1][i] * rhs[0]) / det
                break
        cons = []
        for k in range(3):
            e = [ZERO, ZERO, ZERO]; e[k] = ONE
            cons.append((e, ONE))
            cons.append(([-x for x in e], ZERO))
        cp, dp = Q3(sp[1] - sp[0]), Q3(sp[0])
        cx, dx = Q3(sx[1] - sx[0]), Q3(sx[0])
        cy, dy = Q3(sy[1] - sy[0]), Q3(sy[0])
        cons.append(([cp, -cx, ZERO], dx - dp))
        cons.append(([ZERO, cx, -cy], dy - dx))
        cons.append(([-cp, ZERO, cy], dp + 1 - dy))
        cons.append(([cp, ZERO, ZERO], Q3(F(3, 5)) - dp))
        cons.append(([-cp, ZERO, ZERO], dp + Q3(F(3, 5))))
        lo_t = hi_t = None
        for c, rhs2 in cons:
            denom = sum((c[k] * nv[k] for k in range(3)), ZERO)
            const = sum((c[k] * z0[k] for k in range(3)), ZERO)
            if denom.sign() == 0:
                if const > rhs2:
                    return None
                continue
            tt = (rhs2 - const) / denom
            if denom.sign() > 0:
                hi_t = tt if hi_t is None or tt < hi_t else hi_t
            else:
                lo_t = tt if lo_t is None or tt > lo_t else lo_t
        if lo_t is None or hi_t is None or hi_t < lo_t:
            return None
        def triple(t):
            a_, x_, b_ = (z0[k] + t * nv[k] for k in range(3))
            return (dx + cx * x_, dy + cy * b_, dp + cp * a_)
        e0, e1 = triple(lo_t), triple(hi_t)
        return None if e0 == e1 else (e0, e1)

    def pred_of(tr):
        return psub(padd(gamma_q3(tr[0]), gamma_q3(tr[1])), gamma_q3(tr[2]))

    pieces = []
    for sp, sx, sy in itertools.product(ES, repeat=3):
        if not (sp[0] < sx[1] and sx[0] < sy[1] and sy[0] < sp[1] + 1):
            continue
        r = solve_piece(sp, sx, sy)
        if r is None:
            continue
        e0, e1 = r
        q0, q1 = pred_of(e0), pred_of(e1)
        crit = {ZERO, ONE}
        for t0, t1, p0, p1 in segs:
            rr = seg_int_params(q0, q1, p0, p1)
            if rr and rr != "coll":
                crit.add(rr[0])
        for (i, j, off) in [(2, 0, ZERO), (0, 1, ZERO), (1, 2, ONE)]:
            d0 = e0[i] - e0[j] - off
            d1 = e1[i] - e1[j] - off
            if (d1 - d0).sign() != 0:
                u = -d0 / (d1 - d0)
                if ZERO < u < ONE:
                    crit.add(u)
        crit = sorted(crit)
        for ua, ub in zip(crit, crit[1:]):
            if ua == ub:
                continue
            def at(u):
                return tuple(e0[k] + u * (e1[k] - e0[k]) for k in range(3))
            mid = at((ua + ub) / 2)
            if not (mid[2] < mid[0] < mid[1] and mid[1] < mid[2] + 1):
                continue
            if winding(pred_of(mid)) != interior_winding:
                continue
            pieces.append((at(ua), at(ub)))
    print("pred-interior locus subpieces:", len(pieces))

    parent = list(range(len(pieces)))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    def union(a, b):
        a, b = find(a), find(b)
        if a != b: parent[a] = b

    def point_on_piece(ptq, e0, e1):
        d = tuple(e1[k] - e0[k] for k in range(3))
        cr = [d[1] * (ptq[2] - e0[2]) - d[2] * (ptq[1] - e0[1]),
              d[2] * (ptq[0] - e0[0]) - d[0] * (ptq[2] - e0[2]),
              d[0] * (ptq[1] - e0[1]) - d[1] * (ptq[0] - e0[0])]
        if any(c.sign() != 0 for c in cr):
            return False
        for k in range(3):
            lo, hi = (e0[k], e1[k]) if e0[k] <= e1[k] else (e1[k], e0[k])
            if ptq[k] < lo or hi < ptq[k]:
                return False
        return True

    valid_cache = {}
    def valid_point(tr):
        if tr in valid_cache:
            return valid_cache[tr]
        ok = tr[2] < tr[0] < tr[1] and tr[1] < tr[2] + 1
        if ok:
            q = pred_of(tr)
            for t0, t1, p0, p1 in segs:
                if cross2(psub(q, p0), psub(p1, p0)).sign() == 0:
                    lo_x, hi_x = (p0[0], p1[0]) if p0[0] <= p1[0] \
                        else (p1[0], p0[0])
                    lo_y, hi_y = (p0[1], p1[1]) if p0[1] <= p1[1] \
                        else (p1[1], p0[1])
                    if lo_x <= q[0] <= hi_x and lo_y <= q[1] <= hi_y:
                        ok = False
                        break
            ok = ok and winding(q) == interior_winding
        valid_cache[tr] = ok
        return ok

    for i, j in itertools.combinations(range(len(pieces)), 2):
        ei, ej = pieces[i], pieces[j]
        for ptq in (ei[0], ei[1]):
            if point_on_piece(ptq, *ej) and valid_point(ptq):
                union(i, j)
        for ptq in (ej[0], ej[1]):
            if point_on_piece(ptq, *ei) and valid_point(ptq):
                union(i, j)

    comps = {}
    for i in range(len(pieces)):
        comps.setdefault(find(i), []).append(i)
    L = (Q3(F(3, 10)), Q3(F(3, 5)), ZERO)
    Rr = (Q3(F(1, 2)), Q3(F(7, 10)), ZERO)
    def comps_of(target):
        return {find(i) for i, (e0, e1) in enumerate(pieces)
                if point_on_piece(target, e0, e1)}
    lc, rc = comps_of(L), comps_of(Rr)
    print("component sizes (largest):",
          sorted((len(v) for v in comps.values()), reverse=True)[:8])
    print("L component sizes:", [len(comps[c]) for c in lc],
          "Rr component sizes:", [len(comps[c]) for c in rc],
          "joined:", bool(lc & rc))
    Lset = {pieces[i][k] for c in lc for i in comps[c] for k in (0, 1)}
    Rset = {pieces[i][k] for c in rc for i in comps[c] for k in (0, 1)}
    print("shared closure endpoints L/Rr components:", Lset & Rset)
    return lc, rc, pieces, comps, find

lc, rc, pieces, comps, find = analyze(
    "original", ORIGINAL, -1, {"r-c": 0, "c-r+1": 0})
assert not (lc & rc)
lc2, rc2, *_ = analyze("split-lobe", SPLIT_LOBE, 1,
                       {"r-c": 1, "c-r+1": 1})
assert not (lc2 & rc2)
M_pt = (F(65, 100), pt(Q3(F(-1, 40), F(-1, 4)), Q3(F(3, 4), F(1, 40))))
BULGE = ORIGINAL[:6] + [M_pt] + ORIGINAL[6:]
lc3, rc3, *_ = analyze("original+bulge", BULGE, -1,
                       {"r-c": 0, "c-r+1": 0})
assert lc3 & rc3
