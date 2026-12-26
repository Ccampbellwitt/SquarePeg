#!/usr/bin/env python3
"""Pass 36: common-winding pocket / contact-order lemma.

Float exploration (not exact arithmetic, not a Lean proof).
For each design from passes 33-34 (split-lobe moved,
dumbbell double-fat assembly, best hill-climb candidate)
this computes, on the prediction segment P--P*R:

* every polygon contact, with segment parameter tau in
  (0,1) and the arc parameter t of the contacting strand
  (gap arc t in (r,c)=(.5,.6), far arc t in (c,r+1));
* the winding sign of the polygon along the segment
  between consecutive contacts (the rho sign pattern);
* the common winding of each wing loop
  J_R = gamma[b,r] + reverse(-i gamma[c,s]) and
  J_L = gamma[c,s] + reverse(i gamma[b,r])
  around P and around P*R (equal iff coupling zero;
  the common value w is the pocket winding).

Findings are recorded in the pass-36 research note.
"""
import cmath
import importlib.util
import math
from pathlib import Path

import numpy as np

spec = importlib.util.spec_from_file_location(
    "ds", Path(__file__).with_name("2026-12-25-double-spiral.py"))
ds = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ds)

s3 = math.sqrt(3)
R = complex(0.5, s3 / 2)
P = 1 + 1j
PR = P * R
b, r, c, s = 0.3, 0.5, 0.6, 0.7


def build(gap, far, db, left, right):
    v = [(0, (0, 0))]
    for i, pt in enumerate(db):
        v.append((.3 * (i + 1) / (len(db) + 1), pt))
    v.append((.3, (1, 0)))
    for i, pt in enumerate(left):
        v.append((.3 + .2 * (i + 1) / (len(left) + 1), pt))
    v.append((.5, (.5, s3 / 2)))
    for i, pt in enumerate(gap):
        v.append((.5 + .1 * (i + 1) / (len(gap) + 1), pt))
    v.append((.6, (0, 1)))
    for i, pt in enumerate(right):
        v.append((.6 + .1 * (i + 1) / (len(right) + 1), pt))
    v.append((.7, (-s3 / 2, .5)))
    for i, pt in enumerate(far):
        v.append((.7 + .3 * (i + 1) / (len(far) + 1), pt))
    return v


def segment_contacts(segs):
    """Contacts of polygon with open segment P--PR:
    list of (tau, t_arc) sorted by tau."""
    p0 = np.array([P.real, P.imag])
    p1 = np.array([PR.real, PR.imag])
    d = p1 - p0
    out = []
    for t0, t1, q0, q1 in segs:
        pt = ds.seg_int(p0, p1, q0, q1)
        if pt is None:
            continue
        tau = np.dot(pt - p0, d) / np.dot(d, d)
        if not (1e-9 < tau < 1 - 1e-9):
            continue
        e = q1 - q0
        u = np.dot(pt - q0, e) / max(np.dot(e, e), 1e-18)
        out.append((tau, t0 + u * (t1 - t0)))
    out.sort()
    ded = []
    for tau, t in out:
        if not ded or abs(tau - ded[-1][0]) > 1e-7:
            ded.append((tau, t))
    return ded


def segment_signs(segs, contacts):
    """Winding of polygon at segment midpoints between
    consecutive contact taus (rho sign pattern)."""
    taus = [0.0] + [tau for tau, _ in contacts] + [1.0]
    signs = []
    for a, bb in zip(taus, taus[1:]):
        tau = (a + bb) / 2
        q = P + tau * (PR - P)
        signs.append(ds.winding(segs, (q.real, q.imag)))
    return signs


def loop_winding(pts, q):
    total, prev = 0.0, None
    for z in pts + pts[:1]:
        a = cmath.phase(z - q)
        if prev is not None:
            dd = a - prev
            while dd > math.pi:
                dd -= 2 * math.pi
            while dd < -math.pi:
                dd += 2 * math.pi
            total += dd
        prev = a
    return total / (2 * math.pi)


def wing_loop_windings(segs):
    def arc(lo, hi, f=lambda z: z):
        return [f(complex(*ds.gamma_at(segs, lo + (hi - lo) * i / 2000)))
                for i in range(2001)]
    jr = arc(b, r) + list(reversed(arc(c, s, lambda z: -1j * z)))
    jl = arc(c, s) + list(reversed(arc(b, r, lambda z: 1j * z)))
    return ((loop_winding(jr, P), loop_winding(jr, PR)),
            (loop_winding(jl, P), loop_winding(jl, PR)))


def report(name, verts):
    segs = ds.make_segs(verts)
    contacts = segment_contacts(segs)
    signs = segment_signs(segs, contacts)
    (wrp, wrpr), (wlp, wlpr) = wing_loop_windings(segs)
    gap = [tau for tau, t in contacts if r < t < c]
    far = [tau for tau, t in contacts if c < t < r + 1]
    print(f"{name}: simplebad={len(ds.simple(segs))} "
          f"cheap={ds.cheap_ok(verts)}")
    print(f"  contacts (tau,t): "
          f"{[(round(tau,4), round(t,4)) for tau,t in contacts]}")
    print(f"  segment winding signs: {signs}")
    print(f"  gap taus={ [round(x,4) for x in gap] } "
          f"far taus={ [round(x,4) for x in far] }")
    print(f"  J_R wind P={wrp:.3f} PR={wrpr:.3f} | "
          f"J_L wind P={wlp:.3f} PR={wlpr:.3f}")
    return contacts, signs, (wrp, wrpr, wlp, wlpr)


# 1. Split-lobe moved: fat equality, gap holds, T unjoined.
base = list(ds.SPLIT)
base[3] = (.40, (0.45, 0.35))
contacts, signs, w = report("split-moved", base)
assert ds.cheap_ok(base)
# common winding zero on both loops (coupling zero, w=0):
assert all(abs(x) < 0.01 for x in w), w

# 2. Dumbbell double-fat assembly: nesting fails.
v = build(gap=[(.2, 1.9), (-.6, 1.9), (-.9, 1.3)],
          far=[(-2.2, .5), (-2.2, -1.5), (-.5, -1.5)],
          db=[(.5, -.8)],
          left=[(1.6, .7), (1.6, 1.5), (1.2, 1.1)],
          right=[(.3, .2), (1.8, .2), (1.8, 1.6), (.2, 1.25),
                 (-.6, 1.15), (-1.6, 1.4), (-1.6, .2)])
report("dumbbell", v)
assert ds.simple(ds.make_segs(v)) and not ds.cheap_ok(v)

# 3. Best hill-climb candidate: admissible, bottleneck
# ~0.00013, halves unjoined, T unjoined.
best = [(0, (0, 0)),
        (0.15, (-0.25442348684414, 0.5605078715471853)),
        (0.3, (1, 0)),
        (0.4, (0.8732877680931228, 0.5990802476273602)),
        (0.5, (0.5, 0.8660254037844386)),
        (0.53, (0.6188027383669532, 1.2969990485392284)),
        (0.56, (-0.2531451277011137, 1.8160054081276427)),
        (0.58, (-0.85, 1.2)), (0.6, (0, 1)),
        (0.7, (-0.8660254037844386, 0.5)),
        (0.74, (-1.5411037705730342, 0.8114590985171386)),
        (0.78, (-1.6003039472437883, -0.5961920647585833)),
        (0.82, (-0.7036610450104641, -0.351238175913085)),
        (0.84, (0.416354785168906, -0.973889684781962)),
        (0.86, (1.538279018998272, -0.24002157496350596)),
        (0.89, (1.7226092523688215, 1.487971127423736)),
        (0.92, (0.735045725781315, 1.7153107881483798)),
        (0.94, (0.575337190243071, 1.1385350464621906)),
        (0.96, (1.0094399873405386, 0.6836833889145558)),
        (0.97, (1.0043388522240828, 0.03458504987696297)),
        (0.98, (0.9998416692575286, -0.14202599043349623))]
contacts, signs, w = report("best", best)
assert ds.cheap_ok(best)
print("all checks reproduced")
