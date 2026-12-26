#!/usr/bin/env python3
"""Pass 50: tentacle phi-excursion realization / exclusion.

Float exploration (not exact arithmetic, not a Lean proof).
Two parts:

1. Wing-loop winding numbers wingWindRight/Left at the
   eight points +-P, +-iP, +-PR, +-iPR for split-lobe
   (wing vertex moved), the best hill-climb candidate,
   and the dumbbell assembly, verifying numerically the
   coupling formulas alpha - beta^(i) = wR(P) - wR(PR),
   beta - alpha^(+i) = wL(P) - wL(PR), and the rotation
   identity wL(Z) = -wR(-iZ) formalized in
   SquarePeg/TentacleWinding.lean.

2. Finger (tentacle) detours on the best candidate: a
   right-wing finger loop around i(PR) realizes the
   excursion beta^(i) = 3/4 admissibly (simple, NoExtra
   contacts endpoint-only, predictions interior, gap
   crossings 1/1) but the locus is unjoined, halves
   unjoined; the matching left-wing finger around PR
   realizes alpha = 3/4 simply but makes PR exterior
   with extra contacts on both wings; the compensated
   pair is simple with fat equality alpha = beta^(i)
   = 3/4 yet PR exterior and contacts extra.  Excursion
   on one side is cheap; excursion with interiority,
   NoExtra, and joining simultaneously was not obtained.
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


def arc_change(verts, lo, hi, fun):
    """Argument change in turns of fun(gamma(t)), t in [lo,hi]."""
    segs = ds.make_segs(verts)
    total, prev = 0.0, None
    for i in range(4001):
        t = lo + (hi - lo) * i / 4000
        z = fun(complex(*ds.gamma_at(segs, t)))
        a = cmath.phase(z)
        if prev is not None:
            d = a - prev
            while d > math.pi:
                d -= 2 * math.pi
            while d < -math.pi:
                d += 2 * math.pi
            total += d
        prev = a
    return total / (2 * math.pi)


def increment(verts, lo, hi, q1, q2):
    return arc_change(verts, lo, hi,
                      lambda z: (z - q1) * (z - q2).conjugate())


def increments(v):
    return (increment(v, .3, .5, P, PR),
            increment(v, .6, .7, P, PR),
            increment(v, .6, .7, 1j * P, 1j * PR),
            increment(v, .3, .5, -1j * P, -1j * PR),
            increment(v, .5, .6, P, PR))


def wing_wind_right(v, Z):
    return (arc_change(v, .3, .5, lambda z: z - Z)
            - arc_change(v, .6, .7, lambda z: -1j * z - Z))


def wing_wind_left(v, Z):
    return (arc_change(v, .6, .7, lambda z: z - Z)
            - arc_change(v, .3, .5, lambda z: 1j * z - Z))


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

split = list(ds.SPLIT)
split[3] = (.40, (0.45, 0.35))

dumbbell = build(gap=[(.2, 1.9), (-.6, 1.9), (-.9, 1.3)],
                 far=[(-2.2, .5), (-2.2, -1.5), (-.5, -1.5)],
                 db=[(.5, -.8)],
                 left=[(1.6, .7), (1.6, 1.5), (1.2, 1.1)],
                 right=[(.3, .2), (1.8, .2), (1.8, 1.6), (.2, 1.25),
                        (-.6, 1.15), (-1.6, 1.4), (-1.6, .2)])

POINTS = [('P', P), ('PR', PR), ('iP', 1j * P), ('iPR', 1j * PR),
          ('-iP', -1j * P), ('-iPR', -1j * PR),
          ('-P', -P), ('-PR', -PR)]

for name, v in [('split-moved', split), ('best', best),
                ('dumbbell', dumbbell)]:
    al, be, bi, ai, gap = increments(v)
    wR = {nm: wing_wind_right(v, Z) for nm, Z in POINTS}
    wL = {nm: wing_wind_left(v, Z) for nm, Z in POINTS}
    print(f"{name}: alpha={al:.3f} beta={be:.3f} beta_i={bi:.3f} "
          f"alpha_pi={ai:.3f} gap={gap:.3f} cheap={ds.cheap_ok(v)}")
    print("  wR", {nm: round(wR[nm], 3) for nm, _ in POINTS})
    print("  wL", {nm: round(wL[nm], 3) for nm, _ in POINTS})
    # coupling formulas and rotation identity (float tolerance)
    assert abs((al - bi) - (wR['P'] - wR['PR'])) < 2e-3
    assert abs((be - ai) - (wL['P'] - wL['PR'])) < 2e-3
    for nm, Z in POINTS:
        assert abs(wL[nm] + wing_wind_right(v, -1j * Z)) < 2e-3
    # winding values are (near-)integers at these points
    for w in list(wR.values()) + list(wL.values()):
        assert abs(w - round(w)) < 2e-3


def detour(verts, seg_idx, u, Z, rad, direction, width=0.03,
           nloop=24):
    """Insert a finger loop around Z into segment seg_idx."""
    n = len(verts)
    t0, p0 = verts[seg_idx]
    t1, p1 = verts[(seg_idx + 1) % n]
    if seg_idx == n - 1:
        t1 = 1.0
    p0c, p1c = complex(*p0), complex(*p1)
    A = p0c + (p1c - p0c) * (u - width)
    B = p0c + (p1c - p0c) * (u + width)
    th0 = cmath.phase((A + B) / 2 - Z)
    T1 = Z + rad * cmath.exp(1j * (th0 + direction * 0.35))
    T2 = Z + rad * cmath.exp(1j * (th0 - direction * 0.35))
    pts = [A, T1]
    for i in range(1, nloop):
        ang = th0 + direction * 0.35 \
            + direction * (2 * math.pi - 0.7) * i / nloop
        pts.append(Z + rad * cmath.exp(1j * ang))
    pts += [T2, B]
    new = []
    for i, z in enumerate(pts):
        tt = t0 + (t1 - t0) * (u - width
                               + 2 * width * i / (len(pts) - 1))
        new.append((tt, (z.real, z.imag)))
    return verts[:seg_idx + 1] + new + verts[seg_idx + 1:]


def detour_t(verts, tmid, Z, rad, direction, u=0.5):
    n = len(verts)
    for i in range(n):
        t0 = verts[i][0]
        t1 = verts[(i + 1) % n][0] if i + 1 < n else 1.0
        if t0 <= tmid < t1:
            return detour(verts, i, u, Z, rad, direction)
    raise ValueError(tmid)


def report(name, v):
    segs = ds.make_segs(v)
    simple = len(ds.simple(segs)) == 0
    w = (ds.winding(segs, (1, 1)),
         ds.winding(segs, (PR.real, PR.imag)))
    rot = lambda q: np.array([-q[1], q[0]])
    rotm = lambda q: np.array([q[1], -q[0]])
    lc = ds.contacts(segs, .3, .5, rot)
    rc = ds.contacts(segs, .6, .7, rotm)
    inc = [round(x, 3) for x in increments(v)]
    print(f"{name}: simple={simple} windP,PR={w} inc={inc} "
          f"cheap={ds.cheap_ok(v)} contacts L/R="
          f"{len(lc)}/{len(rc)}")
    return simple, w, inc


# Right-wing finger around i(PR), clockwise: beta^(i) excursion.
v_r = detour(best, 8, 0.5, 1j * PR, 0.08, -1)
simple, w, inc = report("right finger iPR", v_r)
assert simple and w == (1, 1) and abs(inc[2] - 0.75) < 2e-3
assert ds.cheap_ok(v_r)
r = ds.analyze(v_r, ds.marks, 1, verbose=False)
print("right finger joined", r["joined"], "halves", r["halves"],
      "pieces", r["pieces"])
assert not r["joined"] and r["halves"] == (False, False)

# Left-wing finger around PR, clockwise: alpha excursion.
v_l = detour_t(best, 0.45, PR, 0.08, -1)
simple, w, inc = report("left finger PR", v_l)
assert simple and w == (1, 0) and abs(inc[0] - 0.75) < 2e-3
assert not ds.cheap_ok(v_l)

# Compensated pair: fat equality, still inadmissible.
v_both = detour_t(v_l, 0.65, 1j * P, 0.08, 1)
simple, w, inc = report("left PR + right iP", v_both)
assert simple and w == (1, 0)
assert abs(inc[0] - 0.75) < 2e-3 and abs(inc[2] - 0.75) < 2e-3
assert not ds.cheap_ok(v_both)

print("all checks reproduced")
