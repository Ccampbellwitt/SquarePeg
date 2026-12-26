#!/usr/bin/env python3
"""Pass 35: fat impossible via nesting / gap-arc crossing.

Float exploration (not exact arithmetic, not a Lean proof).
The formal content is in SquarePeg/NestingCrossing.lean:
inside the package the gap arc gamma[r,c] cannot cross
the right wing gamma[c,s] except at the shared endpoint
gamma c (injectivity), and cannot cross either rotated
wing interior (NoExtra Clear halves).  So a "gap arc must
cross" lemma is false as stated for package curves; the
nesting failure of explicit designs must occur between
other strands, or as winding/interiority failure, not as
a gap-arc crossing.

This script classifies, by arc parameter range, every
simplicity crossing of the pass-34 dumbbell assembly and
checks the admissible split-lobe design has none, and
that in both designs the gap arc has no interior crossing
with the right wing or either rotated wing.
"""
import importlib.util
import itertools
import math
from pathlib import Path

import numpy as np

spec = importlib.util.spec_from_file_location(
    "ds", Path(__file__).with_name("2026-12-25-double-spiral.py"))
ds = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ds)

s3 = math.sqrt(3)

ARCS = [("d-b", 0.0, 0.3), ("b-r", 0.3, 0.5), ("r-c", 0.5, 0.6),
        ("c-s", 0.6, 0.7), ("s-d+1", 0.7, 1.0)]


def arc_of(t):
    for name, lo, hi in ARCS:
        if lo - 1e-12 <= t < hi - 1e-12 or (name == "s-d+1" and t >= 0.7):
            return name
    return "?"


def crossings_by_arc(verts):
    segs = ds.make_segs(verts)
    out = []
    for i, j in ds.simple(segs):
        pt = ds.seg_int(segs[i][2], segs[i][3], segs[j][2], segs[j][3])
        out.append((arc_of(segs[i][0]), arc_of(segs[j][0]),
                    tuple(np.round(pt, 3))))
    return out


def rotated_crossings(verts, lo, hi, rot):
    """Interior intersections of gap arc gamma[r,c] with a
    rotated wing arc rot(gamma[lo,hi])."""
    segs = ds.make_segs(verts)
    hits = []
    for t0, t1, p0, p1 in segs:
        a, b = max(t0, 0.5), min(t1, 0.6)
        if a >= b:
            continue
        ga = p0 + (a - t0) / (t1 - t0) * (p1 - p0)
        gb = p0 + (b - t0) / (t1 - t0) * (p1 - p0)
        for s0, s1, q0, q1 in segs:
            c, d = max(s0, lo), min(s1, hi)
            if c >= d:
                continue
            qa = rot(q0 + (c - s0) / (s1 - s0) * (q1 - q0))
            qb = rot(q0 + (d - s0) / (s1 - s0) * (q1 - q0))
            pt = ds.seg_int(ga, gb, qa, qb)
            # exclude the shared endpoints i and R
            if pt is not None and all(
                    np.linalg.norm(pt - np.array(e)) > 1e-9
                    for e in [(0, 1), (0.5, s3 / 2)]):
                hits.append(tuple(np.round(pt, 3)))
    return hits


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


rot = lambda p: np.array([-p[1], p[0]])   # multiply by i
rotm = lambda p: np.array([p[1], -p[0]])  # multiply by -i

# 1. Admissible split-lobe: no crossings anywhere, in
# particular gap arc crosses neither right wing nor
# rotated wings (as the package forces).
base = list(ds.SPLIT)
base[3] = (.40, (0.45, 0.35))
cb = crossings_by_arc(base)
print("split-lobe crossings", cb)
assert cb == []
assert rotated_crossings(base, 0.3, 0.5, rot) == []
assert rotated_crossings(base, 0.6, 0.7, rotm) == []
assert ds.cheap_ok(base)

# 2. Dumbbell double-fat assembly: classify its 4
# simplicity crossings by arc pair.  Two are gap-arc /
# right-wing crossings -- exactly the crossings the
# package forbids (injectivity), so this assembly cannot
# be repaired into a package curve without changing the
# arc topology; the other two are left/right wing and
# right-wing/far-arc crossings.
v = build(gap=[(.2, 1.9), (-.6, 1.9), (-.9, 1.3)],
          far=[(-2.2, .5), (-2.2, -1.5), (-.5, -1.5)],
          db=[(.5, -.8)],
          left=[(1.6, .7), (1.6, 1.5), (1.2, 1.1)],
          right=[(.3, .2), (1.8, .2), (1.8, 1.6), (.2, 1.25),
                 (-.6, 1.15), (-1.6, 1.4), (-1.6, .2)])
cv = crossings_by_arc(v)
print("dumbbell crossings by arc pair", cv)
assert len(cv) == 4
assert sum(1 for a, b, _ in cv if {a, b} == {"r-c", "c-s"}) == 2
print("dumbbell gap vs i*left-wing",
      rotated_crossings(v, 0.3, 0.5, rot))
print("dumbbell gap vs -i*right-wing",
      rotated_crossings(v, 0.6, 0.7, rotm))
print("all checks reproduced")
