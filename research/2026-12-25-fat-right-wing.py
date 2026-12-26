#!/usr/bin/env python3
"""Pass 34: fat right-wing polygon.

Float exploration (not exact arithmetic, not a Lean proof).
The sheet-separation mechanism is formalized in
SquarePeg/FatRightWing.lean; this script records the
design-side evidence.

Findings checked here:
1. The split-lobe design (wing vertex moved to
   (0.45, 0.35), removing the interior contact) already
   satisfies the fat equality beta^(i) = alpha = -1/4
   (and beta = alpha^(+i) = 1/4), with gap crossings
   1/1, interior predictions, endpoint-only contacts --
   yet T-joining fails.  Coupling zero is necessary,
   not sufficient.
2. A dumbbell right wing with double-fat increments
   alpha = beta^(i) = 3/4, beta = 5/4 exists as an arc,
   but assembling it into a full polygon fails nesting:
   simplicity crossings, interior rotated contacts, and
   P*R leaving the interior.
3. Bottleneck-guided search (recorded, not rerun here:
   800 random perturbations of split-lobe, 129
   admissible, best bottleneck 0.0107; hill-climbing
   rounds 167 + 161 admissible, best 0.0005; further
   rounds 229 + 173 admissible, best 0.00013) found no
   T-joining admissible candidate.  The best candidate,
   embedded below and re-analyzed here, has bottleneck
   ~0.00013: its direct locus route's prediction segment
   grazes a far-arc strand, and joining fails.  The
   bottleneck decreases toward 0 without attaining it in
   this design family -- search evidence only.
"""
import cmath
import heapq
import importlib.util
import math
from collections import defaultdict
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


def increment(verts, lo, hi, q1, q2):
    segs = ds.make_segs(verts)
    total, prev = 0.0, None
    for i in range(4001):
        t = lo + (hi - lo) * i / 4000
        z = complex(*ds.gamma_at(segs, t))
        a = cmath.phase((z - q1) * (z - q2).conjugate())
        if prev is not None:
            d = a - prev
            while d > math.pi:
                d -= 2 * math.pi
            while d < -math.pi:
                d += 2 * math.pi
            total += d
        prev = a
    return total / (2 * math.pi)


def increments(verts):
    return (increment(verts, .3, .5, P, PR),
            increment(verts, .6, .7, P, PR),
            increment(verts, .6, .7, 1j * P, 1j * PR),
            increment(verts, .3, .5, -1j * P, -1j * PR),
            increment(verts, .5, .6, P, PR))


def piece_cost(segs, e0, e1, iw=1):
    q0, q1 = ds.pred(segs, e0), ds.pred(segs, e1)
    cuts = [0.0, 1.0]
    for _, _, r0, r1 in segs:
        pt = ds.seg_int(q0, q1, r0, r1)
        if pt is not None:
            d = q1 - q0
            if np.dot(d, d) > 1e-18:
                u = np.dot(pt - q0, d) / np.dot(d, d)
                if 0 < u < 1:
                    cuts.append(u)
    worst = -1e18
    for a, b in zip(sorted(cuts), sorted(cuts)[1:]):
        for u in (a, (a + b) / 2, b):
            q = q0 + u * (q1 - q0)
            dep = ds.dist_boundary(segs, q)
            if ds.winding(segs, tuple(q)) != iw:
                dep = -dep
            worst = max(worst, -dep)
    return worst


def bottleneck(verts, iw=1):
    """Min over locus routes L->Rr of max prediction
    exterior depth; <= 0 iff a joining route exists in
    this float enumeration."""
    segs = ds.make_segs(verts)
    pcs = ds.pieces(segs, -0.6, 0.6)
    costs = [piece_cost(segs, e0, e1, iw) for e0, e1 in pcs]

    def on(pt, e0, e1):
        d = e1 - e0
        if np.dot(d, d) < 1e-18:
            return np.linalg.norm(pt - e0) < 1e-7
        u = np.dot(pt - e0, d) / np.dot(d, d)
        return -1e-7 <= u <= 1 + 1e-7 and \
            np.linalg.norm(pt - (e0 + u * d)) < 1e-7

    buckets = defaultdict(list)
    for i, (e0, e1) in enumerate(pcs):
        for e in (e0, e1):
            key = tuple(np.round(e / 0.02).astype(int))
            for dx in (-1, 0, 1):
                for dy in (-1, 0, 1):
                    for dz in (-1, 0, 1):
                        buckets[(key[0] + dx, key[1] + dy,
                                 key[2] + dz)].append(i)
    adj = defaultdict(list)
    for i, (e0, e1) in enumerate(pcs):
        cand = set()
        for e in (e0, e1):
            cand.update(buckets[tuple(np.round(e / 0.02).astype(int))])
        for j in cand:
            if j <= i:
                continue
            if any(on(pt, *pcs[j]) for pt in pcs[i]) or \
               any(on(pt, *pcs[i]) for pt in pcs[j]):
                adj[i].append(j)
                adj[j].append(i)
    starts = [i for i, (e0, e1) in enumerate(pcs)
              if on(np.array([.3, .6, 0.]), e0, e1)]
    goals = {i for i, (e0, e1) in enumerate(pcs)
             if on(np.array([.5, .7, 0.]), e0, e1)}
    dist = {i: costs[i] for i in starts}
    pq = [(dist[i], i) for i in starts]
    heapq.heapify(pq)
    while pq:
        d, i = heapq.heappop(pq)
        if d > dist.get(i, 1e18):
            continue
        if i in goals:
            return d
        for j in adj[i]:
            nd = max(d, costs[j])
            if nd < dist.get(j, 1e18):
                dist[j] = nd
                heapq.heappush(pq, (nd, j))
    return None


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


# 1. Split-lobe already fat, T not joined.
base = list(ds.SPLIT)
base[3] = (.40, (0.45, 0.35))
al, be, bi, ai, gap = increments(base)
print(f"split-moved alpha={al:.4f} beta={be:.4f} "
      f"beta_i={bi:.4f} alpha_pi={ai:.4f} gap={gap:.4f}")
assert abs(al + .25) < 1e-3 and abs(bi + .25) < 1e-3
assert abs(be - .25) < 1e-3 and abs(ai - .25) < 1e-3
assert ds.cheap_ok(base)
r = ds.analyze(base, ds.marks, 1, verbose=False)
print("split-moved joined", r["joined"], "halves", r["halves"],
      "bottleneck", round(bottleneck(base), 4))
assert not r["joined"]

# 2. Dumbbell double-fat arc assembly fails nesting.
v = build(gap=[(.2, 1.9), (-.6, 1.9), (-.9, 1.3)],
          far=[(-2.2, .5), (-2.2, -1.5), (-.5, -1.5)],
          db=[(.5, -.8)],
          left=[(1.6, .7), (1.6, 1.5), (1.2, 1.1)],
          right=[(.3, .2), (1.8, .2), (1.8, 1.6), (.2, 1.25),
                 (-.6, 1.15), (-1.6, 1.4), (-1.6, .2)])
al, be, bi, ai, gap = increments(v)
segs = ds.make_segs(v)
print(f"dumbbell alpha={al:.3f} beta={be:.3f} beta_i={bi:.3f} "
      f"alpha_pi={ai:.3f} gap={gap:.3f} simplebad={ds.simple(segs)} "
      f"windP={ds.winding(segs, (1, 1))} "
      f"windPR={ds.winding(segs, (PR.real, PR.imag))}")
assert abs(al - .75) < 1e-3 and abs(bi - .75) < 1e-3
assert abs(be - 1.25) < 1e-3
assert ds.simple(segs) and not ds.cheap_ok(v)

# 3. Best hill-climb candidate: admissible, bottleneck
# ~0.00013, still not joined.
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
al, be, bi, ai, gap = increments(best)
print(f"best alpha={al:.4f} beta={be:.4f} beta_i={bi:.4f} "
      f"alpha_pi={ai:.4f} gap={gap:.4f} cheap={ds.cheap_ok(best)}")
assert ds.cheap_ok(best)
r = ds.analyze(best, ds.marks, 1, verbose=False)
bn = bottleneck(best)
print("best joined", r["joined"], "halves", r["halves"],
      "pieces", r["pieces"], "bottleneck", round(bn, 5))
assert not r["joined"] and 0 < bn < 0.001
print("all checks reproduced")
