#!/usr/bin/env python3
"""Pass 37: threaded spiral-corridor design.

Float exploration (not exact arithmetic, not a Lean proof).
The bay/pinch mechanism is formalized in
SquarePeg/SpiralCorridor.lean; this script records the
design-side evidence.

Findings checked here:
1. The best admissible candidate from pass 34 has an
   optimal locus route of just 2 pieces (the direct
   monotone route x .3->.4->.5, y .6->.656->.7, pivot
   ~0).  Its prediction segment squeezes through the
   exterior slit between two pinch strands -- the
   gap-arc initial strand t in [.50,.53] and the
   far-arc return strand t in [.92,.94] -- at exterior
   depth 0.00013.  The bottleneck is the exterior bay
   closing, not an interior corridor opening: narrowing
   the bay lowers the depth, the crossing stays
   exterior, and the limit is strands touching, a
   height-zero point at positive leg.
2. A threaded redesign reversing the contact order
   (far crossing early, gap crossing late, radially
   separated wings) fails exactly at the barrier clip:
   simplicity crossing between left wing and far return,
   an interior right contact, and both predictions
   exterior (winding 0/0), although segment crossings
   are 1/1 and left contacts endpoint-only.  A grid of
   108 corridor variants of this topology has 0
   admissible candidates.
3. Inserting corridor vertices into the best candidate's
   far arc does not change the bottleneck at all
   (0.000133...): moving the far strand away leaves the
   prediction point exterior, bounded by the gap strand.
   Gap-arc insertions worsen it.  Big east/north far-arc
   replacements lose the predictions (winding -1/0) or
   simplicity.
4. Recorded search (not rerun here): 600 perturbations
   of the threaded candidate, 0 admissible; 600
   perturbations of the best candidate, 86 admissible,
   0 joined, best bottleneck 0.00764; single-vertex
   scan of the best candidate (128 moves, 112
   admissible), none joined, best bottleneck 0.000122.

No realization was obtained: gap + NoExtra + interior
predictions + T-joining + halves unjoined remains
unrealized in every design family tried, and the
failure mode is classified -- bay closing to a square
limit, or barrier clip losing the predictions.
"""
import heapq
import importlib.util
import math
from collections import defaultdict
from multiprocessing import Pool
from pathlib import Path

import numpy as np

spec = importlib.util.spec_from_file_location(
    "ds", Path(__file__).with_name("2026-12-25-double-spiral.py"))
ds = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ds)
s3 = math.sqrt(3)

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


def piece_cost_detail(segs, e0, e1, iw=1):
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
    worst, arg = -1e18, None
    for a, b in zip(sorted(cuts), sorted(cuts)[1:]):
        for u in (a, (a + b) / 2, b):
            q = q0 + u * (q1 - q0)
            dep = ds.dist_boundary(segs, q)
            if ds.winding(segs, tuple(q)) != iw:
                dep = -dep
            if -dep > worst:
                worst, arg = -dep, (u, q.copy(), dep)
    return worst, arg, q0, q1


def route(verts):
    """Minimax locus route L -> Rr; returns bottleneck
    (<= 0 iff joining in this enumeration) and route."""
    segs = ds.make_segs(verts)
    pcs = ds.pieces(segs, -0.6, 0.6)
    costs = [piece_cost_detail(segs, e0, e1)[0]
             for e0, e1 in pcs]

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
            cand.update(
                buckets[tuple(np.round(e / 0.02).astype(int))])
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
    prev = {}
    pq = [(dist[i], i) for i in starts]
    heapq.heapify(pq)
    while pq:
        d, i = heapq.heappop(pq)
        if d > dist.get(i, 1e18):
            continue
        if i in goals:
            path = [i]
            while path[-1] in prev:
                path.append(prev[path[-1]])
            return d, list(reversed(path)), pcs, segs
        for j in adj[i]:
            nd = max(d, costs[j])
            if nd < dist.get(j, 1e18):
                dist[j] = nd
                prev[j] = i
                heapq.heappush(pq, (nd, j))
    return None, [], pcs, segs


def build(db, left, gap, right, far):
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


def threaded(fx, fy, gx, ry):
    return build(db=[(.55, -.45)],
                 left=[(.80, .22), (.66, .46), (.54, .68)],
                 gap=[(gx, 1.02), (-.28, 1.42), (-.80, 1.35)],
                 right=[(-.30, ry)],
                 far=[(-1.65, .85), (-1.55, 1.70), (1.20, 1.72),
                      (1.58, 1.18), (fx, fy), (.72, .88),
                      (.48, .52), (.18, .14)])


def trial_insert(args):
    kind, x, y = args
    v = [(t, tuple(p)) for t, p in best]
    if kind == 'far':
        v = v[:16] + [(0.93, (x, y))] + v[16:]
    elif kind == 'gap':
        v = v[:5] + [(0.515, (x, y))] + v[5:]
    else:
        v = v[:5] + [(0.515, (x, y))] + v[5:16] + \
            [(0.93, (x + 0.4, y + 0.2))] + v[16:]
    if not ds.cheap_ok(v):
        return (args, 'inadmissible')
    d, path, pcs, segs = route(v)
    r = ds.analyze(v, ds.marks, 1, verbose=False)
    return (args, d, r['joined'], r['halves'])


if __name__ == '__main__':
    # 1. Best candidate: direct route through the pinch.
    assert ds.cheap_ok(best)
    d, path, pcs, segs = route(best)
    print(f"best bottleneck {d:.6f} route pieces {len(path)}")
    assert 0 < d < 0.001 and len(path) == 2
    for i in path:
        e0, e1 = pcs[i]
        c, arg, q0, q1 = piece_cost_detail(segs, e0, e1)
        print(f" piece cost {c:.5f} triple "
              f"{np.round(e0, 3)}->{np.round(e1, 3)} "
              f"pred {np.round(q0, 3)}->{np.round(q1, 3)} "
              f"worst q={np.round(arg[1], 4)} "
              f"signeddepth={arg[2]:.5f}")
    r = ds.analyze(best, ds.marks, 1, verbose=False)
    print("best joined", r['joined'], "halves", r['halves'])
    assert not r['joined'] and r['halves'] == (False, False)

    # 2. Threaded redesign: barrier clip classification.
    child = threaded(0.88, 1.05, 0.18, 1.04)
    segs = ds.make_segs(child)
    rot = lambda q: np.array([-q[1], q[0]])
    rotm = lambda q: np.array([q[1], -q[0]])
    lc = ds.contacts(segs, .3, .5, rot)
    rc = ds.contacts(segs, .6, .7, rotm)
    cr1, _ = ds.seg_crossings(segs, .5, .6, ds.marks['P'],
                              ds.marks['PR'])
    cr2, _ = ds.seg_crossings(segs, .6, 1.5, ds.marks['P'],
                              ds.marks['PR'])
    print("threaded simplebad", ds.simple(segs),
          "wind P,PR", ds.winding(segs, (1, 1)),
          ds.winding(segs, ds.marks['PR']),
          "left contacts", [round(x, 4) for x in lc],
          "right contacts", [round(x, 4) for x in rc],
          "seg crossings", cr1, cr2)
    assert ds.simple(segs) and not ds.cheap_ok(child)
    assert ds.winding(segs, (1, 1)) == 0
    assert len(rc) == 3 and cr1 == 1 and cr2 == 1

    # Threaded corridor grid: no admissible variant.
    grid = [(fx, fy, gx, ry)
            for fx in (0.7, 0.88, 1.05, 1.25)
            for fy in (0.85, 1.05, 1.25)
            for gx in (-0.1, 0.18, 0.4)
            for ry in (0.9, 1.04, 1.2)]
    adm = [g for g in grid if ds.cheap_ok(threaded(*g))]
    print("threaded grid", len(grid), "admissible", len(adm))
    assert not adm

    # 3. Corridor insertions into the best candidate.
    jobs = [(kind, x, y) for kind in ('far', 'gap', 'both')
            for x in (0.3, 0.55, 0.8, 1.05)
            for y in (1.0, 1.25, 1.5)]
    with Pool(6) as pool:
        res = list(pool.imap_unordered(trial_insert, jobs,
                                       chunksize=2))
    adm = [x for x in res if x[1] != 'inadmissible']
    print("insert grid", len(jobs), "admissible", len(adm),
          "joined", sum(1 for x in adm if x[2]))
    for x in sorted(adm, key=lambda z: z[1])[:4]:
        print(" ", x)
    assert adm and not any(x[2] for x in adm)
    far_adm = [x for x in adm if x[0][0] == 'far']
    assert far_adm and all(abs(x[1] - d) < 1e-9
                           for x in far_adm)

    # 4. Big east/north far-arc replacements lose the
    # predictions or simplicity.
    def variant(far):
        v = [(t, tuple(p)) for t, p in best if t <= 0.7]
        for i, pt in enumerate(far):
            v.append((0.7 + 0.3 * (i + 1) / (len(far) + 1), pt))
        return v

    fars = {
        'east1': [(-1.6, 0.8), (-1.6, 1.9), (1.9, 1.9),
                  (1.9, -0.2), (1.2, -0.8), (0.4, -0.5)],
        'east2': [(-1.6, 0.8), (-0.5, 2.0), (1.6, 1.8),
                  (1.8, 0.6), (1.3, -0.6), (0.4, -0.5)],
        'east3': [(-1.6, 0.8), (-1.6, -0.6), (0.6, -1.2),
                  (1.9, -0.4), (1.9, 1.2), (1.4, 1.9),
                  (0.2, 2.0)],
        'spiral1': [(-1.7, 0.9), (-1.7, 2.0), (1.7, 2.0),
                    (1.7, -0.5), (0.9, -0.9), (1.15, 0.1),
                    (1.1, 0.9)],
        'spiral2': [(-1.7, 0.9), (-1.2, 1.9), (0.9, 1.95),
                    (1.75, 1.3), (1.75, -0.3), (1.05, -0.7),
                    (1.12, 0.35)],
        'north1': [(-1.6, 1.0), (-0.9, 2.1), (0.9, 2.1),
                   (1.8, 1.4), (1.6, 0.2), (1.05, -0.5),
                   (0.35, -0.45)],
    }
    for name, far in fars.items():
        v = variant(far)
        segs = ds.make_segs(v)
        print(name, "simplebad", ds.simple(segs),
              "wind", ds.winding(segs, (1, 1)),
              ds.winding(segs, ds.marks['PR']),
              "cheap", ds.cheap_ok(v))
        assert not ds.cheap_ok(v)
    print("all checks reproduced")
