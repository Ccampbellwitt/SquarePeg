#!/usr/bin/env python3
"""Pass 38: pinch-bay separation / barrier-clip lemma.

Float exploration (not exact arithmetic, not a Lean proof).
The mechanism is formalized in SquarePeg/PinchBay.lean:
pinch-bay separation is false in the package (joining is a
hypothesis, and its prediction image is an interior
corridor avoiding every bay), maximal-bay separation is
exactly corridor absence, and every candidate route clips
the pinch bay, clips the maximal bay elsewhere, or is a
corridor.  This script checks that classification on the
designs: the best candidate's segment route clips the
maximal bay between the contacts (exterior slit, far
contact before gap contact), the pinch strands themselves
are disjoint with positive separation (the slit is open in
the plane), and the threaded redesign clips the barriers
(predictions exterior).  Joining failure in the designs is
liftability, not plane separation.
"""
import importlib.util
from pathlib import Path

import numpy as np

spec = importlib.util.spec_from_file_location(
    "sc", Path(__file__).with_name("2026-12-25-spiral-corridor.py"))
sc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sc)
ds = sc.ds
P = np.array(ds.marks['P'], float)
PR = np.array(ds.marks['PR'], float)


def contact_taus(segs):
    """Segment parameters of the gap and far contacts."""
    taus = []
    for lo, hi in [(0.5, 0.6), (0.6, 1.5)]:
        cnt, pts = ds.seg_crossings(segs, lo, hi, P, PR)
        assert cnt == 1, (lo, cnt)
        q = np.array(pts[0], float)
        tau = np.dot(q - P, PR - P) / np.dot(PR - P, PR - P)
        taus.append(tau)
    return taus  # [gap, far]


def strand_distance(segs, a1, b1, a2, b2, n=400):
    """Sampled min distance between two parameter strands."""
    pts1 = [ds.gamma_at(segs, t) for t in np.linspace(a1, b1, n)]
    pts2 = [ds.gamma_at(segs, t) for t in np.linspace(a2, b2, n)]
    return min(np.linalg.norm(p - q) for p in pts1 for q in pts2)


if __name__ == '__main__':
    # Best candidate: far contact before gap contact,
    # exterior slit between them, strands disjoint.
    assert ds.cheap_ok(sc.best)
    segs = ds.make_segs(sc.best)
    tau_gap, tau_far = contact_taus(segs)
    print(f"best contact taus far={tau_far:.4f} gap={tau_gap:.4f}")
    assert tau_far < tau_gap
    signs = [ds.winding(segs, P + t * (PR - P))
             for t in (0.0, (tau_far + tau_gap) / 2, 1.0)]
    print("best segment winding signs", signs)
    assert signs == [1, 0, 1]
    dist = strand_distance(segs, 0.50, 0.53, 0.92, 0.94)
    print(f"best pinch strand distance {dist:.4f}")
    assert 0 < dist < 0.001  # positive but nearly touching
    d, path, pcs, _ = sc.route(sc.best)
    r = ds.analyze(sc.best, ds.marks, 1, verbose=False)
    print(f"best bottleneck {d:.6f} joined {r['joined']} "
          f"halves {r['halves']}")
    assert 0 < d < 0.001 and not r['joined']

    # Split-lobe: same contact order and slit, unjoined.
    split = list(ds.SPLIT); split[3] = (.40, (0.45, 0.35))
    assert ds.cheap_ok(split)
    segs = ds.make_segs(split)
    tau_gap, tau_far = contact_taus(segs)
    signs = [ds.winding(segs, P + t * (PR - P))
             for t in (0.0, (tau_far + tau_gap) / 2, 1.0)]
    print(f"split-lobe taus far={tau_far:.4f} gap={tau_gap:.4f} "
          f"signs {signs}")
    assert tau_far < tau_gap and signs == [1, 0, 1]

    # Threaded redesign: barrier clip, predictions exterior.
    child = sc.threaded(0.88, 1.05, 0.18, 1.04)
    segs = ds.make_segs(child)
    print("threaded simplebad", ds.simple(segs),
          "wind P,PR", ds.winding(segs, P), ds.winding(segs, PR))
    assert ds.simple(segs)
    assert ds.winding(segs, P) == 0 and ds.winding(segs, PR) == 0
    print("route classification checks passed")
