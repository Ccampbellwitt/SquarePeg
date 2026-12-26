#!/usr/bin/env python3
"""Pass 45: pinch-loop linking from phase/pivot data.

Float exploration (not exact arithmetic, not a Lean proof).
The mechanism is formalized in SquarePeg/PinchLoopLinking.lean:
the pinch-loop winding difference around P versus P*R equals
the phase excursion phi(v) - phi(u) between the contacts, and
a same-level contact pair always exists, so the difference
is zero for the canonical pair.  This script checks the
designs: split-lobe and the best hill-climb candidate have
unique contacts at the same level, pinch loop (gap contact
-> far contact arc plus segment return) winding 1 around
both predictions and 0 around the exterior slit midpoint,
complementary loop winding 0 around both.  The loop
separates the slit from the predictions, not the
predictions from each other.
"""
import cmath
import importlib.util
import math
from pathlib import Path

import numpy as np

spec = importlib.util.spec_from_file_location(
    "sc", Path(__file__).with_name("2026-12-25-spiral-corridor.py"))
sc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sc)
ds = sc.ds
P = complex(*ds.marks['P'])
PR = complex(*ds.marks['PR'])


def contacts(verts):
    """Segment contacts (parameter, tau, point) over one period."""
    pts = [(t, complex(*p)) for t, p in verts]
    out = []
    for (t0, p0), (t1, p1) in zip(pts, pts[1:] + [(pts[0][0] + 1, pts[0][1])]):
        a_mat = np.array([[(p1 - p0).real, -(PR - P).real],
                          [(p1 - p0).imag, -(PR - P).imag]])
        if abs(np.linalg.det(a_mat)) < 1e-12:
            continue
        a, tau = np.linalg.solve(
            a_mat, np.array([(P - p0).real, (P - p0).imag]))
        if 0 <= a < 1 and 0 < tau < 1:
            out.append((t0 + a * (t1 - t0), tau, p0 + a * (p1 - p0)))
    return out


def arc_pts(verts, u, v):
    pts = [(t, complex(*p)) for t, p in verts]
    ext = pts + [(t + 1, p) for t, p in pts]

    def at(t):
        for (t0, p0), (t1, p1) in zip(ext, ext[1:]):
            if t0 - 1e-12 <= t <= t1 + 1e-12:
                return p0 + (t - t0) / (t1 - t0) * (p1 - p0)
        raise ValueError(t)

    ts = [u] + [t for t, _ in ext if u < t < v] + [v]
    return [at(t) for t in ts]


def wind(loop, z):
    """Winding of a closed polyline around z (float)."""
    total = sum(cmath.phase((b - z) / (a - z))
                for a, b in zip(loop, loop[1:] + loop[:1]))
    return total / (2 * math.pi)


def phi_excursion(verts, u, v):
    """Argument change of (gamma-P)/(gamma-PR) along arc, in turns."""
    pts = arc_pts(verts, u, v)
    sub = []
    for a, b in zip(pts, pts[1:]):
        sub += [a + (b - a) * i / 50 for i in range(50)]
    sub.append(pts[-1])
    vals = [(z - P) / (z - PR) for z in sub]
    return sum(cmath.phase(b / a)
               for a, b in zip(vals, vals[1:])) / (2 * math.pi)


if __name__ == '__main__':
    split = [(t, p) if i != 3 else (.40, (0.45, 0.35))
             for i, (t, p) in enumerate(ds.SPLIT)]
    for name, verts in [('best', sc.best), ('split-lobe', split)]:
        cs = contacts(verts)
        gap = [c for c in cs if .5 < c[0] < .6]
        far = [c for c in cs if .6 < c[0] < 1.5]
        assert len(gap) == 1 and len(far) == 1, (name, cs)
        (u, tau_u, _), (v, tau_v, _) = gap[0], far[0]
        assert tau_v < tau_u  # far contact before gap contact
        loop = arc_pts(verts, u, v)  # closes along the segment
        mid = P + (tau_u + tau_v) / 2 * (PR - P)
        w_p, w_pr, w_mid = wind(loop, P), wind(loop, PR), wind(loop, mid)
        exc = phi_excursion(verts, u, v)
        comp = arc_pts(verts, v, u + 1)
        c_p, c_pr = wind(comp, P), wind(comp, PR)
        print(f"{name}: contacts u={u:.4f} tau={tau_u:.4f} "
              f"v={v:.4f} tau={tau_v:.4f}")
        print(f"  pinch loop wind P={w_p:.3f} PR={w_pr:.3f} "
              f"slit-mid={w_mid:.3f} diff={w_p - w_pr:.3f} "
              f"phi-excursion={exc:.3f}")
        print(f"  complementary loop wind P={c_p:.3f} PR={c_pr:.3f}")
        assert abs(w_p - 1) < 1e-6 and abs(w_pr - 1) < 1e-6
        assert abs(w_mid) < 1e-6 and abs(w_p - w_pr) < 1e-6
        assert abs(exc) < 1e-6
        assert abs(c_p) < 1e-6 and abs(c_pr) < 1e-6
    print("pinch-loop linking checks passed")
