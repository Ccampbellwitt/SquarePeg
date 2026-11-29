"""Command line: ``python -m square_peg`` (or the ``square-peg`` script).

    square-peg squares 0,0 4,0 2,3        exact inscribed squares of a polygon
    square-peg winding 1/1000 0,0 2,0 1999/1000,1/1000
    square-peg verify                     recompute the archived certificates
    square-peg archive [--run]            list (or run) archive/recovered scripts
"""

from __future__ import annotations

import argparse
import sys
from fractions import Fraction

from . import certificates as cert
from .geometry import P, is_simple_polygon
from .squares import enumerate_squares
from .winding import two_point_winding


def _points(items: list[str]):
    out = []
    for item in items:
        x, y = item.split(",")
        out.append(P(Fraction(x), Fraction(y)))
    return out


def _fmt(p) -> str:
    return f"({p[0]}, {p[1]})"


def cmd_squares(args) -> int:
    poly = _points(args.points)
    if not is_simple_polygon(poly):
        print("error: not a simple polygon", file=sys.stderr)
        return 2
    search = enumerate_squares(poly)
    print(f"{len(search.squares)} inscribed squares ({search.cells} cells, {search.degenerate_cells} degenerate)")
    for s in search.squares:
        idx = "vertex" if s.index is None else f"{s.index:+d}"
        print(f"  side^2={s.side_sq}  index={idx}  " + " ".join(_fmt(p) for p in s.points))
    return 0


def cmd_winding(args) -> int:
    w = two_point_winding(_points(args.points), Fraction(args.delta))
    print(f"winding={w.degree} segments={w.segments} ray_slope={w.ray_slope} crossings={w.crossings}")
    return 0


def cmd_verify(args) -> int:
    ok = True
    for case in cert.long_arc_cases():
        s = cert.long_arc_search(case.vertices)
        good = len(s.squares) == case.expected_squares and s.signed_total == 0
        ok &= good
        print(f"[{'ok' if good else 'FAIL'}] long arc: {case.title}: indices={s.indices}")
    for d in cert.corner_degrees():
        good = d["global_degree"] == sum(x["local_degree"] for x in d["local"])
        ok &= good
        print(f"[{'ok' if good else 'FAIL'}] corner degrees: {d['name']} delta={d['delta']}: "
              f"{[x['local_degree'] for x in d['local']]} total {d['global_degree']}")
    for (delta, expected), (_, got, knots) in zip(cert.NEEDLE_TRANSITION, cert.needle_transition()):
        good = got == expected
        ok &= good
        print(f"[{'ok' if good else 'FAIL'}] needle transition delta={delta}: winding {got} ({knots} knots)")
    for lo, hi, deg in cert.certified_degree_changes():
        good = deg == -1
        ok &= good
        print(f"[{'ok' if good else 'FAIL'}] 2D degree on {lo} < delta < {hi}: {deg}")
    return 0 if ok else 1


def cmd_archive(args) -> int:
    from .archive import SCRIPTS, run_script

    status = 0
    for s in SCRIPTS:
        state = f"missing {s.missing}" if s.missing else s.kind
        print(f"{s.name:50s} {s.rounds:9s} {state}")
        if args.run and not s.missing:
            try:
                run_script(s)
                print("    ran OK")
            except Exception as exc:  # pragma: no cover - reporting only
                status = 1
                print(f"    FAILED: {exc!r}")
    return status


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="square-peg", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("squares", help="exact inscribed squares of a rational polygon")
    p.add_argument("points", nargs="+", help="vertices as x,y (fractions allowed)")
    p.set_defaults(func=cmd_squares)
    p = sub.add_parser("winding", help="exact two-point winding of a convex CCW polygon")
    p.add_argument("delta")
    p.add_argument("points", nargs="+")
    p.set_defaults(func=cmd_winding)
    p = sub.add_parser("verify", help="recompute the archived exact certificates")
    p.set_defaults(func=cmd_verify)
    p = sub.add_parser("archive", help="list or run archive/recovered scripts")
    p.add_argument("--run", action="store_true")
    p.set_defaults(func=cmd_archive)
    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
