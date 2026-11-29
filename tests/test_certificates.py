"""The package reproduces the recovered exact certificates number for number."""

import csv
from fractions import Fraction as Q
from pathlib import Path

import pytest

from square_peg import certificates as cert

ARCHIVE = Path(__file__).resolve().parent.parent / "archive" / "recovered"


@pytest.mark.parametrize("case", cert.long_arc_cases(), ids=lambda c: c.title)
def test_long_arc_indices_cancel(case):
    s = cert.long_arc_search(case.vertices)
    assert s.cells == 715
    assert len(s.singular_cells) == s.collinear_singular_cells == 13
    assert len(s.squares) == case.expected_squares
    assert all(sq.transverse for sq in s.squares)
    assert s.signed_total == 0
    assert sorted(s.indices) == sorted([-1, 1] * (case.expected_squares // 2))


def test_corner_degrees_match_round_370():
    got = [(d["name"], d["global_degree"], [x["local_degree"] for x in d["local"]], [x["knots"] for x in d["local"]]) for d in cert.corner_degrees()]
    assert got == [
        ("ordinary triangle", 0, [0, 0, 0], [9, 8, 8]),
        ("ordinary triangle", 0, [0, 0, 0], [9, 8, 8]),
        ("needle triangle", 0, [0, 0, 0], [10, 10, 6]),
        ("needle triangle", 0, [0, 0, 0], [10, 10, 6]),
    ]


def test_needle_scale_transition():
    assert cert.needle_transition() == [(Q(1, 1000), 2, 27), (Q(1, 2000), 1, 26), (Q(1, 3000), 0, 27)]
    assert cert.certified_degree_changes() == [("1/3000", "1/2000", -1), ("1/2000", "1/1000", -1)]


def _archived_rows(path: Path) -> list[dict]:
    """Read the recovered CSV, which was exported with a two-line preamble and an index column."""
    lines = [ln for ln in path.read_text(encoding="utf-8").splitlines() if ln and not ln.startswith(("<", "TAB NAME"))]
    rows = list(csv.DictReader(lines))
    for r in rows:
        r.pop("index", None)
    return rows


def test_relative_winding_matches_archived_csv():
    archived = _archived_rows(ARCHIVE / "square_peg_round370_373_exact_winding.csv")
    computed = [{k: str(v) for k, v in r.items()} for r in cert.relative_winding_rows()]
    assert computed == archived
