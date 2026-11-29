"""Keep the Manim deck in step with the package, the archive and the Lean sources.

The content checks run everywhere. The scene checks run only when Manim is installed.
"""

import inspect
import re
import sys
from fractions import Fraction as Q
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
SLIDES = ROOT / "slides"
sys.path.insert(0, str(SLIDES))

import deck_content as dc  # noqa: E402

SCENES = [
    "TitleOverviewScene",
    "DetectorScene",
    "TriangleSquaresScene",
    "LongArcCancellationScene",
    "NeedleTransitionScene",
    "ZeroSizeCollapseScene",
    "FormalizationScene",
]


def test_detector_slide():
    d = dc.detector_data()
    assert d.detector == (0, 0, 0, 0)
    assert d.side_sq == 5
    assert d.corners == [(0.0, 0.0), (2.0, 1.0), (1.0, 3.0), (-1.0, 2.0)]


def test_triangle_slide():
    acute, obtuse = dc.triangle_data()
    assert len(acute.squares) == 3 and len(obtuse.squares) == 1
    assert acute.side_sqs == [Q(144, 49), Q(1872, 625), Q(1872, 625)]
    assert obtuse.side_sqs == [Q(36, 49)]  # base 6, height 1: side 6/7


def test_long_arc_slide():
    rows = dc.long_arc_data()
    assert [r.indices for r in rows] == [(1, -1), (1, -1, 1, -1)]
    assert all(r.signed_total == 0 and r.cells == 715 for r in rows)


def test_needle_slide():
    d = dc.needle_data()
    assert d.transition == [("1/1000", 2, 27), ("1/2000", 1, 26), ("1/3000", 0, 27)]
    assert [k for _, _, k in d.degree_changes] == [-1, -1]
    assert d.ordinary_loop[0] == d.ordinary_loop[-1]


def test_collapse_slide():
    rows = dc.collapse_rows()
    # largest square on (0,0),(4,0),(1,h) sits on the base: side = 4h / (4 + h)
    for h, s in rows:
        hq = Q(h)
        assert s == (4 * hq / (4 + hq)) ** 2
    assert [s for _, s in rows] == sorted((s for _, s in rows), reverse=True)


def test_formalization_slide_counts_lean_sources():
    f = dc.formalization_data()
    files = list((ROOT / "SquarePeg").glob("**/*.lean"))
    assert f.lean_modules == len(files) > 0
    assert f.lean_theorems > 0
    assert f.lean_version in (ROOT / "lean-toolchain").read_text()
    assert sum(f.status_counts.values()) >= 8


def test_script_lists_scenes_in_order():
    text = (SLIDES / "SCRIPT.md").read_text(encoding="utf-8")
    order = re.findall(r"^\d+\. `(\w+Scene)`", text, re.M)
    headings = re.findall(r"^### \d+\. `(\w+Scene)`", text, re.M)
    assert order == SCENES
    assert headings == SCENES


def test_registry_slides_exist():
    from square_peg import registry

    for e in registry.load()["results"]:
        if e.get("slide"):
            assert e["slide"] in SCENES, f"{e['id']}: unknown slide {e['slide']}"


@pytest.fixture(scope="module")
def deck():
    pytest.importorskip("manim")
    import square_peg_deck

    return square_peg_deck


def test_every_scene_is_in_presentation_order(deck):
    from manim import Scene

    defined = {
        obj
        for _, obj in inspect.getmembers(deck, inspect.isclass)
        if issubclass(obj, Scene) and obj is not Scene and obj.__module__ == deck.__name__
    }
    assert set(deck.SCENE_ORDER) == defined
    assert [s.__name__ for s in deck.SCENE_ORDER] == SCENES


@pytest.mark.parametrize("name", SCENES)
def test_scene_builds(deck, name, tmp_path):
    from manim import tempconfig

    with tempconfig({"dry_run": True, "media_dir": str(tmp_path), "quality": "low_quality"}):
        getattr(deck, name)().render()
