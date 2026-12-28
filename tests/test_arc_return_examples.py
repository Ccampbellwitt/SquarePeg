"""Reproduce exact arithmetic examples from the arc-return research supplement."""

from pathlib import Path
import subprocess
import sys


DATA = Path(__file__).resolve().parents[1] / "research" / "2026-12-27-arc-return"


def run_example(name: str) -> str:
    return subprocess.check_output([sys.executable, "-B", name], cwd=DATA, text=True)


def test_arc_return_exact_examples():
    for script, log in [
        ("Example.py", "example-log.txt"),
        ("Alternating.py", "alternating-log.txt"),
        ("VerticalCheck.py", "vertical-log.txt"),
    ]:
        assert run_example(script) == (DATA / log).read_text(encoding="utf-8")


def test_arc_return_peak_exact_checks():
    # The optional angle sampling is deliberately outside this exact test.
    expected = [
        line for line in (DATA / "peak-log.txt").read_text(encoding="utf-8").splitlines()
        if not line.startswith("Diagnostic only,")
    ]
    assert run_example("PeakCheck.py").splitlines() == expected
