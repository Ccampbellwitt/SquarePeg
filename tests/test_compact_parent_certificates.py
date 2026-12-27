"""Run the two rational polygon certificates in their documented environment."""
from pathlib import Path
import subprocess
import sys

import pytest


@pytest.mark.parametrize(
    ("script", "checks"),
    [
        ("compact-component.py", ("248004/605250425", "Verified all 4 tracks")),
        ("incoherent-component.py", (
            "Cycle vertices 91",
            "Additional wall points 4",
            "19202437232033390721/46861210217853626562500",
            "Verified both signs on both arcs",
        )),
    ],
)
def test_compact_parent_certificates(script, checks):
    path = Path(__file__).resolve().parents[1] / "research" / script
    result = subprocess.run(
        [sys.executable, "-E", str(path)], check=True, capture_output=True, text=True
    )
    assert "Minimum squared leg 494217/10000000" in result.stdout
    assert all(check in result.stdout for check in checks)
    assert "separate square" in result.stdout
