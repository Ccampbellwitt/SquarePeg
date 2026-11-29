"""Shared helpers for the site's Python chunks (imported with ``exec`` from each page)."""

import sys
from pathlib import Path

ROOT = next(p for p in (Path.cwd().parent, Path.cwd()) if (p / "src" / "square_peg").exists())
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "slides"))
REPO = "https://github.com/jkylearmstrong/SquarePeg"
