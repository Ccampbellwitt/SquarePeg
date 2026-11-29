"""Quarto pre-render hook: bring repository sources into the site project.

The Quarto project lives in ``website/`` and renders to ``../_site``. Quarto only
publishes files inside the project, so before every render this hook

* copies ``docs/*.md`` into ``website/research/``, rewriting links that leave
  ``docs/`` into GitHub URLs, so the research notes are part of the site;
* builds ``website/explorer.qmd`` from ``explorer.template.qmd``, embedding the
  current ``square_peg`` modules into the Shinylive app, so the in-browser
  Explorer always runs the same code as the package and its tests;
* copies rendered slide stills from ``slides/media/`` (if present) into
  ``website/assets/slides/``.

All three outputs are git-ignored.
"""

from __future__ import annotations

import re
import shutil
from pathlib import Path

WEBSITE = Path(__file__).resolve().parent
ROOT = WEBSITE.parent
REPO = "https://github.com/jkylearmstrong/SquarePeg/blob/main"
EXPLORER_MODULES = ("__init__.py", "geometry.py", "detector.py", "squares.py", "winding.py")
LINK = re.compile(r"\]\((?!https?:|#|mailto:)([^)#\s]+)(#[^)\s]*)?\)")


def _rewrite(text: str, src_dir: Path) -> str:
    def fix(m: re.Match) -> str:
        target, anchor = m.group(1), m.group(2) or ""
        resolved = (src_dir / target).resolve()
        if resolved.parent == (ROOT / "docs").resolve() and resolved.suffix == ".md":
            return f"]({resolved.name}{anchor})"
        try:
            rel = resolved.relative_to(ROOT).as_posix()
        except ValueError:
            return m.group(0)
        return f"]({REPO}/{rel}{anchor})"

    return LINK.sub(fix, text)


def sync_research() -> list[Path]:
    out_dir = WEBSITE / "research"
    out_dir.mkdir(exist_ok=True)
    written = []
    for src in sorted((ROOT / "docs").glob("*.md")):
        dst = out_dir / src.name
        text = _rewrite(src.read_text(encoding="utf-8"), src.parent)
        if not dst.exists() or dst.read_text(encoding="utf-8") != text:
            dst.write_text(text, encoding="utf-8")
            written.append(dst)
    return written


def build_explorer() -> Path:
    template = (WEBSITE / "explorer.template.qmd").read_text(encoding="utf-8")
    parts = []
    for name in EXPLORER_MODULES:
        code = (ROOT / "src" / "square_peg" / name).read_text(encoding="utf-8").rstrip()
        parts.append(f"## file: square_peg/{name}\n{code}\n")
    text = template.replace("## @@SQUARE_PEG_MODULES@@", "\n".join(parts).rstrip())
    dst = WEBSITE / "explorer.qmd"
    if not dst.exists() or dst.read_text(encoding="utf-8") != text:
        dst.write_text(text, encoding="utf-8")
    return dst


def sync_slides() -> list[Path]:
    src_dir = ROOT / "slides" / "media"
    dst_dir = WEBSITE / "assets" / "slides"
    copied = []
    for src in sorted(src_dir.glob("**/*.png")) + sorted(src_dir.glob("**/*.mp4")):
        if "partial_movie_files" in src.parts:
            continue
        dst_dir.mkdir(parents=True, exist_ok=True)
        name = re.sub(r"_ManimCE_v[\d.]+", "", src.name)
        shutil.copy2(src, dst_dir / name)
        copied.append(dst_dir / name)
    return copied


def main() -> None:
    for p in sync_research():
        print(f"synced {p.relative_to(WEBSITE)}")
    print(f"built {build_explorer().relative_to(WEBSITE)}")
    for p in sync_slides():
        print(f"synced {p.relative_to(WEBSITE)}")


if __name__ == "__main__":
    main()
