"""Site sources stay publishable and the Explorer embeds the current package."""

from __future__ import annotations

import importlib.util
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WEBSITE = ROOT / "website"


def _load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


links = _load("check_site_links", ROOT / "scripts" / "check_site_links.py")
sync = _load("_sync_sources", WEBSITE / "_sync_sources.py")


def test_flags_links_outside_site_and_missing_files(tmp_path: Path):
    site = tmp_path / "_site"
    (site / "assets").mkdir(parents=True)
    (site / "assets" / "logo.png").write_bytes(b"")
    (site / "index.html").write_text(
        '<img src="assets/logo.png"><img src="../assets/logo.png">'
        '<a href="missing.html#x">x</a><a href="https://example.org">e</a>'
        '<a href="#top">t</a><a href="mailto:a@b.c">m</a>',
        encoding="utf-8",
    )
    assert links.broken_links(site) == [
        "index.html: ../assets/logo.png points outside the published site",
        "index.html: missing.html#x does not exist",
    ]


def test_site_sources_do_not_link_outside_the_project():
    """Quarto copies only files inside website/, so ``../`` links 404 on Pages."""
    for path in [*WEBSITE.glob("*.qmd"), WEBSITE / "_quarto.yml"]:
        text = path.read_text(encoding="utf-8")
        text = re.sub(r"(?s)```\{python\}.*?```", "", text)
        text = re.sub(r"(?s)```\{shinylive-python\}.*?```", "", text)
        text = text.replace("output-dir: ../_site", "")
        assert "../" not in text, f"{path.name} links outside website/"


def test_research_links_are_rewritten():
    text = "see [log](07-research-log.md#x) and [code](../archive/recovered/a.py) and [web](https://x.org)"
    out = sync._rewrite(text, ROOT / "docs")
    assert "](07-research-log.md#x)" in out
    assert f"]({sync.REPO}/archive/recovered/a.py)" in out
    assert "](https://x.org)" in out


def test_explorer_embeds_current_package(tmp_path, monkeypatch):
    monkeypatch.setattr(sync, "WEBSITE", tmp_path)
    (tmp_path / "explorer.template.qmd").write_text((WEBSITE / "explorer.template.qmd").read_text(encoding="utf-8"), encoding="utf-8")
    text = sync.build_explorer().read_text(encoding="utf-8")
    assert "@@SQUARE_PEG_MODULES@@" not in text
    for name in sync.EXPLORER_MODULES:
        assert f"## file: square_peg/{name}" in text
        assert (ROOT / "src" / "square_peg" / name).read_text(encoding="utf-8").rstrip() in text


def test_explorer_imports_only_embedded_modules():
    """The __init__ shipped to the browser must not import modules that are not embedded."""
    init = (ROOT / "src" / "square_peg" / "__init__.py").read_text(encoding="utf-8")
    imported = set(re.findall(r"^from \.(\w+) import", init, re.M))
    assert {f"{m}.py" for m in imported} <= set(sync.EXPLORER_MODULES)
