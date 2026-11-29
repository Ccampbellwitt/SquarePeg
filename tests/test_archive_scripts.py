"""Every recovered verifier that can run still runs, unmodified, and passes its own asserts."""

import importlib.util

import pytest

from square_peg.archive import SCRIPTS, run_script

pytestmark = pytest.mark.archive


def _available(mods):
    return all(importlib.util.find_spec(m) for m in mods)


@pytest.mark.parametrize("script", SCRIPTS, ids=lambda s: s.name)
def test_archived_script_runs(script, tmp_path):
    if script.missing:
        pytest.skip(f"imports {script.missing}, which was not recovered")
    if not _available(script.needs):
        pytest.skip(f"needs {', '.join(script.needs)} (pip install -e '.[archive]')")
    out = run_script(script, tmp_path)
    assert out.strip(), "script printed nothing"


def test_every_archived_script_is_listed():
    names = {s.name for s in SCRIPTS}
    on_disk = {p.name for p in SCRIPTS[0].path.parent.glob("*.py")}
    assert names == on_disk


def test_missing_scripts_raise():
    with pytest.raises(ModuleNotFoundError):
        run_script("square_peg_insertion_certificate.py")


def test_running_scripts_leaves_archive_untouched(tmp_path):
    folder = SCRIPTS[0].path.parent
    before = sorted(p.name for p in folder.iterdir())
    script = next(s for s in SCRIPTS if s.name == "square_peg_round382_orientation_transport.py")
    if not _available(script.needs):
        pytest.skip("needs mpmath")
    run_script(script, tmp_path)
    assert sorted(p.name for p in folder.iterdir()) == before
    assert (tmp_path / "square_peg_round382_contact_orientation.csv").exists()
