"""Run the recovered verifier scripts in ``archive/recovered/`` without editing them.

The scripts were written for a sandbox that saved outputs to ``/mnt/data``. This
module runs each one in a working directory of your choice, redirecting that path,
so the archive stays byte-for-byte as recovered. Two scripts import modules that
were not recovered; they are listed with ``missing`` set and are not run.
"""

from __future__ import annotations

import os
import tempfile
from contextlib import redirect_stdout
from dataclasses import dataclass
from io import StringIO
from pathlib import Path


def repo_root() -> Path:
    """The repository root (the folder that holds ``archive/``)."""
    here = Path(__file__).resolve()
    for parent in here.parents:
        if (parent / "archive" / "recovered").is_dir():
            return parent
    env = os.environ.get("SQUARE_PEG_REPO")
    if env:
        return Path(env)
    raise FileNotFoundError("archive/recovered not found; set SQUARE_PEG_REPO")


@dataclass(frozen=True)
class ArchivedScript:
    name: str
    rounds: str
    summary: str
    kind: str  # "exact" (rational arithmetic) or "numerical"
    needs: tuple[str, ...] = ()
    missing: str | None = None

    @property
    def path(self) -> Path:
        return repo_root() / "archive" / "recovered" / self.name


SCRIPTS: list[ArchivedScript] = [
    ArchivedScript("square_peg_long_arc_certificate.py", "long arc", "Signed square indices cancel on straight-ended polygonal detours", "exact"),
    ArchivedScript("square_peg_insertion_certificate.py", "insertion", "Local/mixed square-index cancellation under polygonal insertion", "exact",
                   missing="square_peg_exact_certificate"),
    ArchivedScript("square_peg_round366_368_beta_transition.py", "366-368", "Two-scale beta-flatness on a nested double spiral", "numerical", ("numpy",)),
    ArchivedScript("square_peg_round370_selfcontained_verifier.py", "370", "Exact local corner degrees of the two-point winding map", "exact"),
    ArchivedScript("square_peg_round370_373_relative_winding.py", "370-373", "Exact two-point winding on a thin triangle across chord scales", "exact"),
    ArchivedScript("square_peg_round378_triangle_contact.py", "378", "Three-point contact of a square completion across spiral strands", "numerical", ("mpmath",)),
    ArchivedScript("square_peg_round380_two_ribbon.py", "380", "Pitch-gradient unfolding on two adjacent radial ribbons", "numerical", ("mpmath",)),
    ArchivedScript("square_peg_round382_orientation_transport.py", "382", "Oriented contact factors near a logarithmic double-spiral tip", "numerical", ("mpmath",)),
    ArchivedScript("square_peg_round387_adaptive_winding.py", "387", "Adaptive winding enclosure for capped double-spiral polygons", "numerical", ("shapely",),
                   missing="square_peg_round386_two_ended_test"),
    ArchivedScript("square_peg_round390_393_strand_degree.py", "390-393", "Three-strand square completion and degree identity", "numerical", ("sympy", "numpy")),
    ArchivedScript("square_peg_round394_396_contact_network.py", "394-396", "Contact-network degree and spanning-ray sanity tests", "numerical", ("sympy", "numpy", "matplotlib")),
    ArchivedScript("square_peg_round398_support_certificate.py", "398", "Grid/derivative certificate for the perpendicular-support screen", "numerical", ("mpmath",)),
]


def get(name: str) -> ArchivedScript:
    return next(s for s in SCRIPTS if s.name == name or s.name == f"square_peg_{name}.py")


def run_script(script: ArchivedScript | str, workdir: Path | None = None) -> str:
    """Execute an archived script and return its standard output.

    ``/mnt/data`` in the source is redirected to ``workdir`` (a fresh temporary
    folder by default), and ``__file__`` points into ``workdir`` too, so scripts
    that save next to themselves never write into ``archive/``. Matplotlib, if used, is forced onto the ``Agg`` backend.
    """
    if isinstance(script, str):
        script = get(script)
    if script.missing:
        raise ModuleNotFoundError(f"{script.name} imports {script.missing}, which was not recovered")
    workdir = Path(workdir or tempfile.mkdtemp(prefix="square_peg_archive_"))
    workdir.mkdir(parents=True, exist_ok=True)
    source = script.path.read_text(encoding="utf-8").replace("/mnt/data", workdir.as_posix())
    code = compile(source, str(script.path), "exec")
    os.environ.setdefault("MPLBACKEND", "Agg")
    old_cwd = os.getcwd()
    buf = StringIO()
    try:
        os.chdir(workdir)
        with redirect_stdout(buf):
            exec(code, {"__name__": "__main__", "__file__": str(workdir / script.name)})
    finally:
        os.chdir(old_cwd)
    return buf.getvalue()


__all__ = ["ArchivedScript", "SCRIPTS", "get", "repo_root", "run_script"]
