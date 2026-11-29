"""Read and check ``data/results.yml``, the results traceability registry.

Line numbers are not stored in the registry; they are looked up from the Lean
and Python sources each time, so links never drift. :func:`check` reports any
Lean declaration or Python object that no longer exists.
"""

from __future__ import annotations

import importlib
import inspect
import re
from dataclasses import dataclass
from pathlib import Path

from .archive import repo_root

STATUSES = {
    "lean": "Proved in Lean 4",
    "computational": "Exact computation (examples)",
    "numerical": "Numerical experiment",
    "conditional": "Conditional",
    "open": "Open",
}


def registry_path() -> Path:
    return repo_root() / "data" / "results.yml"


def load() -> dict:
    import yaml  # optional dependency ([dev] / [site])

    return yaml.safe_load(registry_path().read_text(encoding="utf-8"))


def lean_line(file: str, symbol: str) -> int | None:
    """1-based line of ``theorem/lemma/def symbol`` in a Lean file, or ``None``."""
    path = repo_root() / file
    if not path.exists():
        return None
    pat = re.compile(rf"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|instance)\s+{re.escape(symbol)}(?![\w'.])")
    for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if pat.match(line):
            return i
    return None


def python_object(ref: str):
    module, _, attr = ref.rpartition(".")
    return getattr(importlib.import_module(module), attr)


def python_location(ref: str) -> tuple[str, int]:
    obj = python_object(ref)
    file = Path(inspect.getsourcefile(obj)).resolve()
    _, line = inspect.getsourcelines(obj)
    return file.relative_to(repo_root()).as_posix(), line


@dataclass(frozen=True)
class Link:
    label: str
    url: str


def _blob(data: dict, path: str, line: int | None) -> str:
    url = f"{data['repo']}/blob/{data['branch']}/{path}"
    return f"{url}#L{line}" if line else url


def links(entry: dict, data: dict | None = None) -> dict[str, list[Link]]:
    data = data or load()
    out = {"lean": [], "python": [], "source": []}
    for item in entry.get("lean", []):
        out["lean"].append(Link(item["symbol"], _blob(data, item["file"], lean_line(item["file"], item["symbol"]))))
    for ref in entry.get("python", []):
        path, line = python_location(ref)
        out["python"].append(Link(ref.removeprefix("square_peg."), _blob(data, path, line)))
    if entry.get("source"):
        out["source"].append(Link(Path(entry["source"]).name, _blob(data, entry["source"], None)))
    return out


def check(data: dict | None = None) -> list[str]:
    """Problems with the registry: unknown status, missing Lean or Python symbols, missing files."""
    data = data or load()
    root = repo_root()
    errors = []
    seen = set()
    for e in data["results"]:
        rid = e.get("id")
        if rid in seen:
            errors.append(f"{rid}: duplicate id")
        seen.add(rid)
        for field in ("id", "title", "statement", "status", "source"):
            if not e.get(field):
                errors.append(f"{rid}: missing {field}")
        if e.get("status") not in STATUSES:
            errors.append(f"{rid}: unknown status {e.get('status')!r}")
        if e.get("status") == "lean" and not e.get("lean"):
            errors.append(f"{rid}: status lean but no Lean declarations")
        for item in e.get("lean", []):
            if lean_line(item["file"], item["symbol"]) is None:
                errors.append(f"{rid}: Lean {item['symbol']} not found in {item['file']}")
        for ref in e.get("python", []):
            try:
                python_object(ref)
            except (ImportError, AttributeError):
                errors.append(f"{rid}: Python {ref} not found")
        for path in [e.get("source"), *e.get("tests", [])]:
            if path and not (root / path).exists():
                errors.append(f"{rid}: file {path} not found")
    return errors
