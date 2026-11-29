"""Check data/results.yml against the Lean and Python sources.

    python scripts/check_results.py

Exits non-zero if a Lean declaration, Python object or file named in the
registry no longer exists. Run it after renaming or moving a theorem.
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

from square_peg import registry  # noqa: E402


def main() -> int:
    data = registry.load()
    errors = registry.check(data)
    for e in errors:
        print(e, file=sys.stderr)
    print(f"checked {len(data['results'])} results: {len(errors)} problems")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
