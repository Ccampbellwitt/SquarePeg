"""data/results.yml stays in step with the Lean and Python sources."""

from square_peg import registry


def test_registry_symbols_and_files_exist():
    errors = registry.check()
    assert not errors, "\n".join(errors)


def test_links_point_at_declarations():
    data = registry.load()
    entry = next(e for e in data["results"] if e["id"] == "square_detector")
    links = registry.links(entry, data)
    assert links["lean"][0].url.endswith("SquarePeg/Geometry.lean#L" + str(registry.lean_line("SquarePeg/Geometry.lean", "square_detector_Ax_zero")))
    assert "src/square_peg/detector.py#L" in links["python"][0].url


def test_every_status_is_used_sensibly():
    data = registry.load()
    statuses = {e["status"] for e in data["results"]}
    assert {"lean", "computational", "open"} <= statuses
