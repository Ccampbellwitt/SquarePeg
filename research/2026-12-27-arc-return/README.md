# Arc return, chord families and angular sweep (December 27, 2026)

This folder collects the mathematical notes for the 60 supplementary Lean modules now integrated into the library. The general conjecture remains open. The linked notes give the precise hypotheses and limitations.

- [Angular sweep and motion theorem](Proof.md)
- [Common dilation](Scaling.md) and [signed degree and two-peak test](Degree.md)
- [Through-chord slit annulus](Slit.md)
- [Radial return and tangent chord](Visibility.md)
- Earlier related results: [chord families](ChordFamilies.md), [split ends](SplitEnds.md), [horizontal obstruction](Alt.md), [diameter crossings](Leak.md).

The formal statements use namespaces `SquarePeg.ArcReturn` and `SquarePeg.WingEscape`. The source files in `SquarePeg/` use an ArcReturn prefix to avoid collisions with existing modules. The topological hypotheses `Positive` and `wrap` remain explicit in the certified implications. The ordinary Jordan winding theorem and Hugelmeyer's Lemma 1 supply the corresponding mathematical inputs. Paper-level degree, tangency and domain examples are identified separately in the notes. No claim of independent peer review or priority is made.

From the repository root, with the pinned Lean toolchain and built project imports:

```bash
lake build
lake env lean scripts/lean/ArcReturnChecks.lean
```

The audit prints the dependencies of 321 named theorems and the signatures of selected declarations. The standard repository CI also audits all imported project declarations.

From this directory, run the exact arithmetic checks with Python 3:

```bash
python -B PeakCheck.py
python -B Example.py | diff -u example-log.txt -
python -B Alternating.py | diff -u alternating-log.txt -
python -B VerticalCheck.py | diff -u vertical-log.txt -
```

Use `python -B PeakCheck.py --sample` for an optional numerical winding diagnostic. The exact sample curve calculations and degree argument do not rely on numerical winding.

The local pre-PR check compiled each of the 60 integrated modules against the pinned project dependencies and ran the explicit 321-theorem audit. The full library build and independent checker are handled by repository CI.
