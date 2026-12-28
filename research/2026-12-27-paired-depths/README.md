# Paired-depth research checkpoint

This supplement preserves a sequence of research notes developed on December 27 from the angular-sweep work. The new proof route has local graph and supporting-ray hypotheses. The unrestricted Square Peg Conjecture and C4 remain open.

## Latest work

- [Paired depths](SquarePeg_Paired_Depths.md). At a hypothetical active square-free conical graph tip, the paper derivation gives a common cutoff and the joint integral constraint (2). With those premises Lean gives strict cumulative falls greater than (√2−1)T and cumulative rises greater than ((√5−1)/2)T.
- [All shifts](SquarePeg_All_Shifts.md). Four paper-level sufficient tests. Uniform shortening estimates and the necessary mean deficit are certified in Lean.
- [Gradient index](SquarePeg_Gradient_Index.md). The earlier minimizing-shift strategy and examples showing why averaging does not give an exact solution.

## Earlier notes

The following earlier paper arguments are included to preserve the research path and its failed approaches.

- [Signed area](SquarePeg_Signed_Area.md)
- [One arm](SquarePeg_One_Arm.md)
- [Earlier marks](SquarePeg_Earlier_Marks.md)
- [Rotating frames](SquarePeg_Rotating_Frames.md)
- [Diamond cross](SquarePeg_Diamond_Cross.md)
- [Two ends](SquarePeg_Two_Ends.md)

These notes retain their original verification scope and may refer to standalone supplementary modules or checks from their original archives. This PR integrates the latest overlapping 22 proof modules and its 100 public component theorems. It does not import the older standalone modules in their entirety. Historical paper claims remain subject to review. Exact-example scripts retained here are separate from the Lean library.

## Verification boundary at the December 27 checkpoint

See the [December 28 Lean continuation](../../docs/paired-depths.md) for the subsequent signed index transfer, finite cubical argument, exact action and fixed-shift placement. The table records the original scope of these notes.

The latest Lean modules have the `SquarePeg.PairedDepths*` module prefix and namespace `SquarePeg.ArcReturn.PairedDepths`. Earlier standalone notes use the former unqualified module names. Their theorem stems are unchanged. A focused audit is available at [PairedDepthsChecks.lean](../../scripts/lean/PairedDepthsChecks.lean). It prints the hypotheses of the principal declarations and the axiom dependencies of the 100 public component theorems. The repository's general axiom audit and checker replay remain applicable.

| Component | Status |
| --- | --- |
| Scalar geometry, simultaneous shift estimates, records and mean deficit | Lean implications under their stated hypotheses |
| Common low point, recovery and accumulation for continuous variation budgets | Lean implications from `PairedCuts` and stated primitive/budget hypotheses |
| Supporting-ray localization, nonzero lifted degrees, and k=1 | Paper argument |
| Smooth maximum-depth cut, clamped index comparison and limiting failed shortening | Paper argument |
| Record exclusions using inner and mixed degree transfers | Paper argument, with scalar component identities in Lean |
| Coupling the contact families to get a positive-size fourth boundary contact | Open |
| Nongraph arms and arbitrary Jordan curves without supporting rays | Open |

The proof notes were developed with a smaller research group before the ten-role team structure was added to main. They received internal checks, but no independent external peer review. A full ten-role review was not performed in this checkpoint.

**Next task.** See the [Codex handoff](../../docs/codex-c4-handoff-2026-12-27-paired-depths.md). Audit the geometric and topological bridge, then attempt the common-zero implication using the existing main-branch results.
