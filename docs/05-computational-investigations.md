# Computational investigations and cautionary examples

This page records computational/model claims from prior sessions. **Raw source code, datasets, and independent certificates are not included in this reconstruction.** Numerical observations should not be cited as rigorous verification without reproducing them.

## Ellipses and Jacobians

A detector Jacobian calculation for an ellipse was reported as

```text
det DF = 8 p q (p-q)/(p+q)
```

under the original parameterization and orientation convention. The circle is singular for this determinant. A corrected orientation convention was necessary; cyclic relabeling can flip the determinant sign.

Thin ellipses provide examples of transverse squares whose size shrinks in a limiting family degenerating to a line segment. That limiting object is **not** a Jordan curve, so it is an illustration of scale loss, not a counterexample.

## Fold births and counting

In a smooth centrally symmetric family, the research reported square counts following a `1/2/3/2/1` pattern through folds. Folds create or annihilate pairs with opposite local signs, emphasizing that naive signed counting can remain unchanged.

One previously recorded model led to the equation

```text
4 c^3 - 4 a c + b sqrt(1-c^2) = 0 .
```

The full family definition and proof are not preserved in this file.

## Robust local certificates

Prior notes reported:
- A rational Jordan-polygon certificate showing that all-angle configurations plus exchange symmetry do not by themselves force a square.
- A four-contact local gadget with reported `det J=1/5`, `||J^{-1}||_infinity=18`, and a perturbation tolerance `epsilon<1/1440`.
- A numerical ellipse-perturbation certificate with reported tolerance `0.005` and square side lower bound `0.46592446`.
- A separate near-ellipse perturbation experiment with square side `>1.78` under a stated small perturbation.
- A rough star-shaped Jordan example with no *centered* square but an off-center square.

These figures are **unverified archival reports**, not reproducible certificates in the present repository.

## Aliasing and false signals

Uniform numerical sampling of winding loops produced a spurious winding `-1` in one test, attributable to aliasing. Adaptive sampling, interval arithmetic, and explicit nonvanishing bounds are needed for reliable winding certification.

## Multiscale ripples

Small ripples can create and remove local square pairs with net signed degree zero. The experiments did not settle cross-scale interactions or squares involving remote vertices.

## Next reproducibility tasks

1. Restore original parameterizations and scripts.
2. Specify the detector and coordinate convention for each experiment.
3. Add interval or exact-arithmetic certificates where possible.
4. Include machine-checkable test cases, numerical tolerances, and counterexample search procedures.
5. Keep experimental results separate from formally established theorems.
