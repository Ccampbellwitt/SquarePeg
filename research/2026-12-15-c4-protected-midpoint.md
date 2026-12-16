# Protected midpoint gap and the remaining global task

The equal-perpendicular-carrier theorem is merged in PR #241. This note
uses its exact physical relation, not an additional smoothness assumption.
For a Jordan parametrization γ and ordered chord pair p=(QM,CB), write

    D = M−Q,   E = B−C,   U = B+C−M−Q.
    e = |D|,  z = U/D   (when e>0).

The square equations are E=iD, U=0 and e>0. These are two complex
equations with a strict noncollapse condition.

## Algebraic finish

If E=iD and U=0, put o=(M+Q)/2, v=(M−Q)/2. Then the four actual
points are M=o+v, B=o+iv, Q=o−v, C=o−iv. Since v≠0, all four
are distinct; the successive side vectors differ by a quarter-turn,
and each side has length e/√2. Thus exact simultaneous midpoint
agreement finishes the conjecture for that curve.

## New global constraint under square exclusion

Fix one curve γ and any δ>0. Let Pδ be **all** ordered physical pairs
on the closed chord band satisfying E=iD and |D|≥δ, irrespective of
their carrier, parameter order or component. Pδ is compact: the chord
band is compact, and these relations are closed continuous constraints.
The normalized offset z is continuous on Pδ because |D|≥δ.

If γ is square-free, |z| is nowhere zero on Pδ. Its minimum is strictly
positive if Pδ is nonempty; otherwise any positive bound is vacuous.
Consequently there exists η(γ,δ)>0 such that every p∈Pδ satisfies

    |z(p)| ≥ η(γ,δ).

The corresponding physical midpoint separation is e|z|/2, hence
at least δη(γ,δ)/2. This is a curve-dependent necessary constraint
on a hypothetical counterexample, across **all carriers at once**.
It does not bound η uniformly as δ→0 and is not a contradiction.

Equivalently, a sequence of actual equal perpendicular chord pairs on
one fixed curve with normalized offset tending to zero either has a
positive-length subsequence giving an exact square, or its lengths tend
to zero. A sequence on approximating curves requires a separate
compactness transfer and is not supplied by this argument.

## Formal scope

[ProtectedMidpoint.lean](../SquarePeg/ProtectedMidpoint.lean) contains
the square-extraction identity, the closed compact protected-pair set,
the positive-scale mismatch gap, and the resulting small-offset
criterion. Build verification must be checked on this PR's exact head.
The distinctness and side-length description above follow directly
from the nonzero complex radius representation.

This does not prove that any arbitrary Jordan curve supplies
arbitrarily small offsets at a protected scale. PR #241 already
excludes the proposed shortcut of winding forcing a zero on every
fixed carrier: γ(w)=w+εw² gives |z|=2|ε| on the antipodal carrier despite
the curve having actual squares elsewhere.

## Next priority

Work globally with the same fixed hypothetical square-free curve.
Investigate how actual centered perpendicular chord pairs with possibly
unequal lengths change as their centres and orientations move. A
continuous connected family with a signed length-difference reversal
and a positive length floor would give an exact square. Alternatively,
find genuine equal-perpendicular chord pairs with |z| arbitrarily small
at one curve-dependent δ>0, contradicting the protected gap. Proving
the geometric supply or reversal is the open obligation, not applying
the algebraic or compactness finish. Keep previous triangle, ray,
winding and concentration branches available and distinguish every
paper input from Lean-checked consequences.

**C4 and ROOT remain OPEN.**
