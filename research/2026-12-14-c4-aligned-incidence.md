# C4-G · Moving references and connected genuine contacts

**C4 and ROOT remain open.** The new Lean results start with an explicit
relative phase obstruction. They prove its transport to moving physical
directions, connected localization, and transfer through the actual
contact set of a path family. The construction of the obstruction on a
hypothetical square-free Jordan curve remains a paper argument.

## Which phase is available?

Write Γ for the fixed curve, Ω for its bounded interior and E for the
finite closed exterior. A Schoenflies chart φ takes Γ to the unit circle
and Ω to the open disk. On E write αₑ(Y) = φ(Y)/|φ(Y)| and let α be its
restriction to Γ. The orientation can be chosen positive. In the Lean
statements a continuous injection with the indicated norm inequalities
suffices.

For a compact configuration space K, a circle map F equal to 1 on Z is
*essential relative to Z* if no continuous real lift of F vanishes on Z.
Taking Z empty means there is no lift at all. Lean uses radians.

* For the [fixed triple family](2026-12-14-c4-fixed-triple-type-ordered-collapse.md)
  and the [minimum-scale argument](2026-12-14-c4-minimal-essential-triple-scale.md)
  the input is F = α(H)/α(A) with Z the collapsed triples. The
  [proper degree argument](2026-12-14-c4-collar-sweep-opposite-domain-degree.md)
  and [boundary comparison](2026-12-14-c4-opposite-boundary-phase-obstruction.md)
  are upstream. See also the [independent audit in PR 220](https://github.com/Ccampbellwitt/SquarePeg/pull/220).
* For the missing edge VQ, V either A or B, one needs Q in E and
  F = αₑ(Q)/α(V) essential. In the opposite-exterior case this follows
  on the **full proper-degree boundary** from
  [the product calculation in PR 216](https://github.com/Ccampbellwitt/SquarePeg/blob/04dabfaa84c490c4506ba92ab5ef6f14e00ac93d/research/2026-12-14-c4-opposite-exterior-boundary-charge.md).
  Indeed the two completion phases relative to V have product extending
  over the surface. Their total boundary windings on a compact exhaustion
  sum to zero. The genuine completion contributes a nonzero integer I,
  so the missing one contributes −I. Taking the quotient instead gives
  charge −2I for Q relative to H. Neither the exterior sign nor this
  missing-edge charge follows merely from essentiality of AH on a
  selected minimum family.

## 1. Moving the physical center

Let A,H take values in E and agree on Z. Assume αₑ(H)/αₑ(A) essential.
For every continuous p: K → Ω put βₚ(Y) = (Y−p)/|Y−p|. Then

    βₚ(H)/βₚ(A) is essential relative to Z.

Here and below p can depend on the entire configuration. First move
the origin in the chart to φ(p) along the radius. No denominator
vanishes and the phase stays 1 on Z. A hypothetical physical lift l
would give a continuous interpolation in the physical plane

    p + ((1−t)|A−p|+t|H−p|) exp(it l) βₚ(A),    0 ≤ t ≤ 1.

It goes from A to H, avoids p, and is constant on Z. Apply φ, take the
direction from φ(p) and divide by the initial direction. Injectivity
gives a relative homotopy from 1 to the translated chart phase, a
contradiction. A continuous family of phases fixed on Z preserves
essentiality on a compact configuration space because nearby slices
have a quotient with a single principal branch zero on Z.

For exact triples put J = κi, κ = ±1, with B−H = J(H−A). At the
nonidentity target ξ = (−1−J)/√2 both incidences occur together. For
some k and a single 0 < t < 1,

    A = B + (1−Jt)(p−B),
    H = B + (1−Jt)(p−B)/(1−J),
    |B−p| = |A−p| + √2 |H−p|,
    |B−p| < |A−B| < √2 |B−p|.

Indeed for u = βₚ(A), x = |A−p| and y = |H−p| one gets
B−p = −Ju(x+√2 y) and t = x/(x+√2 y). These formulas also apply
with H exterior. In the genuine case this recovers the
[angular target of PR 216](https://github.com/Ccampbellwitt/SquarePeg/blob/04dabfaa84c490c4506ba92ab5ef6f14e00ac93d/research/2026-12-14-c4-angular-circumcircle-direction.md).
See [RelativePhase](../SquarePeg/RelativePhase.lean),
[AlignedGeometry](../SquarePeg/AlignedGeometry.lean) and
[AlignedIncidence](../SquarePeg/AlignedIncidence.lean).

## 2. A connected family, even for varying prescriptions

Let T be a compact connected nonempty metric parameter space and K
compact metric, Z closed. Let H₀ be a continuous circle map on T × K,
essential on one slice. Suppose there is a continuous real lift off a
closed set S disjoint from T × Z, zero on T × Z. **One connected
component of S projects onto all T.**

The Lean proof splits any disjoint closed decomposition of S into two
parts by an open neighborhood of the first whose closure misses the
second. Extend the lift on the frontier together with T × Z by Tietze
to a real g. Paste H₀ inside and exp(ig) outside, then reverse the
roles. The product is H₀ exp(ig), so one factor must remain essential
on the distinguished slice. Its lift exists off its corresponding
part by the same pasting with real functions. Thus a finite disjoint
clopen partition must retain an obstruction on one piece. Such a
piece meets every slice by homotopy invariance. If every component
missed a slice, compactness and the equality of components and
quasicomponents would give a finite clopen refinement each of whose
pieces missed a slice, a contradiction.

Taking S to be any nonidentity level gives the required lift by a
branch cut. Applying this to §1 with continuous p(t,k) gives a single
compact connected family of aligned witnesses covering T. There is
no assumption of paths in K or a continuous selection from the
fibers. See [PhaseLocalization](../SquarePeg/PhaseLocalization.lean)
and `moving_family` in [MovingContact](../SquarePeg/MovingContact.lean).

## 3. Absolute obstruction on actual returns

Take a continuous path family P(u,k) from V on Γ to Q in E, constant
in u on Z. Assume αₑ(Q)/α(V) essential **relative** to Z. On the
closed set of genuine contacts P(u,k) in Γ, the phase

    α(P(u,k))/α(V(k))

has **no real lift even without normalization**. If one existed,
extend it to the cylinder by Tietze. Paste its exponential over the
closed interior preimage to the exterior phase over the closed
exterior preimage. The maps agree on the overlap. This homotopy
begins at 1, ends at the assumed essential phase, and stays 1 on
the full cylinder over Z because that cylinder is exterior. This
last observation permits a relative input even when the hypothetical
contact lift assigns different integers to different coincidences.

The absolute obstruction persists on a compact connected family of
physical contact chords. Indeed component lifts would extend to
clopen neighborhoods by Tietze and principal correction, then paste
on a finite disjoint refinement. A lift on the image would pull back.
See [ContactPasting](../SquarePeg/ContactPasting.lean). This verifies
the transfer behind [subedge pasting](https://github.com/Ccampbellwitt/SquarePeg/blob/04dabfaa84c490c4506ba92ab5ef6f14e00ac93d/research/2026-12-14-c4-essential-subedge-contact-pasting.md)
and the [diagonal contact argument](https://github.com/Ccampbellwitt/SquarePeg/blob/04dabfaa84c490c4506ba92ab5ef6f14e00ac93d/research/2026-12-14-c4-global-fourth-contact-degree.md)
under their phase inputs.

Combining §§1–2 on the full contact set, `moving_contact` gives one
compact connected family over every T for any continuous reference
p(t,u,k) in Ω and fixed ξ ≠ 1. At every witness X = P(u,k) is genuine,
X ≠ V and βₚ(X)/βₚ(V) = ξ. For ξ = −1 this places p on the open
segment VX. If Q is strictly exterior away from collapse and P is
the straight side VQ, these are strict returns before Q. In that case

    |VQ| ≥ 2 dist(p,Γ) + dist(Q,Γ).

The first term bounds |VX| and the second bounds |XQ|. The compact
image of p has positive clearance. This does not give a lower bound
independent of the choice of p.

## 4. Geometric consequences and boundary of the result

* [Farthest disks](2026-12-15-c4-farthest-returns.md) use §2 with a
  different exceptional set. One configuration forces **both** straight
  and circular returns, with the same two farthest boundary endpoints.
  This conclusion comes from exterior disconnection. Applying §3 twice
  separately would not identify the two configurations. The
  [signed strip application](2026-12-15-c4-separated-band.md)
  carries the separation across three completion levels at positive scale.
* [Aligned loops](2026-12-14-c4-aligned-loops.md) handle backtracking,
  shifted collars and a boundary limit. The
  [cusp audit](2026-12-14-c4-aligned-obstructions.md) realizes the
  local obstructions on a square-free proper arc of a curve having
  a square elsewhere.
* [Twisted degree](2026-12-14-c4-twisted-physical-degree.md) uses the
  proper exterior component to put two genuine far points in the
  missing-near cases. This has a stronger input than the leg theorem.

None of these arguments forces either perpendicular completion of VX
to be genuine. There is no proved matching of this protected family
to the [nested winding caps](2026-12-13-nested-caps.md) at the same
locations and scales. In particular the [shared-tip hollow model](2026-12-12-connected-return.md)
and [folded radial returns](2026-12-12-folded-return.md) still preclude
inferring such matching from turn counts. The
[adjacent-side degree transfer of PR 221, §28](https://github.com/Ccampbellwitt/SquarePeg/blob/d26b3606858dd4f8d32dfff96e9c0d24fb4d2d17/research/2026-12-14-c4-essential-descent-countermodel.md)
also allows the component carrying protected markers to reach total
collapse. An essential **exact triple** below the critical maximum,
or an actual fourth square vertex at positive scale, remains missing.
