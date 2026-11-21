# Square Peg Conjecture — Rounds 379–381
## An exact radial-transport identity and the gradient-driven polarity splitting of a double spiral

**Date:** 2026-10-20. **Status:** The squared-radius identity and its integral reformulation are exact theorems. A local Taylor normal form and high-precision numerical tests give a pitch-derivative polarity law for the explicit logarithmic double spiral. The full asymptotic remainder estimate is described, but **not independently interval-certified or formalized**. No four-vertex square enumeration is used. The unrestricted Square Peg Conjecture remains open.

### 1. Geometry and the exact transport identity

Let `a,b` be distinct points in the complex plane, `w=b-a`, and define the completed corners of their counterclockwise square by

    c = a + i w,
    v = b + i w.

A Pythagorean identity holds without any smoothness assumptions:

    |c|^2 - |v|^2 = |a|^2 - |b|^2.                              (1)

Indeed, the terms linear in `iw` cancel after subtracting because `w` is perpendicular to `iw`.

Now suppose the *first* and *second* chosen boundary strands are radial graphs, with radii `U(theta)` and `V(theta)`, respectively. Work in coordinates rotated so the starting angle is `t`. Set

    a = U(t),  b = V(t+eps) exp(i eps),
    phi_c = arg(c),  phi_v = arg(v).

Assume the third corner makes an exact contact with the first radial sheet, i.e.

    |c| = U(t+phi_c).

Subtract the square of the second sheet's radius from (1). We get the EXACT formula

    |v|^2 - V(t+phi_v)^2
       = U(t+phi_c)^2 - U(t)^2
       + V(t+eps)^2 - V(t+phi_v)^2.                              (2)

When `phi_c<0` and `phi_v<eps`, and `U,V` are decreasing, the right side is a competition between TWO positive radial-loss integrals:

    I_U = integral_{t+phi_c}^t -[U(x)^2]' dx,
    I_V = integral_{t+phi_v}^{t+eps} -[V(x)^2]' dx,

    |v|^2 - V(t+phi_v)^2 = I_U - I_V.                            (3)

Because all radii are positive, the sign of this difference is exactly the sign of the fourth-corner radial residual `|v|-V(t+phi_v)`. Thus an apparent four-point question reduces to **a difference of two one-dimensional radial decay integrals**, conditioned on one three-point contact. Equations (1)–(3) do not count squares.

### 2. Actual logarithmic double spiral

Take

    r(t)=1/log(e+t),
    q(t)=[r(t)+r(t+2*pi)]/2,
    d(t)=[r(t)-r(t+2*pi)]/2 > 0.

There are two successive gaps of identical width:

    upper/lower sheets:  A_k = r(t),    B_k = q(t) = r(t)-d(t),
                         B_k = q(t),  A_{k+1} = r(t+2*pi)=q(t)-d(t).

The first ribbon is the interior of the Jordan domain; the second ribbon is the exterior. Both gap widths have the SAME function `d(t)`, with `d'(t)<0`.

For each upper/lower pair `(U,V)` define a locally small positive `eps` by the **single** contact equation

    |U(t)+i(V(t+eps)e^{i eps}-U(t))| = U(t+phi_c).

The fourth residual remains unconstrained. Define `R=U(t)`, `h=d(t)/R`. The expansion of the contact equation yields a locally unique solution

    eps_*(t)/h^2 -> kappa = 1/2 - 1/pi = 0.181690113816...

for both ribbons as `t->infinity`.

**Formal leading-order pitch law:**

    fourth_radial_residual  ~  -d'(t) d(t) / U(t)  > 0.            (4)

For our `r(t)`,

    d(t) ~ pi/[t(log t)^2],    -d'(t) ~ pi/[t^2 (log t)^2],
    R~1/log t,

hence

    fourth_radial_residual ~ pi^2/[t^3 (log t)^3].               (5)

This is a delicate small correction, much smaller than the pitch `d(t)` itself. It is impossible to read reliably from ordinary double-precision geometry at deep turns.

### 3. Why the pitch derivative appears

Normalize the upper radius to 1 and write `h=d/R`. Let the upper radial slope be `U'(t)/R=-c h` and the gap derivative `d'(t)/R=k h^2`; the actual double spiral has `c -> 1/pi` and `k` slowly negative, of order `-log t`.

For the local linear-radial model

    U(theta)=1-c h theta,
    V(theta)=1-h-(c h+k h^2)theta,

seek a contact with

    eps=E2 h^2+E3 h^3 + ...

A symbolic expansion of the first-corner residual is

    F_c/R=(1/2-c-E2)h^2+(E2-E3)h^3+O(h^4).

Thus the contact sets `E2=E3=1/2-c`. For the fourth corner,

    F_v/R=(1/2-c-E2)h^2+(1/2-c-k-E3)h^3+O(h^4).

Imposing the contact leaves

    F_v/R=-k h^3+O(h^4)
         =-[d'(t)/R] [d(t)/R] + O(h^4).

The entire constant-pitch cubic term cancels algebraically: the leading effect comes from how the separation between the two radial sheets *changes with angle*.

**Remainder qualification:** in the actual nonlinear `r`, second derivatives give additional errors (e.g. terms of size `O(R h^3/t)`), but these are asymptotically smaller than `|d'|d/R` because `h ~ pi/(t log t)`. A fully formal theorem would need uniform Taylor remainder bounds for `eps=O(h^2)`; the present scripts test the prediction at high precision, not with rigorous interval enclosures.

### 4. What the two ribbons actually do

The numerical tables find, for each selected large `t`, a locally small contact in both ribbons.

- On **A-to-B interior ribbon**, the uncontacted fourth corner is radially *outward* of the lower B sheet, hence *inside* the Jordan domain.
- On **B-to-next-A exterior ribbon**, the fourth corner is again radially *outward* of the lower sheet, but now lies *outside* the Jordan domain.

Their positive radial excesses become asymptotically equal. In particular, the geometric penetration signs are opposite even though the gap gradient is the same.

**Do not infer winding cancellation from this.** Signed-distance coordinates also reverse across alternating ribbons: schematically, the target pairs `(f(c),f(v))` in corresponding local charts differ by an overall minus sign. Rotation of the target plane by 180 degrees has determinant `+1` and preserves winding orientation. Local fourth-corner polarity is NOT a substitute for tracking oriented crossings of a complete, closed parameter loop.

The global Square Peg Conjecture still requires full boundary-flux or homotopy control, including what happens as the chord separation tends to zero. We have not proved that the two ribbons cancel their local winding contribution.

### 5. Files and reproducibility

- `square_peg_round379_gap_transport.py`: proves the cubic local-model cancellation symbolically with SymPy; numerically finds three-point contacts and tests exact identity with 85-digit mpmath arithmetic.
- `square_peg_round379_gap_transport.csv`: contact, normalization and integrated-identity diagnostics.
- `square_peg_round380_two_ribbon.py`: repeats the experiment on interior and exterior ribbons.
- `square_peg_round380_two_ribbon.csv`: side-by-side polarity and residual comparisons.

All numerical checks have finite samples and are not machine-checked interval certifications. They are meant to check, not silently replace, the analytic proof obligations.

### Reference

Cole Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths* (2023), https://arxiv.org/abs/2301.01340 (square-free Jordan curves would have odd bad wrapping number, and have a square envelope). Li and Pan, *Rectangular Pegs on Jordan Curves of Finite p-Variation* (2026), https://arxiv.org/abs/2609.04918 (covers finite p-variation below 2, not arbitrary Jordan curves).