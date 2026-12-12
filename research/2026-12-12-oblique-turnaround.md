# Phase confinement on a genuine shallow return

This paper-level argument strengthens [the affine model in §5](2026-12-11-winding-turnaround-consolidation.md).
It uses a single reference, allows radial backtracking, and needs only a fixed minimum turn count for the exact model.
[ObliquePhase.lean](../SquarePeg/ObliquePhase.lean) supplies algebra only.
The [connected return](2026-12-12-connected-return.md) explains why confinement alone cannot finish C4.

## Statement

Work in normalized complex coordinates. Write s for squared radius and
φ = k(s−1) − θ for phase with a continuous real angular lift.
Suppose a genuine reference passage crosses from s=1 to s=1+η,
0<η≤.01, staying in this band with |φ|≤ε.
Fix 100/k ≤ t ≤ η/10 and ε ≤ t²/100.
On any genuine continuous path starting at the inner reference endpoint,
use the matching lift. As long as the path remains in

    1 − t/10 ≤ s ≤ 1 + η − 4t,

a square-free set must satisfy |φ| < 5t².
More generally the same conclusion holds starting anywhere in this layer with |φ|≤ε.
At a first violation an exact square has normalized side at least .9t.
All passages can be part of one curve, with no disjointness assumptions.

## Proof

Trim the path from its start to the first violation. Rotate with its point A so A=r=√s.
For the positive violation take v=x−iy with x in [.9,1.1]t and y in [.4,.6]t.
For the negative violation exchange the intervals. Put

    B=r+v, D=r+iv, C=r+(1+i)v,
    u=2rx+x²+y², w=2ry+x²+y².

Their squared radii are s+u, s+w, s+u+w respectively. Since .999<r<1.006
and t≤.001, both increments exceed .79t and their sum is below 3.5t.
Thus each predicted point lies strictly inside the reference band.
Write β for each point's principal argument in this rotating frame, all of modulus <.01.
For Ψ=β_B+β_D−β_C the real and imaginary parts of BD conjugate(C) are

    P=(r+x+y)(r²+r(x+y)+x²+y²),
    Q=(x−y)(r(x+y)+x²+y²).

Hence Ψ=atan(Q/P) with the sign of the desired violation.
Indeed |Q|≥.3·1.3·.999 t², 0.99<P<1.1 and |Q|/P≤max(x,y)²/r².
Using z/2≤atan z≤z for 0≤z≤1 gives .15t²<|Ψ|<2t².

Use the two box variables, the path parameter, and three independent parameters
on the reference, one per predicted point. Denote actual reference data by s_i, φ_i.
Take three residuals s_i minus the predicted squared radii. They have strict opposite
signs on the three pairs of reference faces. For x,y take

    F_B = ku + φ_A − φ_B − β_B − 2πm,
    F_D = kw + φ_A − φ_D − β_D − 2πn,

where 2πm,2πn are nearest lattice values to twice k times the respective interval midpoints.
On each low and high face the corresponding increment differs from twice its midpoint
by at least .18t in the prescribed direction (the r and quadratic corrections total <.016t).
Thus .18kt≥18 dominates rounding by π and the remaining errors.
The final residual is

    Ψ − φ_A + φ_B + φ_D − φ_C.

At the start it has the sign of Ψ since 4ε<.15t².
At the violation it has the opposite sign even after 3ε error.
Poincaré–Miranda gives simultaneous zeros. With the radii matched, F_B and F_D
give exact angles modulo 2π. Adding them and the last residual gives
k(u+w)+φ_A−φ_C−β_C−2π(m+n), giving the last angle.
All four contacts are genuine and |v|≥.9t. No inverse radial parametrization is used.

## Consequences and limits

For an exact arm take t=100/k to obtain a phase bound 50000/k² through the layer.
Taking t=η/10 instead gives inward clearance η/100. In particular in the hollow
example of PR203 with kη=2πN≥1000, the second inner endpoint has s=1+π/k
and phase an odd multiple of π. **Every** connector staying in the latter layer
forces a square, including the original radial segment even for exponentially small η.
The earlier kη² requirement came from a choice of edge direction.

If the connector exits first, the bound holds up to that exit only. The lift identity
forces absolute angular change at least k times the absolute squared-radius change
minus 5t²+ε up to that point. This gives no bound on subsequent cancellation.
Iterating on the resulting passage would require new reference coverage and control
of the three phase errors at the starting face. The proof does not grant these.
Neither arbitrary paired winding nor the [distributed extraction](2026-12-11-phase-rank-global-winding.md)
supplies this reference in general. C4 remains open.

## What survives without a phase model

Here is a separate counting reduction for a simple proper passage across a positive
annular window with absolute net angular advance H. Divide its squared-radius interval
into N equal cells. Fix L>0. Either some subpassage in at most two consecutive
cells has angular oscillation at least L, or a single oriented cell has at least

    ceil(floor(H/(3L))/(2N))

disjoint proper crossings whose lifted angle ranges have pairwise distance at least L.

Indeed start at the lower level (reverse if needed), and repeatedly stop at the first
hit of either neighboring grid level until reaching the upper boundary. Uniform
continuity makes the number of steps finite. Each step stays in at most two cells.
Mark first hits of successive multiples of 3L measured from the initial angle in
the direction of net advance. Assign a mark at a step boundary to the preceding step.
In the second case no step gets two marks and the entire angle ranges of marked steps
are separated by at least L. Among the 2N oriented edges one recurs as claimed.
Trim each selected step at its last visit to the starting level before hitting the
target. The resulting crossings stay in their cell with interiors off both boundaries.

Thus in the two separated windows of PR204 §4, for proper passages instead of graphs,
take N of order log(1/R) large enough that even two cells meet the half-width bound,
and L of the same order exceeding the propagation loss and fixed-curve bound.
If both windows give the first alternative, the same nearby-band propagation applies
under PR204's coverage hypotheses. Otherwise one supplies order H/log²(1/R)
repeated crossings for large H/log²(1/R). Lift separation gives no physical
clearance modulo 2π and does not imply the phase estimate above.
