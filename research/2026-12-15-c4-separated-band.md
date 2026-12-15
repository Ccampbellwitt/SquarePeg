# C4-G · One connected family across the three completion levels

Paper-level consequence of the [signed phase-band comparison in PR 216](https://github.com/Ccampbellwitt/SquarePeg/blob/04dabfaa84c490c4506ba92ab5ef6f14e00ac93d/research/2026-12-14-c4-signed-phase-band-essential-interior-transfer.md)
and [farthest-disk separation](2026-12-15-c4-farthest-returns.md).
The comparison is a hypothesis here. In particular this argument concerns
the selected-interior, opposite-exterior case. C4 and ROOT remain open.

## The actual strip

Keep the full positively ordered band of the cited comparison on the
open chord cylinder. The diagonal endpoints A,B are genuine and distinct.
Write C,D for the ordered perpendicular completions, and h for the
continuous real phase normalized there. In increasing order the four
cuts are c,a,b,d with successive gaps π/2. The signed comparison gives

    W_b(C) − W_a(D) = I ≠ 0,

using cut winding of the indicated completion relative to A. Use the
following choice, retaining the entire indicated closed strip in the
open cylinder.

| Nonzero winding | Completion Y | Lower cut | Middle cut | Upper cut |
|---|---|---|---|---|
| W_b(C) | C | c | a | b |
| W_a(D) | D | a | b | d |

Write [l,r] for the chosen strip levels and m for the middle cut.
Y belongs to the finite closed exterior E throughout. At l and r
it is genuine and the other completion has opposite missing signs at
the two ends. At m the other completion is genuine and Y is strictly
exterior. Put F = αₑ(Y)/α(A). As the ordered chord collapses, F
tends uniformly to 1, regardless of any oscillation in h.

**Claim.** There is a single compact connected family of genuine
diagonals projecting by h onto [l,r], with a uniform positive lower
bound on |AB|. Throughout this family A and Y are separated in

    E ∩ {x : |x−A| < max_{w∈Γ}|w−A|}.

At both ends the two genuine arcs from A to Y each attain the full
farthest distance from A. At the middle cut there are two distinct
extra genuine contacts on the same configuration, on the open
straight side AY and the open minor circumcircle arc AY. They are
separated from A on Γ by a common pair of farthest points.

## Winding on the strip

Here are details making the use of the cut comparison precise.
Close the strip in the compact ordered cylinder and keep both ends
of the cylinder distinct. A continuous phase G on this compact set
equal to 1 at collapse can be extended to a neighborhood by Tietze
on its real and imaginary parts and normalization. Include both
diagonal circles with value 1 before extending. Flatten G to 1 in
smaller diagonal collars with a cutoff times its small principal
argument. Restrict to a compact truncated cylinder with its boundary
in those collars. On this cylinder the exact closed strip is compact.
Small margins in h therefore still lie in the extension neighborhood.

Measure W(G) on any sufficiently close regular approximation to any
cut q in [l,r], oriented as a boundary of a sublevel set. This means
a regular level near q of a uniformly close smooth approximation to h
on the truncation, also transverse to its boundary. For two ordered
cuts of one approximation the substrip between them has the phase
defined throughout and phase 1 on the cylinder edges. Its oriented
boundary winding is zero. Thus both cuts give the same integer.
Different approximations give the same result by comparison to a
common slightly lower regular cut still within the extension margin.
Indeed the sublevel sets are then nested with separated level sets,
and the same boundary argument applies to their difference. Shrinking
margins and comparing sufficiently accurate approximations handles
any two choices of extensions, since their quotient has a small
principal argument near the compact strip. Collar and truncation
choices can first be made common for any finite list of phases.
Changing the flattening in the collars contributes zero by principal
correction, and extra cylinder ends where the map is 1 contribute
zero. This defines an additive winding under products, agreeing for
F with the nonzero winding in the table.

If G admits a real lift zero at collapse on a **single exact cut**
together with the diagonal circles, then W(G)=0. Extend the lift
from that closed set by Tietze. Its exponential differs from G by
a quotient close to 1 on sufficiently close approximating cuts,
by compactness away from the collars and smallness on the collars.
Principal correction lifts the flattened map there. The corrected
lift vanishes at cut endpoints since there the flattened map is 1
and the lift is small. Hence all cut circle and arc windings vanish.
This also covers a cut avoided by the whole strip.

## Localization on separated configurations

At every point of the strip, |AY| = |AB|/√2. Thus A and Y lie strictly
inside the prescribed open disk, even at collapse. The separated
subset S is closed in the compactified strip. It misses collapse,
because A=Y there and nearby points can be joined in a small exterior
neighborhood. On its complement the exterior-path construction gives
a continuous real lift f of F zero on the diagonal circles. If S were
empty the winding would vanish.

If no connected component of S projects onto [l,r], a finite disjoint
clopen partition of S exists with each piece missing some exact level.
Indeed S is compact away from collapse, h is continuous there, and
each component missing a closed fiber has a clopen neighborhood
missing it. Choose nonnegative continuous weights summing to one
on the compactified strip, equal to the corresponding unit vector
near each piece. Extend exp(2πi ηⱼ f) across S by F on piece j and
1 on all other pieces, as in the farthest-disk argument, using turns.
Each resulting Gⱼ lifts on its missed cut by ηⱼ f and zero near the
other pieces, with lift zero on the diagonal circles. Hence each
W(Gⱼ) vanishes. Their product is F, contradicting W(F) ≠ 0.

The resulting component is compact and avoids collapse, so |AB| has
a positive minimum there. The entire closed diameter disk of AY
has clearance at least (1−1/√2)|AB| from the farthest circle. The
uniform interior penetration and common farthest points follow
from the farthest-disk proof. At m the two paths meet only at A,Y
and their last contacts are interior to the paths because Y is
strictly exterior. Neither other square vertex is on these open paths.

## Limit of the inference

The component connects two opposite missing signs and passes through
a genuine configuration with at least five distinct boundary points.
Between cuts only A,B are necessarily genuine vertices of the original
square. In particular a change of sign for the other completion occurs
where Y is exterior. The new chord from A to a return has no established
perpendicular completion on Γ. The argument uses the whole strip and
does not survive a length cutoff without controlling the new boundary
winding. It gives neither a smaller essential family of exact triples
nor an inscribed square.
