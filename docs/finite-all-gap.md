# A finite negative-pitch chart retains both all-gap charges

**Conditional paper theorem.** Let
\[
 g(u)=|u|\exp(i(\pi\,1_{u<0}+2\pi\log_2|u|)),\quad g(0)=0,
 \qquad -1\le u\le1.
\]
Fix complementary clearance 0<R<1. There exist positive
ε,d,b with d<b and a central parameter interval such that
the following holds. Suppose a positive Jordan curve contains,
in traversal order and after a direct similarity, a parametrized
arc λ on [-1,1] with sup|λ-g|<ε. Its complementary arc
misses B(0,R). Under square exclusion the actual curve has
both the fixed reverse-interior AQ-marked class of
[all-gap-charge](all-gap-charge.md) and a reverse-exterior
class, with the same true observer labels n=(0,1,0), at
fixed side d. Each has odd all-gap degree in a common cell
of protected B cuts. Each fixed-seed continuation leaves
the cell through side≥b and reaches arbitrarily small sides
outside the cell. They may be [synchronized](synchronized-caps.md)
on a joint continuum, with equal size below b and both sizes≥b
otherwise. Both terminal physical limits are outside the cell.
This is a finite chart result with an arbitrary smaller core,
not fourth contact.

## 1. Complete two-sign fixed-side profile

Use C=A+i(B−A), s=|B−A|, Q=B+C−A. The [outward
interval test](../tests/test_all_gap_markers.py) certifies
all 152 normalized positive-size diagonal roots, including
the all-root bound |V|²<16s² for every genuine V about the
tip. A lost A or Q would require equal-radius arms differing
by 90° or 270°; a lost B or C gives untwisted differences
135° or 225° up to sign, not the required 0°/180° offsets.
The exact shape roots are transverse and scale changes
side linearly, so each isolated root at fixed side has odd
local degree in the three true parameters.

For reverse order with n=(0,1,0):

| Prediction | Middle mark | q | Count |
|---|---|---|---:|
| interior | B | (0,1,0) | 11 |
| interior | A | (0,1,0) | 2 |
| interior | B | (−1,1,1) | 2 |
| exterior | B | (−1,1,0) | 9 |
| exterior | B | (0,0,0) | 2 |
| exterior | A | (0,0,0) | 6 |

q lists positive arc/chord windings about Q. The AQ fiber
is +1 in the first two rows, hence their 13 roots give odd
degree. The fourth row gives odd exterior degree (signed
+1 in the enumeration); its marker vector is zero. Do not
assume an exterior segment mark. The new exterior test
recomputes short-arc ray crossings with total winding zero.

## 2. Uniform protected cuts

Argue on a countersequence of oriented isolated approximations
with errors tending to zero. Choose two exterior disk centers
near the smooth fixed model parameters ±u_0, u_0>0 small
relative to R. They have unique nearest model points there
and positive distances, with disks in the local comparison
ball. Regular smooth embedded arms away from zero and
compact separation ensure the choice. At late curves the
same centers are exterior; their nearest actual points
are on the known arc, parameters tend to ±u_0, and disk
radii stay bounded below.

Local inside/outside readings converge with arbitrary remote
completion: for two points of the comparison ball off the
trace the difference of windings is eventually the same as
for the closed reference model. Uniform straight homotopy
of local arcs misses both points and endpoint connectors
and remote completion paths miss the ball. Their difference
has zero winding difference about the two points. Calibrate
at one model inside and one outside point (difference one).
Actual positive Jordan windings are 0 or 1, hence absolute
values agree; compare to any other model off-trace target.
This also gives sign convergence at converging targets off
the limiting trace.

There is a common b>0 such that all late approximations
exclude a selected B at either cut for every s≤b, independently
of gap role and Q sign. Otherwise take s→0 at a cut.
All true marks tend to the same smooth model point; uniform
parametrized convergence and model injectivity put them in
a shrinking local parameter interval. The short local arc
between the other two true marks has diameter tending to
zero. Push its open part arbitrarily slightly into the
actual interior, using a closed disk homeomorphism separately
on each curve with endpoints fixed. It avoids B even if B
is on the short arc. No uniform modulus of the homeomorphisms
is needed; the new diameter still tends to zero. The fixed
positive exterior disk radius confines directions to width
<240°. This path computes the unique true-observer lift in
the closed Jordan domain minus B and excludes the required
315° turn. This proves uniform cut protection.

## 3. Transfer of actual fixed-side degree

Choose fixed d∈(0,b) so small that all exact roots at d
lie well inside the central cell (4d<u_0/4), and any
triangle with B between the cuts is local. Retain ALL cyclic
gaps. On the known parameter arc use the continuous three-real-row
map (C−A−i(B−A), |B−A|−d). Uniform parametrized convergence
gives uniform map convergence on compact parameter domains.
Every approximate root with B between the cuts has a
subsequential exact model root there: all vertices are within
√2d of B, the complement misses the ball, and fixed positive
d rules out true collisions. Hence every such root is in a
small disjoint box around one of the complete exact roots,
with boundaries clear. Straight interpolation of residuals
preserves the local box degrees. We do NOT assume interpolated
arcs are embeddings or assign labels during the homotopy.

At actual roots near an exact root, discrete order and
winding labels agree. For true observers the two short local
arcs missing their observer converge uniformly and stay away
from it; argument differences converge, and the long arc is
determined by the total n identity. For Q the short arc/chord
calculation works since exact Q misses the trace and the sign
converges; the long arc is determined by the total inside
indicator. These discrete labels therefore agree exactly.
The interior AQ scalar fiber degree is +1 when q=(0,1,0),
including repeated crossings in a perturbed curve; endpoints
are clear. By the marked product theorem its actual marked
degree is odd. The unmarked exterior q=(−1,1,0) degree is
odd too. Both hold at the same fixed d and common B cell.
The countersequence argument yields a finite tolerance ε.
No numerical ε is required.

## 4. Global paired excursion and scope

Use the original no-gap-wall cap separately for the two actual
classes. Their original seeds have B well inside the cell;
their remote limits outside it are physically separated from
the initial central cluster on the fixed curve by injectivity.
The synchronized continuation has both signs and equal sides
at the remote low visits, retaining both seeds, but neither
a common observer, common base, common remote limit nor a
square follows.

Euclid computed the exterior refinements and independently
audited changing tangent cuts and long-arc labels. Lead
developed the uniform fixed-side transfer using the finite
chart approach of [PR #287](https://github.com/Ccampbellwitt/SquarePeg/pull/287).
The expanded exact Python regression passed locally. This
geometric transfer remains at paper level.
