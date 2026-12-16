# Signed phases of the three exterior-triangle contacts

Assume a square-free, positively oriented Jordan curve Γ, interior Ω,
and ρ signed distance positive in Ω. Write α for a positive circle
parameter on Γ extended to the closed exterior by a positive
Schoenflies cylinder. The input from [the side-winding proof](2026-12-16-c4-side-odd-elementary.md)
is the odd integer m, the winding of

    (ρ(P+i(C−P)), ρ(C+i(C−P)))

on ordered distinct boundary pairs as P travels positively once and
C has any fixed forward gap. This note uses paper degree arguments.
It does not infer a square.

## 1. Three signed counts on the same compactification

Use exterior P and actual marks C,B,D in positive independent curve
parameters c,b,d. On the closed exterior take the compact solution
space K of

    E_B=B−P−i(C−P)=0,       E_D=D−C−i(C−P)=0.

It is compact since |C−P|=|D−C| is bounded. A solution on the
boundary of the exterior is a total collapse by square exclusion.
Denote the genuine part by T. All three actual marks on T are
distinct. Both orders on Γ are allowed. For A=C,D,B set

    R_A=α(A)/α(P).

Use domain orientation Re P, Im P, c, b, d and target orientation
two complex blocks E_B,E_D followed by the positive angle of R_A.
The signed degree I_A at (0,0,λ), for any λ on the unit circle
other than 1, satisfies

    (I_C,I_D,I_B)=(m,0,m).

All cut roots are compact and in the open exterior, since R_A=1
at collapse. To compute I_C eliminate the b and d variables by the
positive Jordan charts, keeping the two signed distances of the
predicted positions. This contributes a minus sign. In detail,
in oriented tangent and inward-normal coordinates each actual
mark minus its prediction has a positive tangent variable and
a negative inward-normal residual. The two negatives cancel.
Bringing the two tangent rows together is one transposition.
Putting b,d first in the domain contributes an even permutation.
These charts need no smoothness assumption. One justification is
to approximate the positively parametrized curve uniformly by smooth
regular positive Jordan curves, keeping P in the original exterior
and the parametrization α(P) fixed. Take α(A)=exp(2πia) on each
approximating curve. Uniform approximation keeps all cut roots off
the two exterior boundary circles by compactness, with the outer
circle chosen sufficiently large. The signed distances converge
uniformly on compact sets by preservation of winding off Γ.
For each smooth approximation the signed elimination follows from
tubular coordinates near the two contact sets, then passes to
the limit by degree invariance. Uniform regular approximations
are also obtained by taking conformal images of concentric circles
approaching Γ and approximating the induced increasing boundary
reparametrization by smooth positive diffeomorphisms.

The remaining phase eliminates c with positive orientation, leaving
a planar annulus of P. Its outer boundary has zero winding since
both signs there are negative. Its inner boundary is clockwise,
giving winding −m. Thus I_C=m.

For I_B change to the negative quarter-turn chart with B as first
actual mark. The new equations are iE_B and E_D+(i−1)E_B. The
complex-linear output change preserves real orientation, while
interchanging b and c reverses it. The new boundary prediction
on (P,B) is the ordinary positive prediction on (B,P) with its
two components exchanged, hence has winding −m in the positive
parameter. This proves I_B=m with the original orientations.

For I_D use D as first actual mark and the predictions

    C=P+(1−i)(D−P)/2,       B=P+(1+i)(D−P)/2.

The residuals differ from the original ones by an invertible
complex-linear change. The boundary test swaps components under
interchanging P and D. This interchange is homotopic to the identity
on the ordered pair cylinder, by shifting the starting point and
changing the forward gap. Its winding is therefore zero, giving
I_D=0.

For any continuous p:K→Ω all three conclusions still hold on replacing
R_A by the phase of (A−p)/(P−p). Indeed the Schoenflies parameter
and the angular map about a fixed p differ on the closed exterior
by a function with a global real lift. The difference of its values
at A and P gives a phase homotopy fixed at collapse. Extend the
varying p locally by a disk chart and Tietze, then join to a constant
inside the disk. All homotopies keep the cuts away from collapse.

## 2. Real lifts on genuine contacts and confinement of degree

Each R_A has a real lift in turns on all of T. For C use

    C−P=−i(D−C).

The direction of D−C divided by α(C) has a lift on the ordered
chord cylinder, since the chord direction has degree one there
(the Jordan chord angle lemma). For fixed p in Ω the phase of
(C−P)/(p−P) has a lift on Γ times the open exterior. Its two
generator windings vanish, since an exterior point has boundary
index zero and C,p lie in the same complementary component of
every sufficiently large circle. The direction of p−P divided
by α(P) also lifts. Combining these formulas gives a real lift r_C.
One may choose

    r_D=r_C+g(C,D),         r_B=r_C+g(C,B),

where g is the positive forward parameter gap in (0,1). In either
actual order the three lifts have total spread strictly below one.
The same lift assertion for angular ratios follows by the previous
homotopies. Nothing here provides a lift continuous across collapse.

Each individual α(C) also lifts on T under the square-free assumption.
Indeed the global side test on the directed chord (C,D) has second
prediction B on Γ and first prediction P exterior. The normalized
test is constant (−1,0). Dividing the normalized test by α(C)^m
has a real lift on the ordered chord cylinder by its winding. Since
m is nonzero, this gives a lift of α(C) on each preimage of a fixed
m-th-root choice, with the finite choices clopen. Thus α(P), α(B)
and α(D) all lift too. In particular no compact family of genuine
marked triples can already carry a nonliftable exterior P projection.

A clopen subset of K disjoint from collapse contributes zero to
every I_A. Contract the real lift there to zero, with no roots
escaping across the isolating boundary. More explicitly, on a
compact isolator extend the lift from the compact zero set by
Tietze and use the principal small discrepancy to match the
original phase on a neighborhood of that set. Degree is unchanged
by replacing a phase by any other agreeing on the residual zeros.
This also holds for any clopen subset of a truncated space
K_η={|C−P|≥η} that misses the cutoff face.

## 3. One genuine component with distinct lift limits

Fix A=C or B and fix a lift r_A as above. The inverse image of all
half-integers is compact in T, since it is the cut R_A=−1 in K.
Consequently only finitely many half-levels occur. Split the cut
by half-level and by the two possible orders of C,D,B along Γ.
At least one half-level h and one order have odd localized degree.

There is a connected set in T of that order, meeting r_A=h,
whose closure contains two sequences with |C−P| tending to zero
and r_A tending to integers on opposite sides of h.

To prove this, choose decreasing η_j→0 below the minimum side
length on the full half-level cut. Use the compact root spaces
K_j of the chosen order with |C−P|≥η_j. Give every clopen subset
its mod-two localized degree on the chosen h cut. These weights
are preserved by restriction from K_j to K_i for i<j because the
full cut is common to all truncations. An odd clopen piece of K_j
must meet the face |C−P|=η_j with r_A<h and with r_A>h. Otherwise
homotope the real lift on this piece to a constant on the single
side of the cut seen at that face, or to either side if the face
is empty. Use the local scalar test r_A−h, with lift extensions
as in §2. It has no zero on that face throughout, so its localized
degree would be zero.

For completeness, enumerate the clopens of each K_j, countably
many by compact metrizability, and take their successively refining
finite partitions. For n large choose an odd cell of partition
number n in K_n. Restrict to K_(n−1), refine by its partition
number n and keep one odd intersection. Continue downwards.
At every fixed j the resulting nonempty compact sets, indexed
by n≥j, have a diagonal subsequence converging in Hausdorff
distance. The limits are nested and each lies in one component
of K_j by compact quasicomponent separation. Each retains the cut
and the two opposite cutoff-face hits, since the cutoff face is
compact and disjoint from the cut. Those containing components
are nested and their union is the desired connected set. Its
r_A values are bounded because it is connected and only finitely
many half-integers occur anywhere. Thus subsequences of both
cutoff-face hits tend to finite real values. They are integers
since R_A tends uniformly to one at collapse, and they lie on
opposite sides of h.

All three lifts are bounded on this set, with integer subsequential
limits along each collapse sequence. If the actual order is C,D,B,
each limiting vector is of one of the forms

    (k,k,k),       (k,k,k+1),       (k,k+1,k+1).

The three alternatives distinguish the long actual gap at collapse.
In the other order interchange D and B. For instance the change
(1,0,1) is allowed between (0,1,1) and (1,1,2) in the first order.
The signed vector from §1 alone therefore does not contradict
these order constraints.

## 4. A test for a failed radial ordering shortcut

Take the probe p=0, P=1, C=2, D=2+i, B=1+i. The mark C has
relative phase one and is the median of the three contact radii.
More generally if P,C are on one positive radial ray, then

    |B|²−|C|²=2|P|(|P|−|C|),      |D|²−|C|²=|C−P|².

Thus C is nearest when closer than P, median when farther. The
other acute role gives the same alternatives. The example can be
realized with an exterior P and interior p on a polygonal Jordan
curve, by taking the simple positive polygon through the successive
vertices −1−i, 1/2−i, 1/2+i/2, 3/2+i/2, 3/2−i, 2−i, 2, 2+i,
1+i, −1+i. Its inward notch contains P, while p lies in the disk. This
test concerns only the radial implication, without square exclusion.

## 5. Universal coverage by one genuine component

Select A=C in §3. Write X_j for the nested connected compact subsets
of T supplied there, and X for their union. Take the two sequences
at the cutoff faces and fix a subsequence with limiting integers
l<h<u for r_C. The same X works for every continuous assignment
p:K→Ω and for every λ≠1. In fact X contains a contact with
the phase of (C−p)/(P−p) equal to λ. Among the possible choices
λ=−1 puts p on the open segment PC, and λ=exp(−3πi/4) puts p on
the minor circumcircle arc PC. Thus one genuine connected family
with one actual parameter order covers the entire Jordan interior
by its open PC segments and again by these open circular arcs.

To see this, lift the homotopy of §1 starting at the identity
correction. Its terminal lift correction, in turns, is continuous
on K and zero at every collapse. Therefore the new real lift
on X still tends to l and u on the chosen sequences. Connectedness
gives every real intermediate value. This applies unchanged
to any moving phase target exp(2πi v(x)) with v continuous
on K and taking values in (0,1), by subtracting l+v(x) from
the corrected real lift.

Here is the joint statement with unambiguous notation. Let Y be any
compact connected metric space. Allow both p and v to be continuous
on Y×K with values in Ω and (0,1). Some single compact connected
set in Y×X_j for a sufficiently large j covers all Y and satisfies

    phase((C−p)/(P−p)) = exp(2πi v)

throughout. Indeed, let c(y,x) be the lift correction on Y×K.
The construction in §1 is joint in p, using a fixed disk chart.
The scalar

    f(y,x)=r_C(x)+c(y,x)−(l+v(y,x))

has opposite strict signs at the two chosen cutoff members of X_j,
uniformly in y, for all sufficiently late indices of the subsequence.
Compactness and c=0 on collapse give uniformity. Apply [Exchange.continuum_projection](../SquarePeg/RootProjection.lean)
to f and these two fixed members. This gives the required
connected compact subset at f=0. No positive
lower leg bound uniform over all probes approaching the boundary
is asserted.

For a further formulation put O=(P+D)/2, z=(p−O)/(D−O). In this
square frame the four punctures P,C,D,B are −1,−i,1,i. For every
fixed continuous p:K→Ω the connected compact set

    Z = closure {z(x) : x∈X}

in the Riemann sphere separates −1 from −i. Indeed it omits
all four punctures, since the image of p has positive clearance
from Γ, P is exterior and the sizes of all squares are bounded.
Every collapse limit gives z=∞. If a path from −1 to −i missed Z,
the phase of (z+i)/(z+1) would have a real lift on Z vanishing
at infinity. For example vary the numerator puncture along that
path and lift the resulting homotopy starting at the constant
phase one. On X this lift would differ by a constant integer from
the angular lift just constructed. This contradicts the two
distinct limiting integers. The same separation argument holds
for any two labels among P,C,D,B whose limiting integers change
by different amounts, with r_P=0. A nonzero change for B or D
on this particular component has not been shown.

The argument is relative to the compactification. A moving p
defined only on T with no extension or positive clearance at
collapse need not have the stated zero limiting correction.
