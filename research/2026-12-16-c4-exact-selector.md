# Exact exterior selector at t = −1

Use the exterior degree, angular chart and finite-grid conventions of
[the positive-order calculation](2026-12-16-c4-exterior-positive.md) §§1–3. Require positive order C,D,B after deleting P.
For the actual right triple and also at a boundary square put

    p=χ(P,B)−χ(P,C)−1/4,   v=χ(D,C)−χ(D,B)−1/4,   t=p+v,
    U_C=χ(P,B)−χ(C,D),     U_D=U_C+g(C,D),     U_B=U_C+g(C,B).

Both p,v are integers by the fixed quarter turns. By the swap identity
on C,D,B and additivity g(C,B)=g(C,D)+g(D,B), t equals x+y of
the positive-order calculation §5. Since B−P=D−C, the three U lift α(A)/α(P).
At the cuts U_A=n+1/3 count the following cases modulo two.

    C      t=0 and n odd
    B      t=0 and n even
    D      t=−1 and n odd

Then the total is odd. Indeed use a_j,t_j,g_j,N of the positive-order calculation
§2, with geometric vertex j as root P. The swap of the preceding
chord gives χ(P,B)=a_(j−1)+1/2−g_(j−1), and similarly
χ(D,C)=a_(j+1)+1/2−g_(j+1). Thus

    p=t_(j−1), v=t_(j+1), U_C=p+t_j+g_j.

Write m_j=t_(j−1)+t_j and T_j=t_(j−1)+t_(j+1). The floors for C,D,B
are m_j, m_j+floor(g_j+g_(j+1)), m_j+N−1 respectively, using positive
remaining order and 0<g_(j+3)<1. In particular the selected arrows are
locally constant even at boundary squares. All integer conditions on
T_j below are exact, whereas incidences use parity.

In positive order N=1 so T_(j+1)=−T_j and m_(j+2)=−m_j since Σ t_i=0.
The D arrows are paired with their reverses by these equalities.
If T_j=0 then every root has outgoing acute count one and incoming
acute count m_(j−1)+1+m_(j+1)=1 mod two. Otherwise none occur.

In mixed parameter order 0,2,1,3 only roots 1,2 are allowed and N=2.
Their D-floor corrections are 1,0 respectively, by the relative order
of V_j,V_(j+1),V_(j+2). We have T_1+T_2=−1. At either allowed root
with T_j=0 both acute arrows have indicator m_j mod two. If T_1=0
then m_1=m_2 mod two since t_0+t_2=0, so the only possible arrows
are 1→2, 1→0, 2→0 all with this indicator. If T_1=−1 then m_1+1=m_2
mod two and the only possible arrows are 2→3, 2→1, 1→3 with this common
indicator. All other T_1 give no arrows. This covers all mixed orders
up to cyclic relabeling. Reverse order has no allowed root.

Every vertex therefore has even incidence. At the initial ellipse
all t_j vanish by the circle limit, so only B arrows occur. The
ellipse and grid argument of the positive-order calculation §3 gives odd total.
There are only finitely many integer labels on the compact cut roots
as phase 1/3 excludes total collapse. The transfer therefore supplies
either a positive acute family at t=0 or a positive D family with exact
t=x+y=−1 and odd integer level U_D=n+1/3. No terminal access assumption
is required. This excludes D contributions from t=0 families, but does
not alone exclude all D families.

In this calculation each allowed root contributes its own arrows.
The degree argument concerns a single odd total across the three
tested contacts. A family chosen using the D cut can also have an
acute lift change. In that event it gives an acute covering at t=−1.

## Exact orbit constraint

For each cut let w=floor(U_A)−p. On integer pairs set U(p,w)=(w−1,−p).
It has orbits of length four since U²(p,w)=(−1−p,1−w).
Explicitly on the entire positive triple space introduce the integer
q=χ(P,D)−χ(P,C)−1/8 and r_C=χ(P,D)−χ(C,D)+1/8, r_D=r_C+g(C,D),
r_B=r_C+g(C,B). Thus r_A=U_A−p+q, so at U_A=n+1/3 the r_A level
is n−p+q and w=floor(r_A)−q=n−p for all three charts. For B the
alternative access lift χ(P,D)−χ(B,D)−1/8 differs from r_B by
v−1 by the swap identity. The integer q is defined on each rooted triple separately and
disappears from
w at every boundary chart.

Choose any function f with values mod two and f∘U=1+f. Use

    C      t=0 and f(w,−p)=1
    B      t=0 and f(w−1,−p)=1
    D      t=−1 and f(p,w)=1

These choices extend the previous parity rule f=p+w. They again give
odd selected count. In positive order w=t_j at all three cuts. The
opposite D states are related by U² when t=−1. If t=0 write p,w at
the current root. Its outgoing acute count is f(w,−p)+f(w−1,−p).
Its neighboring states are (−w,p) and (w,−p), giving incoming count
f(p,w)+f(−p−1,−w). The first term equals 1+f(w−1,−p) by U, the second
equals 1+f(w,−p) by applying U to (w,−p). Thus incidence is even.
For mixed order the two acute arrows of an active root j have the
same weight f(t_j,−t_(j−1)) due to the B floor correction. When
T_1=0 the D at root 2 uses exactly this pair (t_1,t_2)=(t_1,−t_0).
When T_2=0 the D at root 1 uses (t_0,t_1+1) related by U² to
(t_2,−t_1) since t_0+t_2=−1. Again incidence is even. At the ellipse
the acute indicators add to one by U at (0,0). If C is selected
instead of B, each C arrow gap is near 1/4, with exactly one
backwards arrow and no gap above h=1/3, giving initial weight one.

Assume vanishing of all individual acute degrees at t=0. Split the
D degrees at t=−1 by (p,w); only finitely many occur. Changing f on
one U orbit shows its total is even. Since the sum selected by f
is odd, one orbit has odd total in each of the two alternate pairs.
In particular two adjacent U states both have odd localized degree.

If in addition every odd D contribution has both limiting acute
access integers zero (in the D-only setting below),
then p=−1 and w=n+1=−q there. Two adjacent states at p=−1 must be
(−1,0),(−1,1). Thus both exact levels n=−1 and n=0 have odd
degree, respectively at q=0 and q=−1. In contrast every other
D state at p=−1 has even degree, since U² changes p and no
other orbit has two such states.

Alternatively the two specific levels under the zero-access
hypothesis follow without any orbit count. Write A=p−w+1, B=p+w.
They cannot both vanish as A+B=2p+1, and U sends (A,B) to (B,−A).
Take f₁=1 exactly if AB>0 or B=0, and f₀=1 exactly if AB>0 or A=0.
Both obey the required rule under U. At p=−1 one has A=−w, B=w−1,
so AB≤0 for integral w and f_j(−1,w)=1 exactly at w=j.
The two selectors therefore force odd contributions at n=−1,0
respectively for f₀,f₁.

## Lift consequences

For a D-only selected family write (n,n,n+1),(n,n+1,n+1)
for the two limits of (U_C,U_D,U_B), in the order of §6.
For the original selector n is odd. In the orbit refinement
the selected level is instead governed by f(p,n−p). In genuine configurations put k_D and k_P for
the indices of the B→C arc closed by CB about D and P,
respectively. Then t=k_D−k_P=−1 and p=−k_P=−1−k_D.
Moreover q is the index of C→D closed by DC about P.
The access integers at the two collapsing ends satisfy

    n_C^D = n−p+q = n+1+k_D+q,
    n_B^D = n_C^D+k_D = n+1+2k_D+q.

Indeed n_C^D is the limiting r_C, and the lift used for n_B^D
is χ(P,D)−χ(B,D)−1/8, differing from r_C by k_D−1+g(C,B)
by swap. Here g(C,B) tends to 1 at both ends. Thus their
parities are k_D+q and q respectively. They can both vanish
only if k_D=0 and q=−1−n even. In particular q and
p−q are the two opposite-arc indices about P measured on
C→D and D→B, and the latter is n when both vanish.

For an acute flag t=0 and k_D=k_P. If the C flag carries odd
degree then some odd h-translate n has nonzero count for U_C.
If B carries odd degree one can take an even h-translate n
of U_B. In the canonical access coordinates r_C and
χ(P,D)−χ(B,D)−1/8, respectively, the selected angular cut
levels have floors n−p+q for C and n−p+q+k_D−1 for B.
The latter formula follows by replacing g(C,B) in the swap
formula with U_B−U_C. The corresponding parities are
1+k_D+q for C and 1+q for B. The floors refer to the original
cut and do not identify which end has a nonzero index.
No control of k_D by angular lifts alone follows.


## What this proves for C4

Assume square exclusion. If any individual acute cut degree at
t=0 is odd, the nested family and open-segment coverage of
[the signed phase calculation](2026-12-16-c4-exterior-vector.md)
follow on a positive family. Otherwise split the D cuts by p,w
and by the remaining integer labels. The orbit calculation forces
a contribution in each of two adjacent states. If any resulting
D family has a nonzero change at an acute lift, that family gives
acute coverage with t=−1.

In the remaining case each selected D family has exactly the two
patterns above. The [support proof](2026-12-16-c4-exposure-marks.md)
then gives k_D=0 and both access limits zero. Since the reasoning
applies to any odd clopen contribution at a fixed cut, the last
hypothesis in the orbit argument holds. Thus the levels −1 and 0
are both forced, with p=−1, q=0 and p=−1, q=−1 respectively.
The [two hull comparisons](2026-12-16-c4-acute-hull.md) restrict
(x,y) on each to (−1,0) or (0,−1). Each family reaches every
support point distinct from its two limiting tips as D. Thus one
may use a common D whenever such a point avoids both sets of tips.
There is no common second vertex conclusion. Each family admits the
[ordered unit-distance construction](2026-12-16-c4-exterior-six.md),
possibly after reflection.

## Verification boundary

[ExteriorChart](../SquarePeg/ExteriorChart.lean) checks the real
lift arithmetic from the swap identities, the sum of chord labels
and the floor carries. [ExteriorFlags](../SquarePeg/ExteriorFlags.lean)
checks all four incidence parities for the three order types,
the initial arrows and the exact restrictions on selected heads.
[ExteriorOrbit](../SquarePeg/ExteriorOrbit.lean) checks incidence
and the ellipse calculation for every f with f(U)=1−f, and the
two concrete choices isolating the levels. These verifications
are algebraic. The existence of angular lifts, the geometric
interpretation of the chart, the finite-grid degree argument,
the selection by components, and the support proof in the
previous section remain paper arguments.
