# A signed period for each long-gap jump label

This is a paper calculation by Degree, checked by Euclid.
Use [the exterior degree orientations](2026-12-16-c4-exterior-vector.md) and work in positive C,D,B
order. The slit label x, angular integers p,q,v and other stable
integer labels can be fixed arbitrarily throughout. Let I_A(n) be
the signed degree for U_A=n+1/3 in this class.

At a small fixed forward gap ε let u make one positive circuit with
v_param=u+ε, using the ordered chord and predictions E,F of [the side comparison](2026-12-19-c4-side-jump.md).
Let J_E(n) denote the degree of ρ(E) in u restricted to actual E
after V in the short chart, F exterior, the stated labels on
(C,D,B)=(E,U,V), and U_C within 1/4 of n. Let J_F(n) be the same for
actual F before U, E exterior, (C,D,B)=(U,V,F), and U_D near n.
Thus the latter selection is on the F hits. These are compact clopen
parts of the corresponding zeros. For all sufficiently small ε,

    J_E(n) = I_C(n) − I_D(n),
    J_F(n) = I_D(n) − I_B(n).

Here ρ is positive inside. On E hits h₁′ is the negative index at B
of C→D closed by DC. On F hits h₂′ is the index at C of D→B closed
by BD. Thus the assertion includes the two threshold loci separately
and permits additional localization in either case.

To prove the first formula compare the two scalar tests U_C−n−1/3
and U_D−n−1/3 on the genuine solution space. On a sufficiently small
collar of collapse their upper-side indicators differ exactly in the
class C→D long, with limiting levels (n,n+1,n+1). Indeed they are
ordered since U_D−U_C=g(C,D); on this class the first is negative
and the second positive. The collar may be chosen uniformly by
continuity of the phases and inverse parametrization. For the second
formula the corresponding class is D→B long with levels (n,n,n+1).

In the first case replace U_D−n−1/3 by a test equal to U_C−n−1/3
except on that collar class, where its new zero is the level
ε−w=0 for w=g(D,B). In detail use ε−w on w≤2ε, and interpolate
to the negative C test between 2ε and 3ε. The modified test extends
continuously in the genuine solution space because in positive order
a vanishing D→B parameter gap forces physical collapse by the right
triangle shape, so ε can be taken small enough to avoid the outer
collar boundary throughout that interpolation. Compare the D test
and the replacement by convex combination on the genuine zero
space: they have the same strict sign on all sufficiently small
positive cutoffs, so their localized degrees agree. Continuous
extensions off that space for the scalar homotopies are available
by Tietze on a compact truncation. All counts are restricted to
the same clopen labels. Excision now gives I_D(n)−I_C(n) as the
degree with final test ε−w on the stated small roots. For F the
identical argument starts with the B test, replaces it by the D
test except near the stated D→B-long class, and uses w=g(C,D).

For the sign take E_B−E_D=B−P−D+C as first complex residual in
exterior-vector. Eliminate P with positive determinant and retain
D−C−i(D−B), which is E−C on the first chart, i(B−F) on the second.
The second residual may be rotated to F−B in the latter case.
In both charts the remaining domain (c,b,d) has the same orientation
as (u,actual-contact parameter,w): these are respectively
(d,c,b−d) and (c,b,d−c) in lifted coordinates. In positive tangent
and inward normal coordinates the tangent row eliminates the
middle variable with sign −1, the normal residual is the signed
distance of the prediction, and the last row ε−w contributes
another −1. Moving the middle column to the first position introduces
one more minus sign. Thus the localized degree is −J_E or −J_F as
claimed. The same elimination for a Jordan curve follows by uniform
smooth regular approximation in isolating neighborhoods, exactly
as in exterior-vector §1. It uses no differentiability of the
third scalar angular labels, which have already been replaced.

For each fixed set of labels and n the complementary interior sign
can be read if the unselected period is known. For example the
unselected degree of the entire threshold class h₁′=0 at e>v
vanishes by binary pasting on the closed circuit. Its sum of interior
contributions is therefore the negative of its sum of exterior
contributions. The same applies to any single h₁′ integer and
dually to h₂′. This last identity uses the entire threshold class,
without fixing additional exterior-only labels on its interior part.

The complementary sign comparison also holds after fixing all three
actual arc indices (sum over exterior-only labels). Indeed a fixed
positive small gap has a compact set of actual contacts, and the
choice of long gap and all actual indices are clopen there. The
full signed period with these restrictions but no missing sign
is zero. To see this approximate Γ uniformly by smooth regular
positive Jordan parametrizations. At the given gap pass the degree
using disjoint isolators for the labels, since the three arc indices
persist by uniform convergence and compact avoidance of the tested
marks. On the approximants vary the gap downwards. The short-chord
collar can be chosen common to all sufficiently good approximants:
a small gap forces the actual third mark close in position, hence
close in circular parameter by the inverse modulus of the original
curve and uniform approximation. No exchange of long-gap type occurs,
and the actual indices remain locally constant at every nondegenerate
solution. A single smooth regular approximant has no arbitrarily
small right triangles by the local tangent cone. Hence its unrestricted
signed period in the selected class vanishes. This transfer uses
no square exclusion on the approximants. On the original curve
square exclusion separates the two missing signs at the fixed
positive gap, so the two actual-index periods are opposite.
