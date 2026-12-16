# A sweep by actual contacts inside the support barrier

This uses one marked compact connected barrier K from the [exterior construction](2026-12-16-c4-exterior-barrier.md).
Normalize Q=0 and the body to Re z≤0. Reflect if needed, so

    B=P+i(C−P),    M=C+i(C−P),    P=p+it,
    c=−Re C≥δ>0,    b=−Re B≥0,    p≥0.

Here C,B,M are actual contacts, P is strictly exterior, and
K contains two members with P purely imaginary of opposite
imaginary signs. All the original clopen restrictions on the three
contacts are kept. In particular one may take C in the selected
gap and B outside it. Both x and coordinates of its marks will
denote data on K. Put W=max_{Γ}(−Re z). Then

    C=−c+i(t+p+b),    B=−b+i(t−p−c),
    M=−(p+c+b)+i(t+b−c),    p+c+b≤W.

## 1. A moving family of spokes

For every ε with 0<ε<1 there is a closed two-sided subarc A
of Γ with Q in its relative interior such that a **single compact
connected set** of configurations realizes all (Y,β) in
A×[ε,1] with

    Y=P+s(β(C−P)+(1−β)(B−P)),       0<s<1.

The parameters s and 1−s have uniform positive lower bounds
on this family. Thus Y,C,M,B are four distinct genuine contacts
in one fixed parameter order. For β<1 the point Y lies inside
the open triangle PCB. At β=1 it is on the open segment PC.
The quadrilateral Y,C,M,B in this geometric order is strictly
convex, including at β=1, as seen by normalizing P,C,B to
0,1,i. Its parameter order need not agree with that order.
For β=1/2, Y is on PM strictly before its midpoint.

Here is the proof, which also allows β and Y to depend on
the configuration x. Define

    V=β(C−P)+(1−β)(B−P),    a=βc+(1−β)b,
    F=det(V,Y−P),          Re V=−(p+a).

At the two chosen tangent members with P=it, the value at
Y=0 is at, with a≥εδ. Thus both strict signs persist for a
sufficiently short A, chosen also with −Re Y<εδ on A. At
every zero of F the coefficient is uniquely given by

    s=(p−Re Y)/(p+a).

This is less than one. Equality s=0 would give Y=P,
impossible for an actual contact. Compactness now gives
the two uniform bounds. More generally A can be replaced by
any compact connected set of actual marks satisfying the same
strict depth and determinant tests. In particular the determinant
signs hold on any part of the support line strictly between
the two chosen tangent values of P, independently of the
tangential locations of C,B.

To justify connected coverage, take any nonempty compact connected
metric space T and continuous assignments (Y,β):T×K→A×[ε,1].
On T×K the signs of F at the two fixed tangent members of K
are uniformly strict. For sufficiently small η>0 the function

    h=min(1,max(0,(1+F/η)/2))

has values 0 and 1 there respectively. On each K slice the map
exp(2πih) has no continuous real argument vanishing at both those
members. Its difference from the argument 2πh would be a constant
integer multiple of 2π by connectedness. Apply the relative
phase level theorem [spanning_level](../SquarePeg/PhaseLocalization.lean)
at −1, with those two members as the fixed subset. This gives one
compact connected component of incidences covering T, since
h=1/2 exactly at F=0. Taking T=A×[ε,1] proves the claim.

## 2. Limit at the other leg

For Y=Q one can cover even [0,1] by a compact connected family
allowing the exception Q=B at β=0. Use the compact hyperspace
limit of the preceding families for T=[1/n,1] with Y fixed to Q,
marking s in [0,1]. At every limit the equation holds, and
s cannot vanish since P is exterior. At β=0 one obtains Q
on PB, possibly at B. If B never hits Q on K the whole interval
therefore has uniform separation. At β>0 the original strict
upper bound applies. At β=1 this gives an actual continuation
from a strictly interior contact on PC relative to that leg
to a contact on the other leg PB, through genuine contacts in
the triangle. There is no claim of a path parametrized by β.

## 3. Reflected contacts on either prescribed support arc

Let γ be any continuous path in Γ from Q to the opposite support.
For every positive continuous r on K with r(x)W>p(x), there
is x on this same K and a point X≠Q on that path satisfying

    P=−r(x)X.

In particular r≥1 always works. Indeed use the moving test
V(x,u)=P(x)+r(x)γ(u). The real part starts nonnegative,
is nonpositive on both distinguished tangent slices and ends
strictly negative. At the initial ends on those two slices the
imaginary signs are opposite. Apply [ratio_contact](../SquarePeg/HalfPlaneCrossing.lean). This works for either of the arcs from Q to any
specified opposite supporting contact, but need not give the
same x on both arcs. For r≥1 the identity and the support bound
give −Re X=p/r≤W−δ.

The fourth genuine contact in §1 replaces a vertex by a point
strictly different from it. In §3 the reflected point is
distinct from P but need not differ from all three contacts.
Neither assertion makes P itself genuine.

## Verification and remaining gap

[BarrierSpokes](../SquarePeg/BarrierSpokes.lean) proves the joint
determinant crossing and a uniform neighborhood at Q using the
[scalar projection theorem](../SquarePeg/RootProjection.lean).
[AnchorArc](../SquarePeg/AnchorArc.lean) and
[AnchorSweep](../SquarePeg/AnchorSweep.lean) give the embedded
arc and the joint geometric conclusion of §1 for the actual
barrier. The Lean statement retains the open segment parameter
at each incidence. Uniformity, cyclic order, the convexity
calculation and the limit in §2 are paper consequences. The
abstract adaptive crossing in §3 is also verified.

These contacts lie on rays from the missing position in prescribed
directions. Their distance from it on this compact family is
bounded below. A square still requires P on Γ, or another
protected family on which its sign changes. C4 remains open.
