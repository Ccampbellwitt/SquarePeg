# Restricting the exact diagonal states before any acute assumption

**Conditional paper argument.** See [the formal scope](2026-12-19-c4-radial-proof.md)
for the part checked in Lean.

Use the [exact-selector](2026-12-16-c4-exact-selector.md) and signed [acute-exposure](2026-12-16-c4-acute-exposure.md) orbit convention and individual
clopen labels at t=−1. A nonzero D cut at U_D=n+1/3 yields the
usual connected genuine positive family with collapsing witnesses
on opposite sides, fixing the rounded levels and long gaps after
subsequence. No hypothesis about the other cut degrees is used.

If either p or q is nonzero, the missing P belongs to the interior
of the global hull by its opposite-arc indices. Therefore D reads
every global support mark off the two limiting tips by the exterior
lift at that mark, as in acute-exposure. In particular v=0 and
p=−1. Fix one such mark S at parameter zero, with exterior lift λ
approaching the parameter in (0,1) at both collapse sites. Write
c=λ+U_C, d=λ+U_D, b=λ+U_B. At the lower and upper witnesses
the floors of d are eventually i≤n and j≥n+1. At either witness
the c floor equals that of d minus the CD-long indicator and the
b floor equals that of d plus the DB-long indicator.

If x is nonzero, the signed incidences X on PC along D→B have
nonzero total. Their lifted parameters in (d,b) avoid every
integer since X lies strictly inside the global hull. Each
integer-floor subdegree is constant by compact interval excision,
so at least one floor occurs at both ends. Consequently j=i+1,
i=n and the lower end is DB-long. Likewise a nonzero y, testing
PB on C→D, forces i=n,j=n+1 and the upper end CD-long.
At least one comparison applies since x+y=−1.

For clarity the two access expressions before rounding are

    χ(P,D)−χ(C,D)+1/8 = U_C−p+q,
    χ(P,D)−χ(B,D)−1/8 = U_B−p+q+v−1.

The first follows by substituting U_C=χ(P,B)−χ(C,D).
Subtracting the first expression from the second gives
χ(C,D)−χ(B,D)−1/4. By swap this equals
χ(D,C)−χ(D,B)−1/4+g(C,D)+g(D,B)−1
= v+g(C,B)−1, proving the second identity. Therefore at
a DB-long end of D level k the two limiting integers are
k−p+q and k−p+q+v, since U_B tends to k+1. At a CD-long
end they are k−1−p+q and k−1−p+q+v, since U_C tends to
k−1 and U_B to k. In particular at lower DB-long with i=n
and upper CD-long with j=n+1 the two lists agree exactly.

If the two ends are DB-long and CD-long, respectively, this is
the unchanged-acute case of [exposure-marks](2026-12-16-c4-exposure-marks.md). Here the two access integers
are zero, x,y are −1,0 in some order, and n=−1−q. In particular,
to infer q∈{0,−1} for this case one still needs to account for
the actual index at C of the DB loop: x=p−q−K_C. We use only
the necessary index condition below.

Otherwise suppose x≠0. The lower end is DB-long and the upper
cannot be CD-long. For a DB-long upper end, at the upper
DB-long end the floor j+1 portion near B would have zero signed
degree (absent below), while at the lower end the floor i portion
near D has zero signed degree (absent above). The access formulas
would give

    0=i−p+q,    0=j−p+q+x.

These are consistent for x=−1. Thus this comparison by itself
does not exclude the two DB-long ends. Instead, in both upper
possibilities c changes floor. It follows that K_C=0. Since
v=0, also K_B=0, so y=q and x=p−q. The upper end not CD-long
implies y=0 and therefore q=0. The lower D portion vanishes by
the same argument: splitting at the remote midpoint gives
n_C^D=i−p+q=0 by [exterior-access](2026-12-16-c4-exterior-access.md). Hence n=−1.
By reflection and reversal, if y≠0 and the lower end is not
DB-long one has x=0, q=−1, n=0. Directly b changes floor,
K_B=K_C=0, and the upper D portion of PB on the CD-long arc
vanishes by absence of floor j below. Since U_B tends to j,
this gives 0=j−p+q+v−1=j−1, hence j=1 and n=0.
If the lower end is CD-long too, the lower C portion of PB
has zero degree (floor i−1 absent above), consistently giving
0=i−1−p+q+v−y=i.

Thus any noncore state with p=−1 has only the unchanged-acute
DB→CD alternative, n=−1−q, with q outside {0,−1}. Both actual
acute indices must then be nonzero, since x,y are −1 and 0
in some order. For those fixed labels both acute degrees vanish
at every threshold: a contributing acute mark would sweep all
supports off its limiting tips because P stays interior to the
hull. In particular the signed periods of [side-period](2026-12-19-c4-side-period.md) obey
J_E(n)=−I_D(n), J_F(n)=I_D(n).

If p=q=0 then v=−1 and K_B+K_C=1. At least one of the two
acute indices is zero by the single-long-gap lemma applied
cyclically (if all three were nonzero there could be no
collapse on a connected family). Thus x,y are −1,0 in some
order. If K_B=1 then B and D miss every support. In the
selected family the DB gap cannot tend to one, since the
single DB-long gap would forbid nonzero K_B and v together.
In the period calculation one need not assert a gap bound on all sufficiently
small parents of these fixed labels. Use instead
the signed difference I_D(n)−I_B(n): nonzero difference forces
a connected family with DB long, a contradiction. Hence

    K_B=1:   J_F(n)=0,    I_D(n)=I_B(n),
    K_C=1:   J_E(n)=0,    I_D(n)=I_C(n)

for every n. These are degree identities only. They do not
exclude isolated sequences of DB-long or CD-long parents in
different components. For either choice, a nonzero D degree
requires a family on which P leaves the closed hull, since
otherwise D would reach a support by the lift comparison.

Combining this with acute-exposure, a noncore odd orbit O_r
requires a neutral acute contribution A_(r+1)≠0, where
A_L=I_C(L−1)−I_B(L) at t=p=q=x=y=0. Indeed the orbit states
(r,0) and (−1−r,1) comprise one alternate pair, and no D
state has first coordinate outside {−1,0}. Only the neutral
acute term can occur in this pair. The other alternating pair
must contain a nonneutral acute contribution, a p=−1
unchanged-acute D contribution as above, or a p=q=0 D
contribution. This is a filter and not an exclusion of all
three possibilities.

For completeness the core orbit has the following complete
necessary support table. In each row the signed total is the
sum with the original orbit coefficients; this is not a
disjointness statement about genuine solution components.

    state       neutral      other acute          diagonal
    (0,0)       A_1          C:p=0,q≠0,n=0       p=q=0,n=0
    (−1,0)      A_0          B:p=0,q≠0,n=0       p=−1,q=0,n=−1
    (−1,1)      —            B:p=n=−1            p=−1,q=−1,n=0
    (0,1)       —            C:p=n=−1            p=q=0,n=1

Indeed the acute states are (n−p,−p) and (n−p−1,−p),
with n=p on the nonneutral contributions by acute-exposure,
while the D state is (p,n−p). At p=−1 even an unchanged-acute
D contribution has q fixed by its level. In an odd core orbit
the first and third rows together have odd signed total and
the second and fourth together its negative. If all nonneutral
terms vanish in signed total at each state, including the D
terms, [separate-transfer](2026-12-19-c4-separate-transfer.md) §3 applies directly. More generally
the same transfer applies whenever both aggregate neutral charges
are nonzero, regardless of their source. Neither this table nor
the vanishing periods by themselves enforce such noncancellation.
