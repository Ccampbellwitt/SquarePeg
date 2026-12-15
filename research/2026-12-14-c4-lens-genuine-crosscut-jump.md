# C4-G: Genuine perpendicular crosscuts carrying the exterior-lens integer jump

2026-12-14. PAPER LEVEL, following the minimum-chord exterior lens construction. The basic jump and crosscut results apply without square-freeness; the strict upper length bound uses the actual fixed-curve square clearance under square-freeness. C4/ROOT OPEN. This converts the interior barrier into actual genuine boundary returns. It does not match both diagonals or assert that the same crosscut can be continuously selected over a family.

## 1. Recover exact genuine perpendicular return chords

Use the notation of minimal-chord-exterior-lens-obstruction.md: K is a minimizing essential genuine chord family with max |AB|=m_*, m_*/sqrt(2)<d<m_*, and J(A,B,Y)=L(A,Y)-L(B,Y) on its common lens bundle. F=alpha(B)/alpha(A), and exp(2 pi i J)=F on the closed exterior E. Let C,D be the perpendicular completions of a chord in the separated-exterior branch, so C,D in E and N=J(D)-J(C) is a nonzero integer. Hold A,B fixed and write
    Y(t)=C+t(D-C), 0<=t<=1,
    j(t)=J(A,B,Y(t))-J(A,B,C).
The compact set T={t:Y(t) in E} contains 0,1 and j(T) is integer-valued. Each complementary component (a,b) of T is an open interval with Y((a,b)) contained in Omega and endpoints U=Y(a), V=Y(b) in Gamma. This remains true for a=0 or b=1: if the respective endpoint were strictly exterior, an open exterior neighborhood would prevent the gap. The interval is a genuine straight crosscut of the Jordan domain (distinct endpoints and open segment in Omega). Give it the integer charge
    n(a,b)=j(b)-j(a).

Only finitely many intervals have nonzero charge. Indeed uniform continuity of j on [0,1] gives a positive lower bound on the length of any interval on which the endpoint values differ by at least one. The disjoint intervals have total length <=1. More generally uniform continuity of J on the compact physical lens bundle gives a fixed positive physical lower bound for the length of any charged crosscut, independent of the mismatch chord.

The sum of the charges is exactly N. To see this without assuming a finite total number of contacts, extend j|T linearly on each complementary interval, obtaining a continuous real function j_lin: continuity at accumulation points follows from uniform continuity of j|T, since intervals whose lengths do not tend to zero form only a finite set for each positive cutoff. Off the finitely many open charged intervals, j_lin takes integer values. Between successive charged intervals it is constant by connectedness (including any intervening interval of zero charge). Telescoping the endpoint values gives
    sum_(charged gaps) n(a,b)=j(1)-j(0)=N.
Thus there is at least one charged crosscut UV, perpendicular to AB, with a nonzero integer branch change. At least one has the sign of N. The integer identity is exact, not mod two; opposite charges may cancel.

## 2. Uniformly protected shorter lengths under square-freeness

On the compact set of separated-exterior mismatch chords (both C,D in E, J(D)-J(C) integer nonzero), |AB| has a strictly positive minimum lambda, because at a collapsed chord C=D and the integer difference vanishes. The compact H=-1 interior-core set of the preceding note has a strictly positive distance c_d from Gamma. For each charged crosscut UV, the intermediate value theorem gives Y in (U,V) with j(Y)-j(U) a half-integer, hence H(A,B,Y)=-1. Both |Y-U| and |Y-V| are at least c_d. It follows that
    |UV|>=2 c_d.
Since the noncollapsed original square has three or fewer contacts and A,B are genuine, square-freeness gives
    max(dist(C,Gamma),dist(D,Gamma))>=mu(lambda/sqrt(2))=:mu_0>0.
Here mu is the earlier fixed-curve clearance for squares with side length at least the stated cutoff. As U,V lie in order on CD, and are genuine,
    |CD|=|CU|+|UV|+|VD|,
    |CU|+|VD|>=mu_0.
Consequently
    2 c_d <= |UV| <= |AB|-mu_0 <= m_*-mu_0 < m_*.
The strict gap is fixed for this mismatch set, not a universal factor or a bound as lambda tends to zero. Also AU,AV,BU,BV are genuine chords of length <=d<m_* by the lens definition. This produces a four-genuine-contact configuration with two perpendicular diagonals, the return diagonal strictly shorter, and every one of its four side distances below the minimum chord scale. It is NOT an inscribed square or an essential family of such return chords.

If the mismatch set is empty, these conclusions are vacuous. The other lens branch (both completions strictly interior) is not eliminated.

## 3. Both actual boundary return arcs leave the lens; two protected interior regions

For a charged UV, any connected subset of E intersected with the lens containing U,V would force J(U)=J(V), impossible. In particular neither of the two closed original boundary arcs joining U,V can lie entirely in the lens. EACH arc has a point outside at least one of the two anchor disks of radius d, while its endpoints lie in both. This is a genuine return condition in the original parameter circle and not an inference from an arbitrary straight closure. The two arcs need not leave different disks.

The open crosscut UV lies in Omega. By the Jordan crosscut theorem (or Schoenflies disk chart), it separates Omega into two Jordan subdomains bounded respectively by UV and the two genuine boundary arcs U→V and V→U. Each subdomain has boundary points outside the common lens, by the preceding argument. At the half-integer interior point Y of section 2, the open disk B(Y,c_d) lies in Omega. The crosscut line cuts this disk into two open half disks, each lying in a different crosscut component: locally they are the two sides of the interior segment, and the Jordan crosscut separates these sides globally. Each half disk contains an open disk of radius c_d/2, tangent to the crosscut line. Thus both crosscut subdomains have inradius >=c_d/2. This gives two genuinely protected regions with actual boundary returns, not just an unsigned interior intersection. No claim that A and B lie on distinct original boundary arcs, or that their return excursions have comparable sizes, is made.

## 4. Integer defect on short genuine triangles

The crosscut supplies a precise obstruction to collapsing an actual short-triangle configuration. Choose d' with max(d,m_*-mu_0)<d'<m_*. The full genuine chord sublevel of length <=d' has the earlier relative lift l' of alpha(V)/alpha(U), zero at U=V. Let l(P,R)=L(P,R) on genuine chords of length <=d; it has the correct exponential and is zero at P=R. There is no need to assume antisymmetry of this chosen lift or consistency of the two lifts on other components.

For any genuine triangle (P,U,V) with |PU|,|PV|<=d and |UV|<=d', define
    tau(P,U,V)=l(P,U)+l'(U,V)-l(P,V).
Its exponential is 1 by multiplication of the endpoint ratios, so tau is a continuous integer-valued function on this entire compact short-triangle space. It vanishes wherever U=V. For the genuine perpendicular crosscut above,
    tau(A,U,V)-tau(B,U,V)=J(U)-J(V)=-n(a,b) !=0.
Hence at least one of these two actual triangles has nonzero integer defect and lies in a connected component of the short-triangle space disjoint from the locus U=V. This defect is a relative-lift cocycle, NOT automatically the winding index of a particular arc closed by its chord. It may depend on the choices of lifts. It cannot be turned into a contradiction just by the fact all its three edges are shorter than m_*; for example, cycles of short edges can wind around a Jordan interior. The difference above is independent of the chosen l'(U,V) and is exactly the original lens jump for that crosscut.

Thus a sufficient next geometric implication is to prove that both triangles (A,U,V) and (B,U,V) can be connected to U=V through the stated genuine short-triangle space, or at least that they lie in the same integer-defect component. The true difference then contradicts the jump. Such a deformation must keep all three genuine contacts and distance cutoffs; an ambient straight-line contraction through non-boundary points is invalid.

## 5. Transport a protected interior core point over a connected mismatch base

Let K0 be any nonempty compact connected subset of the mismatch set. N=J(D)-J(C) is a continuous nonzero integer there, hence constant. Choose sigma=sign N. On K0 x [0,1] consider
    h(k,t)=sigma (J(Y(t))-J(C))-1/2.
At t=0 it is -1/2, at t=1 it is |N|-1/2>0. The exact zero relation has odd one-dimensional mod-two degree in every fiber and avoids the interval endpoints. Localized degree on clopen pieces is locally constant in k; the nested clopen chain partition argument from odd-crossing-nested-square-transport.md gives one compact connected component projecting onto all K0. Every such zero is in the protected interior core H=-1, since an exterior point would have integer j. Thus a protected interior witness on the actual perpendicular segment can be transported across the whole connected mismatch base. This does NOT prove that its containing interior interval has nonzero net charge: a level crossing may occur in an interval with equal endpoint branch values. Nor does it give connected selection of the two charged-crosscut endpoints over K0. The signed finite jump sum in section 1 ensures charged intervals at each individual mismatch chord, not the stronger transport. These distinctions matter for the earlier essential-family descent.

## 6. Next objective

The lens mismatch now yields an actual short genuine perpendicular crosscut, two protected Jordan return regions whose actual boundary arcs leave the lens, and an integer short-triangle defect difference. Use the existing paired-cap and winding results on these actual arcs, auditing their assumptions, to force the two short-triangle defects equal or transfer the charged crosscut into an essential family with a genuine third square contact below M_*. Alternatively eliminate the simultaneous interior completion branch. Neither the connected charged-crosscut family nor equality of its length/midpoint with AB is proved. C4/ROOT OPEN. The topological steps remain paper-level; elementary scalar inequalities are supplied in Lean.
