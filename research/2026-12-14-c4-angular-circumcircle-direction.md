# C4-G: Circumcircle incidence and an actual far-direction separation criterion

2026-12-14. PAPER LEVEL, conditional on the earlier essential triple continuum and connected phase-incidence theorem. C4/ROOT OPEN. This advances the previously stated direction-sector route: we give an explicit verifiable sector-separation criterion and a robust class of elongated profiles satisfying it, rather than claiming a direction separation for every Jordan curve. PR #215 was merged after its final Lean, Python and site workflows passed (head 23058c84f5e2ecce40c1d0fe5a4d05ff3791b497); this work starts from merged main fb95ed57c7e4e79fd900304b05a5428b800a0f94. Passing earlier Lean scalar certificates does not verify the topological premises.

## 1. Choose the exact circumcircle angular target

Fix an essential compact connected triple continuum K on the same hypothetical square-free Γ, refined to fixed handedness κ∈{−1,+1}. As before A,B,H are genuine and B−H=κ i(H−A); Q=A+B−H is missing, and L=|AB|. Let p∈Ω and r=dist(p,Γ)>0. The angular phase β_p(H)/β_p(A), β_p(Y)=(Y−p)/|Y−p|, has the original nonzero relative phase class. The connected incidence theorem of connected-leg-incidence-sweep.md is valid for ANY fixed nonidentity target, not only −1.

Choose target
    exp(−3κπi/4)=−(1+κ i)/√2.
Write A=p+xe, |e|=1, x=|A−p|≥r, y=|H−p|≥r. Direct calculation gives
    H=p−[(1+κ i)/√2] y e,
    B=p−κ i(x+√2 y)e,
    Q=p+[(1−κ i)/√2](√2 x+y)e.
In particular A−p and B−p are perpendicular, as are H−p and Q−p. Thus p lies exactly on the original square circumcircle (by Thales on the genuine diagonal AB), and is on the open minor circular arc with endpoints A,H, since angle ApH is 3π/4. Neither p nor Q is an additional genuine contact. The two far vertices satisfy the exact linear identities
    |B−p|=x+√2 y,   |Q−p|=√2 x+y.
The directions of B−p and Q−p differ by κπ/4; their separation is EXACTLY 45 degrees independently of the radii, not a numerical estimate. This angular target also protects the original side length s=|AH|:
    s²=x²+y²+√2 xy≥(2+√2)r².
For every compact connected P⊂Ω one connected compact incidence component covers P with these equations and uniformly positive scale. In a minimizing K its L≤M_* cap still applies. An exhaustion and Hausdorff limit gives a connected compact family with p∈cl Ω, strict minor arc incidence at every interior target; the restriction to interior need not be connected. No continuous direction selection assumed.

## 2. Improve the eccentricity bound; a two-ray obstruction to the interior missing sign

Let c=1+√2. At every interior point a genuine B satisfies |B−p|≥c r, and simultaneously the missing vertex has |Q−p|≥c r. This improves the earlier sqrt(5) bound, which used only the antipodal leg target. If R_p=max_{Y∈Γ}|Y−p|, D=diam Γ and r_* the inradius, then
    R_p≥(1+√2)r,
    D≥(2+√2)r_*,
    r_*/D≤1/(2+√2)≈0.292893.
For the diameter inequality add the radius of the closed inscribed disk about p on the ray opposite B; diam cl Ω=D because cl Ω⊂conv Γ. This is not a full exclusion: very thin and nonconvex domains survive this scalar test.

Define the radial reach ρ_p(v)=max{t≥0:p+tv∈Γ}, for unit v; it exists since p is interior and Γ compact. For the branch whose missing Q is interior, there must be two unit directions v_B,v_Q separated by κπ/4 with
    ρ_p(v_B)≥c r,
    ρ_p(v_Q)≥c r+μ(s_0),  s_0=√(2+√2)r,
where μ(s_0)>0 is the earlier fixed-curve nondegenerate square clearance for side length at least s_0. Indeed Q is in Ω and dist(Q,Γ)≥μ(s_0) from the exact three genuine contacts. The ray continuing from Q away from p exits Ω at a genuine boundary point at least μ farther. Consequently a p whose far-ray set {v:ρ_p(v)≥c r} has no pair 45 degrees apart rules out the interior missing-side essential branch at once. The quantitative strict bound D≥(2+√2)r+μ(s_0) holds for every such p in that branch. In the exterior missing-side branch Q need not have a genuine boundary point further out, so do NOT apply the second radial inequality. The B inequality remains valid for both signs.

## 3. Actual connected far-direction separation for thin profiles

Here is a checkable sufficient criterion, using only genuine B and thus independent of the missing sign and winding indices. Suppose there exists a nonempty compact connected P⊂Ω and a continuous unit-vector field n(p) on P such that
(a) for every p∈P, every Y∈Γ with (Y−p)·n(p)=0 has |Y−p|<c dist(p,Γ);
(b) there are p_0,p_1∈P such that every Y∈Γ with (Y−p_0)·n(p_0)≤0 has |Y−p_0|<c dist(p_0,Γ), and every Y∈Γ with (Y−p_1)·n(p_1)≥0 has |Y−p_1|<c dist(p_1,Γ).

Then the essential fixed-handedness triple family is impossible. Indeed take the connected minor-circumcircle incidence component over P from section 1. The continuous real function d=(B−p)·n(p) never vanishes by (a) and the far B inequality. But it must be positive at every witness over p_0 and negative at every witness over p_1 by (b), contradicting connectedness. The proof does not demand a continuous choice of B. It does not assume a segment from p to B stays in Ω; conditions use the entire Γ, including possible distant returns on the same ray.

This is a concrete realization of the direction-sector proof route in the preceding roadmap. It applies to some profiles with arbitrarily small inradius/diameter, where the scalar roundness bound in section 2 says nothing. It is sufficient, not necessary, and has not been shown for every square-free hypothetical curve.

### Exact rectangle and robust thick-corridor profiles

Use coordinates Γ⊂[-a−ε,a+ε]×[-b−ε,b+ε], a≥b>0, ε≥0. Suppose the central closed segment
    P={ (t,0): -a+b≤t≤a−b }
lies in Ω and dist(P,Γ)≥b−ε. Require
    (1+2√2)ε<b.
Take n=(1,0). For every p∈P a boundary point with equal x coordinate has distance at most b+ε. For p_0=(-a+b,0), every boundary point to its left has coordinate differences bounded by b+ε in each coordinate, so distance ≤√2(b+ε). Likewise for p_1=(a−b,0) and boundary points to its right. The displayed strict hypothesis is exactly
    √2(b+ε)<(1+√2)(b−ε).
Thus both (a),(b) hold. If a=b, the two endpoint conditions apply to the same p and exclude every possible B directly. Therefore all such profiles are incompatible with the inherited square-free essential family, regardless of aspect ratio. This includes rectangles (ε=0) and rough curves with a protected central corridor inside the expanded box, for ε/b<1/(1+2√2)≈0.261204. This is a conditional exclusion via the current dependency chain, not a new priority claim about known square-peg cases. Mere Hausdorff closeness to a rectangle boundary is NOT enough: the interior corridor and clearance must actually be checked.

One can generalize to curved centerlines and variable widths by verifying (a),(b) with continuous n(p). The crucial missing general step is to force such a separator, or its phase/topological replacement, for an arbitrary Jordan curve. Deep concavities, thin returns and remote boundary intersections can invalidate these conditions; no universal core-path assertion is made.

## 4. A second circumcircle arc cover with fixed arc label when Q is exterior

The other angular target exp(κπi/4) is also nonidentity. For fixed handedness, its exact witnesses are precisely p on the complementary open major arc from H to A of the original square circumcircle, with p∈Ω and p distinct from the genuine A,H. This is the ordinary signed inscribed-angle relation: the two open circular arcs of a chord AH have opposite constant oriented angles differing by π; here the minor arc target of section 1 is −3κπ/4. This fact can alternatively be checked in normalized square coordinates. Since B∈Γ and, in the exterior branch, Q∉cl Ω, the major arc witnesses are separated into the three open quarter-circle arcs H–B, B–Q, Q–A. Membership is a continuous discrete label on the compact incidence relation over any compact interior P: the only transitions would occur at B or Q, excluded from P. A connected incidence component over P therefore uses just one of these three arc labels. Apply to a nested exhaustion of Ω by compact connected disks and take an infinite subsequence of one label; compactness gives one connected limiting family covering cl Ω, with that same strict arc label at each interior p. Thus the exterior missing-side branch has both the minor AH arc cover and an additional fixed quarter-arc cover on the other three sides. They are separate witnesses, not simultaneous at the same triple. For interior Q, the second argument applies only on P disjoint from Q(K); arc switching through an actual Q∈Ω cannot be discarded.

## 5. Status and next task

The angular target gives exact circumcircle incidence, explicit fixed-angle rays, an improved eccentricity bound, a two-ray test for interior missing sign and an actual connected direction-sector contradiction for robust arbitrarily thin box-corridor profiles. It realizes the previous abstract separation criterion on concrete geometry. C4 remains open for general Γ. In particular no argument yet ensures a suitable centerline or far-direction separator on an arbitrary hypothetical square-free curve. The original minimum-scale positive-gap route is preserved. Next either derive an unavoidable separator using the genuine boundary/winding constraints (which must handle remote returns) or exploit the simultaneous availability of the minor/major arc covers and the fixed side of Q to force a protected fourth contact. Topology remains paper-level; Lean support only verifies elementary coordinate and inequality pieces.
