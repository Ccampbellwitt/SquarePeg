# C4 audit: annular seams, recurring profiles and ultra-thin phase continuation

2026-12-12. Paper-level reductions from the recent chat, with corrected hypotheses. C4 and ROOT remain OPEN. Companion scalar Lean file: [CorrugatedPhaseAudit.lean](../SquarePeg/CorrugatedPhaseAudit.lean). No claim that the analytic/topological steps are formalized. Keep the active target of the living roadmap; do not substitute model certificates for the missing extraction/global continuation.

## 1. Annular seams and a graph-free completion barrier

External input verified directly: B. Matschke, *On the Square Peg Problem and Its Relatives*, [arXiv:1001.0186v2](https://arxiv.org/pdf/1001.0186), Theorem 1.3, p. 2: a continuous closed curve in the annulus of radii 1 and 1+sqrt(2) representing a generator of its fundamental group has an inscribed square of side >=sqrt(2). Reverse orientation if necessary. Rescale to inner radius a.

Let A be a genuine simple subarc confined to a<=|z-q|<=b<(1+sqrt(2))a, with continuous angular lift and oscillation H. On a ray, the integer labels of A contacts are continuous on the compact contact set. For each radial gap with endpoints on A and no A interior contact, the A subarc plus the gap is Jordan; thus the label difference is at most 1 in absolute value. Linear interpolation across gaps implies at least D distinct nonzero gaps if the label range is D (at least floor(H/(2*pi))-1 on a suitable ray). Each such gap closes an index +/-1 cap. The annular theorem forces a square with side >=sqrt(2)a. Since the seam length <sqrt(2)a, under square-freeness exactly one vertex is on the seam and the other three are genuine. The missing vertex belongs to the compact exact completion set K_a, defined by three genuine contacts and side >=sqrt(2)a. K_a is disjoint from Gamma under square-freeness. Every seam costs at least 2 mu_Gamma(sqrt(2)a) in length. Hence 2 D mu<=b-a. This needs no outer access and is not a uniform small-scale clearance bound.

For b<=1.1a, a sector of width pi/3 has diameter squared <=(b-a)^2+b^2<=1.22a^2<2a^2. Any simple seam in the sector, with interior disjoint from A, closing an A subarc with nonzero index must meet K_a. The relative winding label is defined using a common angular branch on the sector, not just arbitrary turn numbering. If two proper disjoint A crossings bounding a Jordan rectangle have different labels, every transverse simple path meets K_a: otherwise its compact A-contact set would have a nonzero-label gap, contradicting the seam assertion. The planar rectangle crossing lemma gives a compact connected K_a continuum joining angular ends. Distinct adjacent strips with distinct labels give disjoint continua. Do not infer that continua in overlapping sectors automatically join, or that a continuum contains a path. A lifted spiral barrier need not close after projection.

For a proper simple inner-to-outer crossing P avoiding K_a, let W be angular oscillation and V total angular variation. At contacts define the integer relative lift (theta_A-theta_P)/(2*pi). Across any nonzero-label gap along P, the chord-closed A/P loop is Jordan with index +/-1, so that gap must have diameter >=sqrt(2)a or it would meet K_a. Thus its angular variation exceeds pi/3. The translated proper crossings P+2*pi*j separate the lifted annulus; at least (H-W)/(2*pi)-2 distinct label steps occur, by counting translates lying between the angular extrema of A. Interpolating labels across gaps handles infinite contact sets. Therefore W+6V>=H-4*pi, V>=(H-4*pi)/7, and the squared increment variation is at least a^2(H-W-4*pi)/pi. Infinite variation is allowed. For a genuine crossing disjoint from A the lift separation itself already forces large oscillation; do not count the seam argument as a new global contradiction.

## 2. Earlier crosscut-bank bookkeeping (audit status)

The lifted-bank proposal uses a trimmed A whose endpoints are angular extrema, all translates in a common window of width H-2*pi*k-2*eta, and signed through-surplus >=k+1. Same-oriented consecutive A crossings force intervening oppositely oriented genuine crossings by Jordan-side separation. A negative full crossing that partially follows A cannot exit through its maximum or enter through its minimum without reaching the wrong boundary; avoid extremal levels and shared endpoints. This suggests a complementary passage of width approaching H-2*pi and mean strip thickness <=(b-a)/k for a bank of k strips. The finite/generic boundary-crossing argument and projection bookkeeping still require independent audit; lifted strips are not independent physical bands.

The full-Gamma radial gap construction uses q off Gamma and a parameter seam P0 at the opposite extremal projection. Nonzero winding-label gaps close Jordan pockets around q, avoiding P0; the same-side/nesting argument uses crosscuts in the complementary domain containing q (in the exterior case work on the sphere and exclude the infinity pocket). Short seams selected at widely separated integer levels yield nested cap intervals and two genuine connector subarcs with opposing angular advance. This is a candidate extraction, not a formalized theorem; endpoints, shared seams, nesting and the choice of P0 must be checked before use. Their interiors need not remain in the original annulus. Section 1 avoids these hypotheses by working solely with A.

## 3. Protected profile transfer, including nontransverse contacts

If a smooth positive radial reference profile has a transverse square, its four-contact map admits a local inverse. For genuine independent passages with small radial residuals and padded angular coverage of the four contact windows, use four residual parameters plus four passage parameters; residual matching and angle matching give eight Poincare–Miranda face conditions. The output is a genuine exact square. No monotonicity or differentiability of actual passages is needed. Uniform Hausdorff closeness alone does not give the required passage windows.

For the test spiral in adaptive-grid.md, a central normalized turn tends to the profile r^2=1+epsilon sin(theta), epsilon=4/41. Reflection gives a square (+/-h,y_+), (+/-h,y_-), with y_+-y_-=2h by IVT between h=sqrt((1-epsilon)/2) and sqrt((1+epsilon)/2). The right-side gradients of f=x^2+y^2-1-epsilon*y/r have A=h(2+epsilon*y/r^3)>0, B=2y-epsilon*h^2/r^3, B_+>0>B_-. The even block determinant is (A_++B_+)B_--(A_--B_-)B_+<0; the odd block is nonsingular since B_+/A_+-B_-/A_->2. Indeed B/A=y/h-epsilon/[h*r*(2+epsilon*y/r^3)], and the positive upper height and larger upper radius give a larger denominator than at the lower height. Thus this explicit corrugated countermodel to thin-layer extraction has squares for large m; it was never a counterexample to square existence.

For a C^1-near-unit-circle profile r(theta), use f(z)=|z|-r(arg z), Q_j=c+rho*exp(i(theta+j*pi/2)). Solve F0-F2=0, F1-F3=0, sum F=0, where F_j=f(Q_j), in (c_x,c_y,rho). The circle Jacobian, in rotated center coordinates and after dividing rows by 2,2,4, is identity. Uniform local inversion yields a unique solution on a common small ball; quarter-turn relabeling implies (D,-D,D,-D) and D(theta+pi/2)=-D(theta). When D is not identically zero, use strict opposite signs at two orientations. For actual passages set e_j=f(P_j); solve the same three equations with right sides e0-e2,e1-e3,sum e. The four angle matching equations plus alternating residual give a five-variable Poincare–Miranda box, provided each passage spans its entire padded angular window throughout the orientation interval. Overlap of windows is harmless only if the chosen output square is nondegenerate. For centrally symmetric profiles the unique centered solution gives D=(r(theta+pi/2)-r(theta))/2. Fourfold symmetry is the exceptional case here. General D=0 means a continuous square family, not necessarily fourfold symmetry about q.

## 4. Quantitative thin fourfold profile (conditional paper-level)

Let g be fixed positive C^2, pi/2-periodic, and consider an exact arm s(phi)=g(phi)+p*phi, 0<=phi<=2*pi*m, w=2*pi*m*p, w->0. For Z_j=e^(i theta)(x+iy+i^j rho), put R_j=|Z_j|^2-g(arg Z_j), M=sum R/4, d1=R0-R2, d2=R1-R3, S=R0-R1+R2-R3. Taylor at zero center yields

    S=[g''(x^2-y^2)+4g'xy]/rho^2 + o(x^2+y^2)
    d1=4rho*x-2g'*y/rho+o(|c|)
    d2=4rho*y+2g'*x/rho+o(|c|).

Uniform inversion of (M,d1,d2) is legitimate near the centered family. With d=d1+i*d2,

    S=Re(C(theta)*d^2)+o(|d|^2),
    C=(g''-2i*g')/[4(M+g)+2i*g']^2.

The derivative of 1/[4(M+g)+2i*g'] equals -2i*C; periodicity implies a constant C is zero, hence g'=0. For nonconstant g take two orientations with different C at M=0 and a fixed direction d making the real projections different. Choose M=w/2, d of size kappa*w with sufficiently small fixed kappa. Then all four R levels are interior to [0,w]. The residual S changes by a definite multiple of w^2. For actual phase residual R_j-p*arg Z_j, angle branches on a bounded orientation interval, p=o(w^2) gives the same strict separation. Use (M,d1,d2) of the phase residuals as the three inverse coordinates, and a fixed small relative box about their chosen values. Round four target residuals to lattice 2*pi*p*Z, preserving three coordinate margins and fourth strict signs (choose targets with midpoint alternating value). Inversion plus IVT supplies a genuine square. This yields mw->infty as a sufficient asymptotic condition for this exact model, and errors o(w^2) with protected genuine angular coverage transfer via the eight-variable face construction. It is not an extraction from arbitrary winding.

For near-centered macroscopic squares, the half-turn label mismatch gives |S|>=pi*p-O(p|c|^2) and |S|<=C_g|c|^2. If g is sufficiently C^1-close to a circle at the prescribed noncollapse cutoff and the configuration is in the controlled centered neighborhood, the opposite contact differences yield |c|<=C_g*w by absorbing the profile Lipschitz term. Hence p<=C'_g*w^2 is necessary there. Do not assert exclusion of all macroscopic squares for arbitrary g or of small squares.

### 4a. Smaller squares without the fine-pitch condition

There is a different conclusion at side comparable to w, which can vanish
in the normalization of §4. Suppose g is fixed positive nonconstant C²
and 2π-periodic (fourfold symmetry is unnecessary), m≥8 an integer,
w=2πmp→0 with p>0. A genuine passage with lift spanning [0,2πm] and
uniform squared-radius error o(w²) from g(θ)+pθ contains a square of
side Θ_g(w). This covers exact arms regardless of the ratio p/w².

Write F=|z|²−g(arg z)−p arg z on local angle branches and z₀(t)=√g(t) exp(it).
Along this limiting curve the gradient magnitude of F₀ (p=0) is
L=√(4g+g′²/g). It differs at a maximum and a minimum of g. Choose
t₀<t₁ in (π,5π) where the arc length derivative of L has strict opposite
signs, possible by periodicity. Set l=floor(m/2), d=2πpl, comparable to w.
Use t in [t₀,t₁], s in [a d,b d] with fixed 0<a<b chosen below.
Define A,B at angles t,t+s by F(A)=u,F(B)=v with |u|,|v|≤d².
Put V=B−A, D=A−iV, C=B−iV. Evaluate F on this small parallelogram
using the branch near t, continuously lifted as t varies.

Uniformly V=s z₀′(t)+O_g(s²+ps+d²). Thus

    F(D) = s L(t)|z₀′(t)| + o(d).

Indeed the clockwise normal is outward and agrees with the normalized
gradient by its positive radial component. Choose a,b so a times the
maximum coefficient is below 1 and b times the minimum exceeds 1.
Also, with T the unit positive tangent,

    [F(C)−F(B)−F(D)+F(A)] / |V|² → Hess F₀(T,−iT) = ∂_T L.

This follows by integrating the mixed derivative over the unit parameter
square with directions V,−iV and using uniform continuity of the Hessian.
Both estimates are uniform on the box.

Add four independent genuine passage parameters with errors r_A,...,r_D.
Match their lifted angles to those of A,B,C,D, adding 2πl for C,D.
All targets are strictly interior by the choice of t and m. On the u,v
faces match u=r_A, v=r_B. On the s faces use F(D)−d−r_D.
On the t faces use the mixed difference above before division minus
(r_C−r_B−r_D+r_A). The strict signs persist since all errors are o(d²)
and |V| is comparable to d. Poincaré–Miranda gives a common zero,
hence also F(C)=d+r_C, so all four vertices are genuine. This proof
does not require a monotone passage. It gives no fixed positive cutoff
as w shrinks and leaves constant profiles and uncontrolled errors open.

## 5. Protected actual-connector phase test (corrected)

Use the exact reference arm of section 4 and a genuine continuation P=r*exp(i theta), h=r^2-g(theta)-p*theta, with a continuous lift. This is a conditional local test on a path starting at phase zero **inside the protected reference range**, or at another point with the appropriate strict starting sign. It is not automatically applicable to an endpoint of the reference arm. Assume r stays uniformly bounded away from zero and infinity. For an anchor A=P define Z_j=e^(i theta)[i^j*r+(1-i^j)c] with c=x+iy; use consistent branches near theta+j*pi/2. H_j=|Z_j|^2-g(arg Z_j)-p*arg Z_j. Genuine reference contact is H_j in 2*pi*p*Z with adjusted angular label inside [0,2*pi*m].

Set H1=0,H3=-2*pi*p. The two-contact Jacobian at c=0 is

    [-2r+a, 2r+a; -2r-a, -2r+a], a=(g'+p)/r,

with determinant 8r^2+2a^2>0 (the earlier leading matrix omitted the harmless p term). Uniform IFT gives |c|=O_g(p) while |h|=O(p). All four angular positions require padding, e.g. theta between 4*pi and 2*pi*m-4*pi, with p small. By fourfold periodicity and squared-radius balance,

    H0-H1+H2-H3=pi*p+O_g(p^2).

First-order angular perturbations cancel, including the linear pitch contribution. Therefore E=H2+2*pi*p=pi*p-h+O_g(p^2). At h=0 E>0; if h>pi*p+C*p^2 then E<0. A first-hit/IVT argument forces a square while coverage persists. For the negative direction instead choose H1=H3=0 and E=H2-2*pi*p=-pi*p-h+O_g(p^2). Hence |h|<=pi*p+C*p^2 for a protected phase-zero start in a square-free curve. For corrected radial drift d over such a path, |Delta theta|>=|d|/p-pi-C*p; between two arbitrary protected points the error bound doubles. The square here has macroscopic normalized side. The previous local oblique turnaround in oblique-turnaround.md remains independent and often sharper for constant profiles.

### 5a. Continuing from either actual endpoint by shifting the three labels

The interior phase-zero start above lies on the exact arm itself. On a Jordan
curve one cannot branch there. The anchor needs no reference label, however.
Moving the other three labels together with the following arithmetic removes
the endpoint restriction, even for an approximate reference.

Let T=2πm, p>0, m≥8N for an integer N≥1. Work with the fixed positive
fourfold C² profile of §4. A genuine continuous reference passage has lift
from 0 to T and squared radius g(φ)+pφ+δ with |δ|≤ε. Allow backtracking
(trim to a crossing in [0,T]). Assume pT≤1. Start a genuine continuation
at either crossing endpoint with matching lift θ₀=0 or T. There is a
constant C depending only on g such that, for p sufficiently small and

    B = C(Np)²,    4ε+B < πp,

square-freeness implies, until and including first |θ−θ₀|=2πN,

    |h| ≤ πp+3ε+B,    h = r²−g(θ)−pθ.

In particular this works for N proportional to min(m,1/√p) with a sufficiently
small constant when ε=o(p). No a priori bound on the continuation radius
is needed. Before angular exit, a first |h|=2πp would still have r bounded
above and away from zero by positivity of g and Np→0, so approaching the
origin cannot bypass the test.

**Proof (paper-level).** Use n=N at 0 and n=−N−1 at T. Give contacts
1,2,3 the respective labels n,2n+k,n where k=0 tests positive escape and
k=1 negative escape. For |h|≤2πp solve H₁=2πpn+u and H₃=2πpn+v for
the center c, with |u|,|v|≤ε. The determinant in §5 and compactness
(r in a fixed positive band, θ modulo 2π for the angle increments) give a
continuous small solution with |c|=O_g(Np). Indeed the initial residuals
at zero center are h−pjπ/2 minus the prescribed targets. Uniform local
uniqueness patches the solutions. By §5 the remaining residual is

    H₂−2πp(2n+k)−z = (1−2k)πp−h+u+v−z+e,   |e|≤B.

Here C absorbs the uniform second-order Taylor remainder. The adjusted
angles are θ+jπ/2+2π(label)+O_g(Np). At the lower endpoint all unperturbed
angles lie between π/2 and 2π(3N+1)+π. At the upper endpoint they lie
between T−2π(3N+2)+π and T−π/2. Both ranges have strict padding.

If the bound fails, stop at the first absolute violation of a slightly
larger level below 2πp and choose k by its sign. This keeps both signs
of h under control throughout. Apply Poincaré–Miranda on the continuation
interval, three independent reference parameter intervals and the three
error intervals [−ε,ε] for u,z,v. For ε=0 omit the error coordinates.
Match each error to δ at its parameter (weak opposite signs), and each
reference lift to its adjusted angle (strict opposite signs). The displayed
remaining residual has strict opposite signs at the continuation ends by
|h(start)|≤ε and the margin hypothesis. At the common zero, fourfold
periodicity and the label shifts give exactly the three genuine squared
radii. The anchor is genuine by construction and the side √2|r−c| is
uniformly positive. This contradicts square-freeness.

At angular exit the change in r²−g(θ) differs from ±2πNp by at most
πp+4ε+B, strictly less than 2πp. Thus a continuation reaching outside
the resulting radial band must first traverse the angular window. This
allows retracing in a nearby fold and supplies no new reference after
that exit. The Lean certificates verify the shifted balance and scalar
margin only.

## 6. Fixed C4 objective and handoff

Neither sector completion barriers nor phase confinement alone control the genuine global endpoints. In particular §5a covers the endpoint but continuing past its window requires new coverage or a new argument. Folded affine returns and connected-return.md remain genuine local obstructions. The next work must (i) audit/derive a reference extraction from actual paired winding, or (ii) use the genuine connectors at the first exit to prove new protected coverage or a fixed-curve winding budget contradiction. Keep signed advances distinct from variation, and do not infer a clearance rate from compactness. No general proof, no claim of novelty, no C4 closure.

