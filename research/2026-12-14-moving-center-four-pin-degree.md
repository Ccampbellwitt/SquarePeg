# R4 — Moving-center and moving-curve four-pin method: odd balanced-level degree

2026-12-14. PAPER LEVEL. New route from the user's four-pin sketch and suggestion to scale/translate the Jordan curve instead of changing the square. Preserves all C4 research. The equal-value and finite-scale continuation theorems below are unconditional. The square-free consequences expose the precise remaining noncollapse obstacle. ROOT OPEN.

## 1. Two exactly equivalent configurations

Let Gamma be a planar Jordan curve, Omega its bounded interior, J a counterclockwise quarter turn, u=(cos theta,sin theta), v=Ju. The four pins of center O and radius r>0 are
    P1=O+r*u, P2=O+r*v, P3=O-r*u, P4=O-r*v.
They form an exact square of diagonal 2r and side sqrt(2)r. The center is an unknown in the entire plane, not a prescribed center or necessarily a point of Omega. Equivalently fix the four square vertices (1,0),(0,1),(-1,0),(0,-1) and translate, rotate and scale the curve:
    Gamma' = R_{-theta}(Gamma-O)/r.
All four fixed vertices lie on Gamma' iff the original pins are genuine boundary contacts. Thus the user's moving-curve normalization is exactly the moving-square problem. Shrinking the transformed curve into a bounding square does not imply corner contacts; we need the four individual equations. Rotation remains a free parameter for the unrestricted conjecture.

Choose a continuous defining function f with f>0 on Omega, f=0 exactly on Gamma, f<0 on the exterior, and f(z)=-|z|² outside a sufficiently large disk. Such an f is obtained by starting with signed distance and blending with the negative quadratic outside a disk containing cl Omega. This is a convenient defining function, not necessarily signed distance. Put a_j=f(P_j),
    A=a1-a3, B=a2-a4,
    D=A*u+B*v,
    C=a1+a3-a2-a4,
    m=(a1+a2+a3+a4)/4.
The three real equations D=0,C=0 mean exactly all a_j=m. The final required equation is m=0. Radius must be positive.

## 2. Fixed positive radius: odd balanced-level index

For every fixed r>0, there is a center O and orientation theta for which D=0,C=0. In fact the balanced-zero set has odd mod-two index.

Here are the details. Under theta->theta+pi/2 the four a_j cycle, (A,B)->(B,-A), (u,v)->(v,-u), so D is unchanged and C changes sign. Consequently (D,C) is a continuous section of a rank-three real vector bundle over R² x (R/(pi/2 Z)): the first two physical coordinates are trivial, the third is the real line with sign reversal across the orientation seam. The base orientation circle describes unlabeled squares up to quarter-turn. For a finite radius range 0<r0<=r<=r1, choose a center disk B_R large enough that for |O|>=R all four pins are in the region f(z)=-|z|². There
    A=-4r O dot u, B=-4r O dot v,
    D=-4r O, C=0.
Hence no zero is on the center boundary. The same holds during the continuous section homotopy from f to the everywhere quadratic f0(z)=-|z|², because the two functions agree in that outside region.

Use the mod-two relative zero index for a continuous rank-n real bundle section over a compact n-manifold with boundary, with no boundary zeros. For clarity this is the parity of zeros of a sufficiently close generic transverse smooth section, with the bundle and manifold smooth structures fixed. Uniform approximation and a small generic perturbation preserve nonvanishing at the boundary. Relative homotopy invariance follows by generic transverse approximation of a homotopy: the zero set is a compact 1-manifold whose boundary is the zeros at the two ends, so the parity agrees. No orientation is needed. The same construction gives localized index for a clopen subset of a compact zero set, by isolating it in a relatively compact neighborhood with no other zeros and approximating there; additivity and stability follow from the same argument. This does not assume finite zeros or smoothness of Gamma or f.

At f0 the section is (-4r O,0). Homotope it to the reference section
    (-4r O, cos(2theta)).
The last coordinate has exactly the required sign reversal across the quarter-turn seam. It has exactly one simple zero on the orientation circle modulo pi/2, and the first two coordinates have exactly one transverse zero O=0. Thus the reference section has exactly one transverse zero on the entire three-dimensional parameter domain. The total index is 1 mod 2. Invariance yields the claimed balanced existence for EVERY positive radius, without any claim that the common value is zero.

There is also a direct alternative proof of existence without invoking the rank-three section index: for each theta the plane map D has Brouwer degree one on the center disk, since its boundary value is -4r O. If C never vanishes on its compact zero relation, split the relation into C-positive and C-negative parts; each localized mod-two degree is locally constant as theta varies and their sum is one. A quarter-turn exchanges those two parts, forcing the degrees equal, contradiction. The bundle index argument additionally gives the continuation statement below.

## 3. Connected continuation across any positive finite radius range

Let Zbal be the compact balanced-zero relation on B_R x (R/(pi/2 Z)) x [r0,r1], with the same R as above. For each clopen subset of Zbal, its localized mod-two index on the radius fiber is constant across the connected interval. To justify local stability, at a given radius choose disjoint isolating neighborhoods of the compact selected and unselected zeros (allow an empty set); compactness ensures that the same neighborhoods isolate the corresponding clopen pieces in sufficiently nearby fibers, and homotopy invariance gives stability. Their indices sum to the total index one.

Take nested finite clopen chain partitions of Zbal with mesh in the chain-step sense tending to zero; each refinement of an odd block has an odd subblock by additivity. Every selected odd block meets every radius fiber. The decreasing intersection is a compact connected subset projecting onto ALL [r0,r1]. Connectedness follows because a disconnected compact limit would admit a positive-distance separation into two compact subsets, incompatible with sufficiently fine chain-connected containing blocks and compactness. This is a genuine connected balance family, not a continuous choice of O,theta as functions of r.

If r1>diam Gamma/2, every balanced configuration at r1 has m<0: if m>=0, all four pins belong to cl Omega, whose diameter is diam Gamma by convexity of its convex hull, while opposite pins are separated by 2r1>diam Gamma. Thus if a connected balance family reaching r1 contains ANY positive m at its other end or anywhere along it, continuity forces m=0 at a radius >=r0>0 and hence a square. The unproved step is to force such a family to include positive m. Merely obtaining one positive balanced configuration and one negative configuration on potentially different components does not suffice.

## 4. A precise positive-degree cancellation condition near the curve

Choose a more specific f inside Omega. By the Riemann mapping theorem let phi:Omega->unit disk be a conformal bijection, let p=phi^{-1}(0), and set f(z)=1-|phi(z)|² on Omega. This tends to zero at Gamma by properness of phi (preimages of closed smaller disks are compact in Omega); combine with the exterior defining function of section 1. Inside Omega, f is smooth, has precisely one critical point p, and its Hessian there is a negative scalar multiple of the identity. Indeed phi' never vanishes and grad |phi|² is nonzero away from phi=0. Near p, grad f(O)=-2c(O-p)+o(|O-p|) with c=|phi'(p)|²>0.

Take a sufficiently small closed disk B_e(p) inside Omega with grad f(O) dot (O-p)<0 on its boundary. For all sufficiently small r>0, every pin from a center in that disk stays inside Omega. Uniformly on this center disk and orientation circle,
    D/(2r) -> grad f(O) as r->0,
by the first-order difference formula and uniform continuity of grad f on a compact interior neighborhood. Thus on the center-disk boundary, D dot (O-p)<0 for all small r. The local index of the balanced section on B_e(p) x orientation circle equals one: homotope its first two coordinates to -4rc(O-p) by a convex combination (strict inward dot product on the boundary persists), and its third twisted coordinate to cos(2theta), with the same boundary nonvanishing. This reference has exactly one transverse zero. Every balanced configuration in this center disk is positive, so there is an odd LOCAL positive index at small radius, with no reliance on the general balanced component being that one.

Now assume square-freeness. On every compact positive radius interval, m never vanishes on the balanced zero relation. The positive and negative subsets are disjoint compact clopen subsets, so their localized indices are each constant throughout the interval. At a radius larger than diam Gamma/2, the positive subset is empty. Therefore for EVERY r>0 the TOTAL positive balance index is zero mod 2, while the negative index is one. This is a necessary consequence of square-freeness.

Combining with the odd local positive index near p, for every sufficiently small r there is another odd-index positive balanced zero subset outside B_e(p), so its index cancels the central one. Those additional positive centers must approach Gamma uniformly as r->0. Proof: if a sequence of such centers at radii tending to zero stays a fixed positive distance from Gamma, take a convergent subsequence (all positive pins lie in bounded Omega, hence centers are bounded). Its limit is in cl Omega since the pins converge to the center. Away from Gamma and outside the chosen center disk the limit is in Omega minus the disk's interior, where grad f is nonzero. The uniform difference convergence D/(2r)->grad f on an interior neighborhood contradicts D=0. Hence these balancing centers approach Gamma, the four pin lengths tend to zero, and their common positive defining value tends to zero. This is a forced compensating positive index near collapse, not a square. No bound on the rate or normalized geometry of this degeneration is established.

## 5. Exact current target and relationship to C4

The four-pin/moving-curve model gives a rigorous global odd balance index, connected balanced continuation over every finite positive scale interval, and an isolated central odd positive balance contribution at small radius. Under square-freeness that contribution MUST be canceled by an additional odd positive contribution near Gamma as the radius tends to zero. The total positive index cannot change to negative without a noncollapsed square.

The exact remaining target is to exclude that near-boundary compensating index (or show that an odd connected balance component actually links positive and negative levels at a positive radius). It is not legitimate to infer that the central local odd index is the full positive index, to assume the balance family is a graph over scale, or to use a naive four-equations/four-unknowns count as existence. The earlier C4 work on winding, collapse, clearance and true boundary returns can be applied to the forced near-boundary balanced families, but no such exclusion is currently proved. The moving-curve normalization gives the same target in the limit of large rescaling 1/r. Preserve prior research. No redundant scalar Lean lemma added; substantive topology remains paper-level. ROOT and C4 OPEN.
