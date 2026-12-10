# Completion clearance, local symmetry and angular obstruction

Date: 2026-12-10. Paper-level geometric results and conditional parity application. Lean certifies scalar algebra only.

## 1. Protected core replacement

For compact square-free Γ, o in Γ and R>0 let C_R be the set of missing corners of all exact three-contact squares on Γ with side s≥R/(2sqrt(2)). This is compact, since the three contacts are in Γ and the fourth corner is an affine combination of them, and the cutoff excludes degeneracy. Write δ_R=dist(o,C_R)>0, with δ_R=+infinity if empty.

If ρ<min(δ_R,R/(1+2sqrt(2))), any modification of Γ supported in B(o,ρ), remaining there, creates no square with a vertex outside B(o,R). Indeed such a new square must touch the modification. If two vertices were within ρ, s≤2ρ and diameter≤2sqrt(2)ρ, contradicting diameter≥R−ρ. Exactly one vertex is modified, the other three are original. Since s≥(R−ρ)/sqrt(2)>R/(2sqrt(2)), the modified contact belongs to C_R, contradicting its distance <δ_R. This is independent of the length, regularity or winding of the replacement. The square-free hypothesis can be relaxed to excluding original squares that cross the region under consideration and protecting its completion set, but no such generalization is needed here.

## 2. NEW: uniform linear clearance at two-line tangent cones

Suppose there are two lines L1,L2 through o (not necessarily distinct) and a neighborhood of o such that for every x in Γ in that neighborhood,
    dist(x,L1 union L2) ≤ |x−o|/16.
In particular this holds at any point whose tangent directions are contained in at most two lines, after shrinking the neighborhood. No graph, rectifiability or monotone radial projection is required.

For an exact three-contact square with missing corner q, put h=|q−o|, s=side length. Assume all three contacts lie in the stated neighborhood, and h≤s/4. Their displacement vectors from q are u, v=±Ju, u+v, with norms s,s,sqrt(2)s. Every pair has determinant magnitude s². At least two of the three contacts are within their required relative tube of the same line Lj. In coordinates with Lj horizontal, the transverse components of the corresponding displacement vectors have absolute value at most
    d=(sqrt(2)s+h)/16+h ≤ 23s/64,
using sqrt(2)≤3/2. The sum of the absolute horizontal components of this pair is at most the sum of their lengths, ≤(1+sqrt(2))s≤5s/2. Thus the determinant magnitude is at most (5s/2)(23s/64)=115s²/128<s², contradiction. Hence h>s/4.

Under square-freeness, for every sufficiently small R this implies
    δ_R > R/(8sqrt(2)),
interpreting +infinity as above. Otherwise a sequence R_n→0 gives completions q_n with |q_n−o|≤R_n/(8sqrt(2)) and s_n≥R_n/(2sqrt(2)), hence |q_n−o|≤s_n/4. Compactness of Γ implies s_n→0: a subsequence bounded away from zero would yield an exact square with fourth contact o. Thus all three contacts approach o, and the determinant contradiction applies. This proves a positive linear lower bound, not a uniform bound independent of the point or curve for the radius at which it starts.

The same proof allows the two lines to vary with s, provided the relative two-line condition holds for all three contact radii whenever s is small and h≤s/4; in that case all contact radii lie in [3s/4,7s/4]. Thus even twisting cones can be used if each sufficiently small annulus in that range fits two common line tubes with relative width 1/16. One favorable isolated annulus does not establish the lower bound on δ_R, because its definition includes all larger s.

## 3. Necessary blowup pattern if normalized clearance fails

For any square-free compact Γ and point o in Γ, if liminf_{R→0} δ_R/R=0, choose R_n→0 and q_n∈C_{R_n} with h_n/R_n→0. Corresponding sides s_n≥R_n/(2sqrt(2)) satisfy h_n/s_n→0, and by compactness s_n→0 as above. After passing to a subsequence, the oriented unit leg vectors converge to e and ±Je. The normalized three original contacts converge to
    (a_n−o)/s_n→e,
    (b_n−o)/s_n→±Je,
    (c_n−o)/s_n→e±Je.
These are three distinct directions separated successively by 45 degrees, with radial ratios 1:1:sqrt(2). Thus any angular tangent cone at o contains all three directions. This is stronger than an arbitrary nonflat blowup. It does not itself produce a square on Γ: the limiting square is at a vanishing scale. The converse (presence of the directions implies small exact completion clearance) is not proved.

In particular failure of linear clearance is impossible at any point with at most two projective tangent directions, or at a point whose tangent cone lies in a sector of aperture strictly less than pi/2. The latter follows because the two unit leg directions are orthogonal. More generally a compact angular direction set avoiding all rotated triples {e,Je,(e+Je)/sqrt(2)} and reflected triples also gives positive liminf by the subsequence argument. This is a qualitative positive constant depending on that set, not the explicit two-line constant.

## 4. Independent symmetry and winding observations

If a centrally symmetric embedded arc consists of α(t),−α(t) meeting at o=0, square-freeness implies α(t)^4 is injective on one arm: equality of fourth powers forces multiplication by 1,−1,i,−i; the first two violate injectivity or branch disjointness, the last two produce a centered square. Relative embedded smoothing of this quotient, straight near its initial point, then lifting along the fourth-root covering away from zero, preserves the absence of centered squares. Uniform convergence of the lift can be arranged: near zero all fourth roots have small modulus; off zero use local inverse branches and the endpoint matching lift. Fixed regular endpoint collars keep the smoothed arc disjoint from the unchanged remainder.

For a locally half-turn symmetric smoothed region, every square entirely contained there pairs with its distinct half-turn image unless its center is o. Hence the finite count in such a region is even if centered squares are excluded. A global odd-square-count contradiction is conditional on smooth transverse approximations respecting those regions and all squares being confined to them. Care is needed for finite neighborhoods with fixed collars and square configurations using a fixed center contact. At noncentered squares there is at most one antipodal contact pair, and one independent normal perturbation per orbit plus center translations supplies candidate residual directions. At a contact exactly at o the value perturbation is fixed and a center translation supplies its normal direction. A fully relative transversality proof and localization uniform under the chosen perturbations are required before treating the full symmetry theorem as established. The algebraic pairing and quotient injection themselves do not require these claims.

For the asymmetric-core application, the protected core lemma allows replacement by a smooth symmetric continuation if the original annulus already has the required symmetry and the new boundary agrees outside the small disk. The linear clearance result ensures the numerical protection condition for sufficiently small R and ρ<R/(8sqrt(2)) at two-line tangent points. It does NOT imply the annulus is symmetric. A global parity contradiction remains conditional on obtaining a transverse smooth approximant with all squares confined in symmetric regions. No claim that an arbitrary asymmetric core or annulus has even local square parity.

Pocket winding conservation: for three cyclically ordered contacts A,B,C and missing corner Q, close each of the three Jordan arcs by its chord. Q lies off the chords and, under square-freeness, off Γ. The three individual winding indices about Q are constant along connected nondegenerate families, and their sum is Ind(Γ,Q), since the reversed triangle has zero winding about Q. A nonzero pocket index puts Q in the arc's convex hull; if rectifiable, arc length is ≥|Q−X|+|Q−Y| by convexity of the sum of distances to the endpoints X,Y. No proof that a local pocket has nonzero index.

## 5. Remaining gap

We have proved positive linear completion clearance at two-line tangent cones and a precise angular obstruction to vanishing normalized clearance. For arbitrary Jordan curves there is no demonstrated pointwise bound on tangent-direction sets; even if a protected core is available, an arbitrary annulus cannot yet be symmetrized without allowing squares to move through its boundary. The unrestricted Square Peg Conjecture remains open. This note does not assert novelty or formal verification of the topology. The Lean companion certifies determinants, rational margins, core localization, and the fourth-power factorization.
