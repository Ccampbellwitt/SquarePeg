# Research consolidation: phases 196–330

Status: paper-level research, not a proof of Toeplitz's conjecture. No new Lean claims. Earlier phase numbering is retained for traceability; repeated arguments are consolidated.

## 196–236: chord and rectangle geometry

Write opposite vertices as m±u,m±v with |u|=|v|=r>0. Side squares are 2r²±2u·v; area A=2|det(u,v)|. Normalized imbalance H=−u·v/r² and efficiency η=A/(2r²) satisfy H²+η²=1. A connected cyclically invariant noncollapsed rectangle family forces H=0 by sign reversal (allow labeled partial collisions in the compactification). Existence of such a family is open.

For a fixed midpoint-radius fiber, projective chord directions cannot contain an orthogonal pair under the square-free hypothesis. The compact direction set and its quarter-turn translate are disjoint, hence its angular measure is strictly below π/2. Pairwise nonorthogonality does not imply semicircle confinement: directions 0,60,120 degrees are a counterexample. For three unit directions with pairwise dots a,b,c, the Gram determinant gives a²+b²+c²=1+2abc. The sum is at least 3/4 by the frame-potential inequality; equality is equispacing. A distributed triple has negative product and sum below 1; collision forces sum at least 1. A continuous positive-radius transition between these regimes forces an orthogonal pair. Existence of the required triple family is open. For n unit directions the sum of squared pairwise dots is at least n(n−2)/4 by the trace inequality for the 2×2 frame operator.

Single-diagonal endpoint exchange in a loop of genuine ordered rectangles is impossible: cyclic boundary order cannot change without collision. Do not use that proposed obstruction as a proof. Diagonal exchange on the unordered rectangle double locus is a different covering; nontriviality would force a square by the sign of the dot product with positively oriented diagonal representatives. Nontriviality is not established.

The midpoint-radius map on the chord Möbius band cannot be injective: capping its boundary with the planar Jordan disk would embed RP² in R³, contrary to Alexander duality with integral coefficients. This is the known rectangle-existence argument, not a square theorem.

## 237–264: variational and signed-distance formulations

On the compact relaxed rectangle space (including total collapse), D=2r²−A≥0 and for r>0, D=4(u·v)²/(2r²+A). The penalized maximum V(λ)=max(A−λD) is nonnegative, convex, nonincreasing for λ≥0, and tends to the maximum square area (zero if none). Indeed maximizing configurations satisfy D≤Amax/λ and compactness gives a limiting zero-defect configuration. A positive limit is unproved. For area threshold s>0 the maximum efficiency Q(s) over A≥s is attained and left-continuous on its nonempty domain.

A largest vertex-feasible square has radius at least the inradius and at most half the diameter; a single boundary contact cannot maximize it, since expansion about that vertex preserves the other interior vertices for a short time. This argument concerns vertex feasibility, not full containment.

For a boundary chord p,q, let f± be signed distances at the other two vertices of its diagonal square. G=f+−f− reverses under endpoint exchange. Antipodal parameter chords therefore admit a G=0 configuration of positive size, but the common value need not vanish. A connected G=0 family with opposite common-value signs and positive chord lower bound would suffice. The ordered chord cylinder retracts equivariantly to its antipodal core. In the square-free case the normalized pair (f++f−,f+−f−) defines a circle map with conjugation symmetry. On the antipodal core its winding is zero, and the parity of the integer in the angle-lift relation φ(t+1/2)+φ(t)=2πk is invariant under equivariant homotopy. Both constant real signs are possible abstractly; no contradiction follows from symmetry alone.

## 266–287: balance index

For four defining-function values a,b,c,d at successive square vertices set M=(a+b+c+d)/4, P=(a−c)/2, Q=(b−d)/2, K=(a+c−b−d)/4. The sum of squares is 4M²+2P²+2Q²+4K². Quarter turn acts as (M,P,Q,K)→(M,Q,−P,−K). The physical vector Pu+QJu is invariant and K belongs to the sign line over orientations modulo π/2. Balance P=Q=K=0 means all four values equal M.

Use f=1−|φ|² inside, with φ a conformal map onto the disk, continuous zero boundary and negative exterior extension. It has a unique interior critical point z0 with negative definite Hessian. The implicit function theorem applied to P/r,Q/r gives a unique nearby balanced center for each small r and orientation. Quarter-turn symmetry makes K anti-periodic, forcing a zero. For a precise local index computation one can instead use f=(1−|φ|²)(1+ε(Re φ)²), 0<ε<1. In disk coordinates its only critical point is 0 (differentiate explicitly); its Hessian there is anisotropic. After solving the center equations, K/r² tends in C¹ in orientation to one quarter of the difference of the two directional Hessian values. This has one simple zero modulo π/2. Thus the local mod-2 index is 1. For the isotropic choice, the same index follows by a small anisotropic homotopy on a fixed center neighborhood with no lateral zeros, or by the Möbius sign-line obstruction.

For fixed positive radius the balance section has rank three on center-plane × orientation circle. Under the no-square assumption the positive balanced zeros form a compact set over every compact positive radius interval: centers bounded, and accumulation at M=0 would be an inscribed square. Localized mod-2 Euler index is consequently homotopy invariant (standard relative index theory; formal audit pending). For r>diam(Γ)/2 no positive balanced zeros exist. Hence the positive index must be zero at every r>0 under that assumption. The core contribution 1 forces a compensating boundary contribution 1. This is a necessary condition, not a contradiction. On compact interior subsets, P/r,Q/r converge uniformly to directional derivatives; extra zeros cannot accumulate away from z0. Exterior centers of positive balanced squares are within r of the boundary. Additional interior centers must approach the boundary.

## 288–304: boundary blowup and conformal levels

For the isotropic conformal f, near the boundary |∇f(m)|≥|φ'(m)|. With δ=dist(m,Γ), univalent distortion on B(m,δ/2) and Cauchy estimates give ||D²f||≤C|φ'(m)|/δ (use |φ|≤1 and Schwarz/Cauchy derivative bounds). If r≤δ/2, opposite-pair balance and Taylor estimates imply |∇f(m)|≤Cr|φ'(m)|/(√2 δ). Thus δ≤C0 r; if r>δ/2 the bound is immediate. This applies to additional balanced centers near the boundary, not the core. Rescaled signed distances are 1-Lipschitz, vanish at the chosen nearest boundary point and admit locally uniform subsequential limits. Rescaled centers and orientations converge to a unit-radius square with nonnegative signed distances at its vertices. Equality of conformal values does NOT imply equality of signed distances. Compactness of conformal functions normalized by the common vertex value remains open.

If h(x)=a·x+b+e(x) at square vertices and |e|≤ε, equal values force r²|a|²≤2ε² by opposite-pair subtraction. Nonconstant affine or strictly monotone one-coordinate limits cannot support equal-value squares.

Positive balanced squares for the isotropic f are exactly squares on Γρ=ψ(ρS¹), ρ=√(1−M), ψ=φ⁻¹. Carathéodory extension yields uniform error e≤ωψ(1−ρ). A square of side s transferred by its parameters to Γ has width at least s−2e in every direction. For any transferred vertex p and R>√2s+2e, βΓ(p,R)≥(s/2−e)/R. Hence collapsing squares with e/s→0 contradict uniform vanishing flatness. The survival-ratio hypothesis is not universal. A nonzero limsup of square sizes suffices by compactness; its converse is not claimed. Area A(ρ)=πΣ n|a_n|²ρ^(2n)≥π|a1|²ρ² for ψ(z)=Σa_n z^n. No area-to-inscribed-square bound has been established here.

## 305–312: persistent scale and approximate symmetry

Koebe quarter theorem gives an interior disk of radius ρ|a1|/4 at a0, and contained squares of side at least ρ|a1|/(2√2) in the supremum sense (closed disk lies in the closure). A comparison between maximal contained and inscribed square sizes is open. In a centrally symmetric Jordan domain containing B(0,R), Γ and JΓ intersect: disjoint boundaries with overlapping interiors would imply strict nesting, impossible for equal areas. Symmetry supplies all four vertices, with side ≥√2R. If dH(Γ,−Γ)≤ε instead, two adjacent vertices are exact and the other two have error ≤ε. For ψ, the even part E(z)=(ψ(z)+ψ(−z))/2−a0 bounds this symmetry defect by 2 max|E| on |z|=ρ. Removing even terms need not preserve injectivity; their size need not tend to zero.

## 313–321: quantitative correction

For CCW square constraints F=(p2−p1−J(p1−p0), p3−p0−J(p1−p0)), perturbing each vertex by ≤ε changes each vector component by ≤(2+√2)ε and the combined Euclidean norm by ≤(2+2√2)ε. If boundary points move by a further η, the corrected side is ≥s−2ε−2η.

On a box [−h,h]^4 of independent disjoint boundary arcs, write F(t)=F(0)+At+E(t), with A invertible. If ||A⁻¹F(0)||∞+sup||A⁻¹E(t)||∞<h, Poincaré–Miranda applied to A⁻¹F gives a zero. No differentiability is required. For affine arc directions wj the columns of A in two vector blocks are (Jw0,(J−I)w0), (−(I+J)w1,−Jw1), (w2,0), (0,w3). Invertibility is sufficient, not necessary (circle rotation gives a kernel).

For bounded open U in a parameter chart with F nonzero on its boundary and nonzero Brouwer degree, Δ=min_boundary ||F||>0 protects zeros against perturbations of norm <Δ. If every first edge on closure U has length ≥s0>0, a uniform curve perturbation ε<min(Δ/(2+2√2),s0/2) preserves a square of side ≥s0−2ε. A universal essential region with a persistent margin is not established. Ordinary degree can cancel under cyclic relabeling.

## 322–330: defect barriers and collapse corners

On the compact four-parameter torus define D=max pairwise distance and μΓ(δ)=min_{D≥δ}||F|| for nonempty truncations. Under the no-square hypothesis μΓ(δ)>0 for every δ>0 because F=0 implies exact square or total collapse. For a square of side s on a uniformly ε-close parametrized curve, μΓ(√2s−2ε)≤(2+2√2)ε when the argument is positive. If a power-law lower bound μΓ(δ)≥cδ^α holds for sufficiently small δ, then for sufficiently small ε,
s≤√2ε+( (2+2√2)ε/c )^(1/α)/√2.
Compactness alone does not supply a power law. No actual square-free Jordan example is known.

The inverse continuity modulus νγ bounds all transferred pairwise circular parameter distances by νγ(√2s+2ε). Thus collapse is localized in parameter space. For cyclically ordered tuples with gaps gi summing to 1, collapse approaches one of four corners of the closed gap simplex. On max gi≤1−η, 0<η<1/2, some pair has circular separation ≥η/2 (otherwise all lie in an arc shorter than η). Thus D≥mγ(η/2)>0, where mγ(a) is the minimum chord length for circular separation ≥a. Under the no-square hypothesis, uniform approximations eventually have no cyclically ordered square zeros on this truncated region. This confines zeros but does not show their relative index vanishes. Four corners become one after cyclic quotient, so counting four copies is invalid.

## Remaining proof obligations

1. Audit relative Euler index and localization rigorously, including all compactness and bundle hypotheses.
2. Establish a mechanism preventing essential index absorption at collapse corners or prove an independent positive-scale square bound.
3. Control conformal boundary blowups without assuming smoothness or monotone limiting defining functions.
4. Establish a persistent essential configuration region or a contained-to-inscribed comparison, if possible.

The proposed boundary-index vanishing under the no-square assumption would contradict the necessary odd boundary contribution; it is not proved. None of the conditional hypotheses above should be silently promoted to universal statements. This consolidation is documentation only; existing Lean results remain unchanged.
