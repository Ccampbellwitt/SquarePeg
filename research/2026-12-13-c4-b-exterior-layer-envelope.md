# C4-B: Joint layer quantization and exterior missing-trace area envelope (K91–K93)
2026-12-13. Paper-level refinement of K83–K90 on K50 exact polygon loops. C4 and ROOT OPEN. C4-A preserved. No new Lean verification. The results below do not assume bounded unsigned multiplicity, a bound on winding multiplicity, or zero area of the limiting missing trace.

## K91 — Joint positive/negative layer error and support-area obstruction
For fixed polygon n abbreviate S=S_n, w=w_n, and let J be the unweighted sum of action distances of the double-crossing switches, or the finite multiset from the fixed-n perturbation argument in K88. Define
  a_k=area{w≥k}, b_k=area{w≤−k}, k≥1.
The support of w is bounded, and both sequences eventually vanish for fixed n. Use K87 with the integer weights g(j)=1_{j≥k} and g(j)=1_{j≤−k}, now including the positive threshold k=1. At a crossing with sectors m,m+1,m+2,m+1, its second difference is nonzero at at most two adjacent integer thresholds across BOTH sets of weights together. Indeed the negative-layer weights are the complements of the positive-threshold step functions at thresholds 1−k≤0, whereas the positive layers use thresholds k≥1. Thus, taking the quotient-circle distance before summing, 
  sum_{k≥1} [dist(a_k,S Z)+dist(b_k,S Z)] ≤ 2J.                 (1)
For nongeneric traces the same finite perturbation and crossing-parameter limit as K88 proves (1) for a SINGLE multiset of original same-missing-point switches and all thresholds: for fixed n the total number of perturbed edges bounds all winding indices, so only finitely many thresholds need be retained. Use dominated convergence for the layer areas as in K88. No assumption that the perturbation is itself a triple loop.

Let A_k,B_k be nearest nonnegative integers to a_k/S,b_k/S, respectively, resolving ties by rounding down. The integer sequences are nonincreasing and eventually zero. By (1),
  sum_k [|a_k−S A_k|+|b_k−S B_k|] ≤ 2J.
Also sum_k(a_k−b_k)=S by K51. Hence if 2J<S, then sum_k(A_k−B_k)=1, since the integer difference from 1 has magnitude less than 1. This is a simultaneous, approximate quantization of ALL winding-layer areas, with a total error bound independent of the number of layers. It is not a pointwise statement about the winding of the limiting continuum.

For any 0<η≤S, if b_1≤S−η then every negative layer has b_k≤S−η, and
  2J ≥ sum_k dist(b_k,S Z) ≥ (η/S) sum_k b_k.                (2)
Similarly if a_1≤S−η, the same estimate applies to all positive layers. In particular, small negative support with fixed positive negative signed mass cannot be rescued by arbitrarily large negative multiplicity. For the exterior-sign branch K52 gives sum b_k≥c0>0, so if J→0 along a subsequence and S_n→S_*:=area Ω>0, then liminf b_1≥S_*; otherwise (2) would force a positive defect. This uses only support area, not the area of the missing trace M. In the concentrating alternative of K55, if |M|<S_*, we can choose a fixed small neighborhood of M of area strictly less than S_*; the integral of negative winding magnitude outside that neighborhood tends to zero, so the area of its negative support outside is at most that integral (w is integer). Hence (2) gives a uniform positive exterior defect in that particular concentration case. This does NOT show |M|<S_* in general.

## K92 — Exterior zero-defect limit requires at least triple area; quantitative version
In exterior sign the positive support E_1={w≥1} contains Ω_n and a fixed positive-area exterior collar disk, by K51. Fix a uniform c>0 such that a_1≥S+c for all sufficiently late n. The total negative mass is sum b_k=sum a_k−S≥c. Put H_n=area(conv M_n), where M_n=D_n(L_n). All nonzero winding lies within this convex hull, since the loop can be contracted inside its hull avoiding any outside point. In particular the positive and negative supports are disjoint, so a_1+b_1≤H_n.

If the potential is constant on every missing fiber (J=0), every layer area is an integer multiple of S by (1). Thus a_1≥2S, and b_1≥S because the negative mass is positive. Therefore H_n≥3S. This also follows from the disjoint quantized faces of K85, but the layer formulation yields a quantitative version without needing continuity of individual face areas.

Assume along a subsequence H_n≤3S_n−δ for a fixed δ>0. If J<min(c,δ/2), the single-level inequality for a_1 in K87 gives dist(a_1,S Z)≤J, since each crossing contributes at most once to that level. Because a_1≥S+c, its nearest multiple must be at least 2S; therefore a_1≥2S−J. The disjoint-support bound yields b_1≤S−δ+J≤S−δ/2. If δ/2>S this is already impossible since b_1≥0 (and at equality negative mass cannot be positive). Otherwise (2) with η=δ/2 gives
  2J ≥ (δ/(2S)) sum_k b_k ≥ δ c/(2 S_max),
where S_max≥sup S_n. In all cases
  J ≥ min(c, δ/2, δ c/(4 S_max)) > 0.                          (3)
Thus the exterior branch also has a uniform unweighted action-defect bound under the strict triple-area hull gap. Conversely J→0 forces liminf (H_n−3S_n)≥0. Hausdorff convergence M_n→M implies Hausdorff convergence of their convex hulls and convergence of their areas (compact convex plane sets have boundary area zero, including degenerate cases; points outside/strictly inside stabilize under Hausdorff convergence). Together with S_n→S_* by K03, this implies |conv M|≥3S_* for a zero-defect subsequence. These are necessary conditions, not a bound on the actual hull area for all Jordan curves.

## K93 — Explicit square-geometry envelope for the missing trace
For every reference point p∈R² define R(p)=max_{X∈Γ}|X−p| and m(p)=min_{X∈Γ}|X−p|. All exact triples satisfy the pointwise identity
  |A−p|²+|B−p|²=|C−p|²+|D−p|².
The genuine points A,B,C lie on the SAME Γ; hence
  |D−p|² ≤ 2 R(p)²−m(p)².
It follows that M and its convex hull lie in the closed convex envelope
  E_Γ = intersection over p∈R² of B_closed(p,sqrt(2R(p)²−m(p)²)).
This envelope is compact and nonempty whenever exact triples exist. The identical estimate holds on the approximating polygons, with R_n,m_n from Γ_n. For any finite list of reference points, the corresponding radii converge, since distance/max distance are Hausdorff continuous. In particular, if for any p
  π(2R(p)²−m(p)²) < 3 area Ω,
then H_n≤π(2R_n(p)²−m_n(p)²)≤3S_n−δ with a uniform δ>0 for late n. Inequality (3) then gives an explicit exterior defect lower bound. More generally |E_Γ|<3 area Ω suffices: compactness of the intersection of disks gives a finite subcollection whose intersection area is still strictly below 3 area Ω, by finite subcovers of the complement of a small neighborhood of E_Γ in one bounded reference disk and outer regularity of area. The finite polygon envelopes are eventually contained in every fixed neighborhood of that finite intersection by compactness and radius convergence, hence have the required hull-area gap. No claim that arbitrary Jordan curves satisfy this geometric condition; deep indentations or a very small interior area relative to outer diameter can make the one-disk test fail. This is a conditional exclusion of zero action defect in the exterior sign, not a proof that the actual action defect vanishes.

## Remaining target
The interior-sign result of K88 and the exterior-sign quantitative result here identify when the same unweighted sum J must stay positive. If one seeks to force J→0, exterior sign now additionally requires large positive and negative winding supports, with a combined hull area at least three times the genuine area; mere winding concentration in small negative supports cannot suffice. K93 uses an actual square identity and common genuine boundary, but does not bound this envelope universally or rule out the positive defect itself. The central unsolved implication remains deriving action compatibility or a genuine square from positive fiber-action defect, using actual global square exclusion and genuine winding. K90 rules out local contact algebra alone. Diagonal collapse remains open. No full conjecture proof, no new Lean claim.
