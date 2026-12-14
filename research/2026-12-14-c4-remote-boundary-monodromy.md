# C4-G: Forced remote boundary monodromy and endpoint coverage

2026-12-14. ROOT/C4 OPEN. Strengthens 2026-12-14-c4-midpoint-degree-branches.md and the midpoint-fiber topology. All conclusions below are paper-level and use the actual original midpoint map, not the unverified anchored-collar theorem or conformal winding extraction. Preserve C4-A/B/C/G. No claim of universal square existence.

## 1. Remove the local-symmetry-only escape

Keep notation M, Δ, p, Ω, Γ, F_z from the midpoint-degree note. Assume square-freeness and that no interior midpoint has three disjoint odd clopen groups. Then each interior fiber has its unique active connected component C_z, upper semicontinuous in Ω, and every component of every full midpoint fiber is a point or arc by the midpoint-fiber topology.

For P∈Γ write B_P for the connected component of F_P containing the unique collapsed chord Δ(P). The graph of B_P over Γ is closed. In fact if P_n→P and x_n∈B_(P_n) converge to x, take a Hausdorff subsequential limit of the compact connected B_(P_n) in M. The limit is connected, contained in F_P by continuity of p, and contains x and Δ(P) by continuity of the diagonal map. Thus x∈B_P.

If every interior active-component limit at a boundary point P belongs to B_P, then
  N = (union_{z∈Ω} C_z) union (union_{P∈Γ} B_P)
is compact by the two closed graph properties and the assumed boundary limit condition. It maps onto the closed Jordan disk by p, with each fiber contractible. The same Vietoris–Begle argument as before gives H^1(N;Z)=0 in Cech cohomology, contradictory to the degree-two restriction of the Möbius core class on Δ⊂N. Thus some interior active chord limit lies in a component of F_P OTHER than B_P. This rules out the entire local-symmetry-only escape branch. It does not rule out centrally symmetric subarcs occurring alongside remote escapes.

Such an escape has odd local degree in a clopen remote piece disjoint from Δ, by the argument of the previous note. Hence the following unconditional alternative under hypothetical square-freeness holds:
(A) some interior midpoint has three odd clopen groups; or
(B) there exists a boundary point with an actual odd remote piece that stays odd across the boundary.
No claim that the three-group branch is impossible.

## 2. The remote locus and its unique degree-carrying component

In branch (B), still assuming (A) is absent throughout Ω, define R⊂Γ to be the set of points P at which some clopen E⊂F_P disjoint from Δ(P) has local midpoint degree one. Local degree at such a piece is defined by an isolating domain whose closure avoids Δ, and is stable in a neighborhood of P even across Γ. The locus R is nonempty by section 1, and relatively open in Γ: an isolating neighborhood of an odd remote piece continues to isolate a nonempty odd remote piece at every sufficiently close boundary point. It is proper; each of the two global diameter endpoints A0,B0 is excluded since the only midpoint chord there is collapsed. For example with D=|A0−B0|, the identity |A−A0|²+|B−A0|²=2|m−A0|²+2|d|² and the bound by 2D² force d=0 at m=B0. Thus each connected component of R is an open proper parameter interval with a proper closed-arc closure (there are at least two excluded points).

At P∈R there cannot be two disjoint odd clopen remote pieces: their degrees would persist at nearby interior midpoints, and the complement would have odd degree too, giving (A). Consequently any given odd remote piece E has a unique active component C_P, by the finite intersection/quasicomponent argument from the midpoint-degree note applied to its clopen subsets. This component is independent of the chosen odd piece. To verify, partition two odd remote pieces into their intersection and differences. Since disjoint odd remote pieces are impossible, the intersection must be odd. Within either piece the unique active component belongs to every odd clopen subset, and all odd subsets in the intersection give the same component. Every odd remote piece contains C_P, and every clopen remote piece containing C_P is odd (use the partition into intersection and differences again). The component C_P is distinct from B_P.

The C_z graph over Ω∪R is upper semicontinuous: at interior use the previous proof, at P∈R isolate an odd clopen remote neighborhood of C_P arbitrarily closely, with closure away from Δ. Its degree remains odd for all nearby z∈Ω∪R, so the respective active components lie in it. No single-valued selection is inferred.

If z_n∈Ω∪R tends to P∈Γ\R and x_n∈C_(z_n) tends to x, then x∈B_P. Otherwise choose an isolating neighborhood O of a clopen part of F_P containing x and excluding Δ(P), with closure away from Δ and boundary avoiding F_P. For late n the active C_(z_n) intersects O and is wholly inside O by connectedness and absence of fiber points on its boundary. The local degree of O at z_n is one, by the interior or remote active rule. Stability gives degree one at P, contradiction to P∉R.

## 3. Construct a compact active disk with a global real phase lift

Define
  N0 = (union_{z∈Ω∪R} C_z) union (union_{P∈Γ\R} B_P).
It is compact by the closed graph results just proved (a sequence of B_P over Γ\R cannot converge to a point of R because R is relatively open). It maps onto the closed Jordan disk, with every fiber a point or arc, hence contractible. Vietoris–Begle gives H^1(N0;Z)=0. Equivalently the elementary local-lift gluing proof in the midpoint-fiber note applies to this compact connected-fiber surjection.

Use the explicit core map
  u({γ(s),γ(t)}) = exp(2πi(s+t))
on M, which is symmetric in its endpoints and well-defined modulo 1 in both parameters. On Δ(γ(s)) it equals exp(4πis). There is a continuous real lift L:N0→R with exp(i L)=u on N0, either by the preceding local-lift gluing argument or the standard Cech H^1 obstruction to a real argument lift. This lift exists on N0, NOT on all of M. On Γ\R the collapsed chord lies in N0; on R it does not.

## 4. A boundary interval has a nonzero integer defect, with total 2

Fix a base parameter s0 with γ(s0)∈Γ\R, use the interval [s0,s0+1], and set S={s:γ(s)∈Γ\R}, a closed set containing both endpoints. Define the continuous integer-valued function
  n(s)=(4πs-L(Δ(γ(s))))/(2π), s∈S.
Its endpoint values differ by exactly 2 since the collapsed chord at the endpoints is the same. For each complementary interval (a,b), corresponding to a connected component I of R, set k_I=n(b)-n(a)∈Z. Equivalently
  L(Δ(γ(b)))-L(Δ(γ(a)))=4π(b-a)-2π k_I.
Only finitely many k_I are nonzero: uniform continuity of n on compact S makes it equal at endpoints of sufficiently short gaps, and only finitely many disjoint gaps have length bounded below. Extend n continuously to [s0,s0+1] by linear interpolation on each gap. Outside the finitely many gaps with nonzero jumps its values are integers; on each closed interval between these gaps the extension is therefore constant by connectedness. Telescoping yields
  sum_{I component of R} k_I = 2.
In particular some actual open boundary interval I has nonzero defect. The defect is independent of the additive constant of L. N0 is connected by compact connected-fiber surjection, so all its real lifts differ by a single additive 2π integer, making k_I independent of the choice of global lift. The orientation and original parametrization are held fixed; no universal rate for clearance is used.

## 5. A nonzero-defect interval has global endpoint coverage

Choose I=(a,b) with k_I≠0, write J=γ([a,b]), and let H=N0∩p^{-1}(J), compact. It is connected: a separation into two compact clopen pieces would put each connected fiber wholly on one side, giving a separation of the connected base J by their compact disjoint images. In particular H contains the two collapsed chords at γ(a),γ(b), and over the open interval I its fibers are the genuine protected remote C_P.

Claim: EVERY Q∈Γ\J is an endpoint of some actual chord x∈H (possibly at an endpoint midpoint of J).
Suppose not. The entire endpoint projection of H then lies in Γ\{Q}. This punctured Jordan curve has a continuous real parameter t_Q lifting the original circle coordinate, chosen so that t_Q(γ(b))-t_Q(γ(a))=b-a (possible because Q lies outside the entire oriented closed arc J). Then
  L_Q({A,B})=2π(t_Q(A)+t_Q(B))
is a continuous real lift of u on H. The difference L_Q-L|H is a continuous 2πZ-valued function on connected H, hence constant. Evaluating at the two collapsed chords would give
  L(Δ(γ(b)))-L(Δ(γ(a)))=4π(b-a),
contradicting k_I≠0. This proves the claim. No path in H or continuous choice of endpoint witnesses is assumed.

Thus for every Q outside J there is some m∈J with 2m−Q∈Γ, the opposite genuine endpoint of the same midpoint chord. The witness is nondegenerate because Q∉J; its half-length is at least dist(Q,J)>0. The matching midpoint may be at either endpoint of J, where the active fiber B_P may contain centrally symmetric subarcs. It need not lie in the open remote locus. This is a global endpoint-coverage constraint involving ONE actual boundary arc J and ONE actual compact connected family H on the original Γ.

## 6. Quantitative obstruction to concentration of the defect arc

Fix any P∈J, let δ=diam J, and define the reflection defect
  η(P)=max_{Q∈Γ} dist(2P−Q,Γ).
For Q∉J choose its witness from section 5, so dist(2P−Q,Γ)≤2|P−m|≤2δ. For Q∈J, use genuine P itself as comparison to obtain ≤|P−Q|≤δ. Hence η(P)≤2δ for every P∈J. η is continuous (in fact 2-Lipschitz) by the distance inequality and maximum over compact Γ. Under square-freeness η(P)>0 for every P∈Γ: zero would mean reflection maps Γ into itself, hence onto itself by involution, giving global central symmetry, already excluded by the midpoint-fiber note (also impossible for a center on the boundary). Thus η_* = min_{P∈Γ} η(P)>0 on the fixed original curve. Every nonzero-defect arc obeys
  diam J ≥ η_*/2.
This is a nonshrinking physical-size requirement for the essential remote boundary arcs on the fixed curve, independent of the small-scale clearance decay. It is not a uniform bound across all curves and does not force the entire J to have a uniform nondegenerate cutoff.

Further concrete restriction: for every diameter endpoint Q outside J, J must meet the disk of radius D/2 centered at Q, since the opposite endpoint has distance at most D from Q. Both endpoints of a global diameter are outside the OPEN interval I (though possibly at endpoints of J); if both are outside J, its two required intersections are with the two tangent disks of radius D/2. No claim that J must pass through their common midpoint: the two witnesses may use different m.

## 7. Precise remaining gap

The previous three-branch alternative is reduced to two: (A) three odd interior groups, or (B) a nonzero-defect remote boundary interval with global endpoint coverage, positive physical diameter, and total integer defect two over all such intervals. This is stronger than arbitrary disconnectedness or a local symmetric subarc. No inference that endpoint-coverage forces equal lengths or perpendicular chords: witnesses at different Q may have different midpoints and lengths. The central reflection defect bound is only a lower bound on J's diameter. The next task is to exploit this one macroscopic interval and its actual connected midpoint family, together with K05/K06 and genuine winding, to force the missing common-midpoint/equal-radius/quarter-turn match, or contradict branch (A). The full cohomology, local degree, component and lift arguments are paper-level; elementary phase and reflection identities may be formalized. ROOT/C4 OPEN.
