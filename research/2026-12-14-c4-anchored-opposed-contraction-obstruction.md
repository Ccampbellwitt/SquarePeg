# C4-G — Opposed contracting rotations forbid an all-interior anchored fiber

2026-12-14. PAPER LEVEL topology, with a separately formalized finite argument-cocycle obstruction. Main C4 priority; R4 remains separate. This is a direct use of the square completion algebra and the actual exchange separator to strengthen the interior-missing ladder. No assumptions about local flatness, differentiability, finite intersections, or a continuous selection of chords. It forces protected actual interior-missing triples at every boundary anchor in the surviving no-exact-triple exchange branch, and rules out an all-interior anchored sweep at a mismatched collapse. It does not yet match the two essential banks or prove the critical-scale cap.

## 1. A boundary anchor cannot have all its square completions in the closed interior

This assertion holds on EVERY Jordan curve, independently of square-freeness and the earlier degree construction.

Let Gamma be the Jordan boundary, Omega its bounded interior, and fix P in Gamma. For a genuine chord (P,Y), its two perpendicular square completions are the contracting similarities
    S_+(Y)=P+(1+i)(Y-P)/2,
    S_-(Y)=P+(1-i)(Y-P)/2.
Both have scale 1/sqrt(2), rotations respectively +pi/4 and -pi/4, and common fixed point P.

Suppose both completions lie in cl Omega for EVERY Y in Gamma. Then S_+(Gamma) and S_-(Gamma) are contained in cl Omega, and consequently each S_±(Omega) is contained in Omega. To justify the latter, the open unbounded exterior of Gamma is connected, unbounded, and disjoint from S_±(Gamma). It therefore lies in the unbounded complementary component of the image Jordan boundary. The bounded complementary component S_±(Omega) is disjoint from that exterior, hence contained in cl Omega. Since S_±(Omega) is open and int(cl Omega)=Omega by the Jordan separation theorem, it lies in Omega.

As Omega is simply connected and P is not in Omega, there is a continuous real argument a:Omega->R, in turns, of (z-P)/|z-P|. For each of the two similarities, the continuous function
    a(S_+(z))-a(z)-1/8
or
    a(S_-(z))-a(z)+1/8
takes integer values on the connected Omega. Hence each is one constant integer, say m and n respectively. All the successive iterates stay in Omega. But
    S_+^4(z)=P-(z-P)/4=S_-^4(z).
Summing the four positive increments and the four negative increments along their respective iterations must give the same real change of a. This would imply
    4(1/8+m)=4(-1/8+n),
    4(n-m)=1,
impossible for integers m,n. Contradiction.

Therefore for EVERY genuine boundary anchor P there exists a genuine Y!=P for which at least one perpendicular completion is strictly EXTERIOR to cl Omega. This is stronger than merely ruling out all strictly interior completions: equality with Gamma is allowed in the contradicted assumption. The proof exploits simple connectivity on the actual Omega, not a local arrangement of finitely many points.

A uniform fixed-curve version follows. Let f be signed distance (positive inside), define
    E(P)=max_{Y in Gamma} max(-f(S_+(Y)),-f(S_-(Y))).
This is continuous on compact Gamma by uniform continuity on Gamma² and the maximum inequality, and E(P)>0 everywhere by the preceding argument. Thus epsilon=min_Gamma E(P)>0. At every P there is a chord with a strictly exterior completion at distance >=epsilon from Gamma. Its length is >=sqrt(2)epsilon, since each completion is at distance |P-Y|/sqrt(2) from the genuine P. No uniform epsilon across different curves is asserted.

## 2. Apply the actual both-interior exchange separator

In the surviving no-exact-triple minimum-exchange branch of critical-exchange-odd-lens-barrier.md, the compact connected genuine ordered invariant separator K_ex avoids the diagonal and has both perpendicular completions strictly interior throughout. The earlier proof shows it separates the ordered diagonal ends; every vertical anchor fiber of the genuine ordered cylinder therefore meets K_ex (the fiber itself is a path between the two ends in the closed cylinder). Write delta>0 for the minimum of both completion clearances on K_ex.

For every P in Gamma there is consequently an anchored chord (P,Y_in) with both completions at least delta inside, and, by section 1, another anchored chord (P,Y_out) with at least one completion at least epsilon outside. Both chord lengths are >=sqrt(2) min(delta,epsilon). Let u_in,u_out be their forward offsets in (0,1), distinct since their signs differ. Uniform continuity of the genuine parametrization gives one eta>0 such that ALL these possible protected witnesses have offsets in [eta,1-eta]. In the fixed anchor fiber interpolate the real offset between u_in and u_out, keeping P genuine and fixed. This never approaches the ordered diagonal ends. The minimum of the two signed completion distances changes from positive to negative. Therefore an intermediate chord (P,Y_*) has minimum zero. Since the chord is genuine and noncollapsed, square-freeness implies exactly one completion is genuine, and the other strictly interior.

Every chord on that interpolation has length at least
    lambda=min_{s in R/Z, eta<=t<=1-eta}|gamma(s+t)-gamma(s)|>0.
The actual triple thus has missing-vertex clearance at least the fixed-curve mu_Gamma(lambda/sqrt(2))>0. As established in interior-triple-ladder-from-homothetic-bridge.md, every interior-missing exact triple has diagonal <=D_int<D (D=diam Gamma), because the ray from its genuine completion through its missing interior completion must extend to a genuine point beyond it. Thus the compact set of protected actual interior-missing exact triples with
    lambda<=|AB|<=D_int, dist(Q,Gamma)>=mu_Gamma(lambda/sqrt(2))
projects onto ALL Gamma through its first diagonal endpoint. This is global protected incidence at every original boundary anchor, rather than a ladder that might occur only at one collapse point. The constant lambda is not the original essential minimum and no inequality D_int<M_* is asserted.

A local connected version is immediate without selection. At any fixed P choose the two witnessing offsets u_in,u_out. Their signs persist for nearby anchors by continuity. On any sufficiently small compact connected boundary arc around P, keep those same offsets as the two endpoint values and interpolate between them. The scalar zero relation has odd mod-two index in every anchor fiber. The usual clopen localized degree extraction provides one compact connected actual interior-missing exact-triple family projecting onto that whole small boundary arc. By choosing the arc sufficiently small its noncollapse cutoff and interior missing clearance remain positive. The same physical diagonal cap D_int applies. Compactness gives finitely many such local banks covering Gamma, but neither common intersections of adjacent banks nor one globally connected bank is inferred.

If the selected central both-interior phase is used, the intermediate zero may also be forced at |h|=pi/4: the K_ex witness is in |h|<pi/4, and the exterior witness has |h|>pi/4. Use pi/4-|h| in place of the minimum. The resulting ordered triple has exactly one genuine completion and one interior completion, on one of the two actual central exit levels. Connected local transport then retains that same signed level. This uses the global completion phase of the existing square-free contradiction, not a pointwise chosen angular branch.

## 3. Consequence for the prior two-bank matching attempt

Return to the two-coincidence homothetic bridge B_j from interior-triple-ladder-from-homothetic-bridge.md. If both original triples collapse at the marked ends, but the original ordered diagonal phase has the SAME forward-offset end at both (as in the no-exact-triple separator branch), a single interpolation to one fixed ordered original diagonal cannot shrink with the same offset branch at both marks.

Use a two-stage genuine interpolation: first keep H fixed and change the other endpoint's forward offset linearly from u=tau(H,X) to v=tau(A0,B0); then move the first endpoint along a continuous boundary-phase interpolation from H to A0 keeping the offset v fixed. For every positive configuration these are genuine noncollapsed chord paths. At a matching original-collapse mark the first stage shrinks uniformly and the second stage has lengths tending to zero uniformly by uniform continuity in the small circular offset (its centers need not stay at one point). At a mismatched original-collapse mark, H->P and u,v approach opposite ends. The first stage converges to the entire fixed-anchor fiber at P, away from its endpoints. It CANNOT stay in the closed both-interior sector, by section 1. And it contains a strictly both-interior chord by the actual separator. Choose the corresponding two interior offsets from section 2. For all sufficiently late marked configurations, the first stage contains these two offsets, at anchors H_j close to P, with opposite strict residual signs. It therefore contains a protected genuine interior-missing exact triple between them, with uniform positive length and missing clearance. The same conclusion holds on a sufficiently small connected piece of the bridge for which the anchor and offset-range conditions persist, by the local degree argument.

This eliminates the possible claim that the entire mismatched anchoring sweep can escape through all-interior collapse. It gives real noncollapsed ordered triple candidates at the very collapse anchor and fixed-scale transition witnesses along nearby sweeps. However, the odd connected exit component over the ENTIRE B_j may select zeros near the endpoints rather than the protected subinterval at the mismatched mark. A local protected zero is not automatically on the same global component as the other collapsing bank. This remaining compatibility must be proved, not inferred from the existence of a protected anchor witness. Nor is a single interpolation to a fixed original ordering available with matching diagonal branches at both marks in the one-sided original-diagonal case.

## 4. Exact next obligation

The opposed-contraction argument excludes all-inside anchored fibers outright and, in the existing separator branch, forces protected genuine interior-missing triples incident to EVERY original boundary point. This supplies a concrete protected anchor-matching locus independent of the old nesting/winding localization. To close C4, show that the actual global exit banks necessarily share an ordered triple on this locus with opposite relative branch attachments, or transport the protected local degree to both collapsing ends while preserving a diagonal cap below M or M_*. Coverage by local banks and a fixed cap below D alone do not imply this. The mixed/exact attachment alternatives, and branches without the both-interior separator, remain open. No full square or essential strict triple descent is claimed. The Jordan inclusion, argument lift existence, and compact degree extraction remain paper-level. The finite incompatible-argument cocycle is formalized separately, with no claim of formalization of the full topology.
