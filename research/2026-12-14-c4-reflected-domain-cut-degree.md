# C4-G: Reflected-domain cut degree and an exact geometric remote locus

2026-12-14. ROOT/C4 OPEN. Builds on the actual midpoint local degree and remote boundary monodromy. Independent of the unverified anchored collar deformation or analytic winding extraction. All topology remains paper-level. Preserve C4-A/B/C/G.

## 1. Integer degree of the cut chord triangle

Let Γ=γ(R/Z) be positively oriented, Ω its bounded Jordan interior, and M the unordered chord Möbius band. Fix a genuine cut point Q=γ(q). In the plane of lifted parameters take the closed triangle
  T_q={(s,t): q<=s<=t<=q+1}.
Its interior maps homeomorphically to the unordered distinct chords avoiding Q; its diagonal edge maps to the collapsed chords, and its other two edges are the two copies of the cut chords incident with Q. Use the usual ds∧dt orientation. The continuous map
  P_q(s,t)=(γ(s)+γ(t))/2
on this triangle has boundary avoiding z whenever z∉Γ and 2z−Q∉Γ. Its positive boundary runs from (q,q) to (q+1,q+1), then (q,q+1), then (q,q). Thus the first edge traces Γ once positively and the other two each trace (Q+Γ)/2 once negatively. By the integer degree/winding formula for a continuous map of an oriented disk,
  deg(P_q,int T_q,z) = 1_Ω(z) − 2·1_Ω(2z−Q).              (1)
This is exact for the original continuous curve; no genericity, derivative, or finite fiber cardinality assumed. All preimages of such z are in the open triangle. The formula applies in the exterior as well.

## 2. Compare two cuts and recover a mod-two local-degree test

Let Q=γ(q), Q'=γ(q') be distinct, both avoiding the endpoint projection of the genuine midpoint fiber F_z at z∉Γ. Equivalently 2z−Q and 2z−Q' are off Γ. Use one forward parameter interval (q,q') modulo one, and let E⊂F_z consist of the chords with exactly one endpoint in that open interval. The cuts miss the compact fiber, so E is clopen. In fact the whole fiber can be partitioned into finitely many clopen subsets by the two endpoint intervals.

The orientation charts from T_q and T_q' agree on the chords with zero or two endpoints in that interval, and reverse on E: moving the cut past one endpoint exchanges the sorted coordinates (and adds an integer to one of them), whereas moving past both adds integers to both without exchanging them. These charts apply on neighborhoods of the respective clopen pieces of the fiber; choose disjoint compact isolating neighborhoods within those open charts. Write D_q(E) for the integer local degree of the piece in the T_q orientation (sums over its components not required). Additivity, excision and change of orientation give
  deg(P_q',z)−deg(P_q,z) = −2 D_q(E).
Combining with (1) gives
  D_q(E) = 1_Ω(2z−Q') − 1_Ω(2z−Q).
In particular the intrinsic mod-two local degree satisfies
  ε_z(E) = 1_Ω(2z−Q') XOR 1_Ω(2z−Q).                  (2)
The sign in the integer formula follows from the stated chart orientations. Mod-two reduction is independent of them. This computes a local degree of the genuine midpoint fiber from two geometric sign tests.

## 3. Three odd groups follow from four alternating reflection signs

Take 2k distinct cyclically ordered cuts Q_1,...,Q_(2k) on Γ, all avoiding the endpoint projection of F_z, with 1_Ω(2z−Q_i) alternating between 0 and 1. The successive open cyclic intervals J_i between cuts partition all endpoints of F_z. Partition the fiber into finitely many clopen cells according to the unordered pair of endpoint intervals (including a cell with both endpoints in one interval). For each i, the union of cells with exactly one endpoint interval equal to J_i has odd mod-two degree, by (2) for its two cuts. Hence at least one odd cell is incident to each interval. An odd cell with distinct interval indices is incident to two indices; cells with both endpoints in one interval do not contribute to this count. Thus at least k distinct odd cells with distinct interval indices occur. If z∈Ω, the total fiber degree is odd, so the number of all odd cells is odd. For k>=2 there are at least three odd cells. If more than three, merge all but two odd cells, together with the even cells, to form the third clopen odd group. This gives branch (A) of the previous midpoint-degree dichotomy. For z outside Γ and Ω the total is even instead; four alternating cuts force at least two odd cells.

For a boundary midpoint P∈Γ, if four such cuts have alternating strict signs, the same inequalities persist for z in a neighborhood of P by continuity of the reflected points and openness of Ω/exterior. Choose nearby interior z to get branch (A). No degree on the full boundary midpoint fiber is needed for this application.

Consequently, in the surviving branch with no three odd interior groups anywhere, there are NO four cyclically alternating strict reflection signs at any z∈Ωbar. This is a directly checkable geometric restriction on the reflected boundaries of the original curve. It does not count tangential contacts or assert that the intersection set consists of only two points.

## 4. The active component separates the two signs

Assume the branch with no three odd interior groups. For each z∈Ω, let C_z be the unique active component previously established. If Q,Q' avoid the endpoint projection of F_z, the clopen toggle set E in section 2 has ε_z(E)=1 iff it contains C_z. Thus for ANY one chord x∈C_z,
  1_Ω(2z−Q') XOR 1_Ω(2z−Q)
   = 1_{exactly one endpoint of x in (Q,Q')}.           (3)
The right side is also the indicator that Q,Q' occupy different complementary parameter intervals between the endpoints of x. This formula is independent of which chord of C_z is chosen. It follows because E is clopen and C_z connected. Chords in inactive components may still intersect the reflected boundary, but cannot create additional alternating strict signs.

A boundary limit version: let z_n∈Ω tend to P∈Γ and x_n∈C_(z_n) tend to x. For Q,Q' whose reflected points about P are off Γ, all sufficiently large n preserve the strict signs, and the cuts miss the corresponding full fibers. If x is nondegenerate, neither cut meets its endpoints, and the indicator on the right of (3) is locally constant under this convergence. If x is collapsed at P, cuts cannot equal P (they would be reflection contacts); both endpoints eventually belong to the same interval, so the right side is zero. Hence (3) extends in this sense to every boundary limit of active chords. This argument needs no continuous selection of x_n.

## 5. Identify the remote locus by the actual open midpoint hull

In the surviving branch, let R, C_P and B_P be as in remote-boundary-monodromy.md: R is the open set of boundary points with a remote odd component; C_P is that unique component for P∈R; B_P is the diagonal-containing component. Define the open midpoint hull of the interior
  U=(Ω+Ω)/2={ (x+y)/2 : x,y∈Ω }.
It is open, and contains Ω. We claim the exact equality
  R = Γ∩U.                                             (4)
This is a consequence of the prior active component theory and the cut degree, not a general claim for arbitrary curves with three odd groups.

First take P∈R. Choose interior z_n→P and x_n∈C_(z_n), and pass to a limit x∈C_P by upper semicontinuity of the active graph. It is nondegenerate. The full direction preimage of C_P under the antipodal quotient consists of two disjoint compact arcs or singletons exchanged by negation: this is the free quotient of an interval-like direction set and a connected component of its quotient, as proved in the midpoint-fiber topology. Its two endpoint images on Γ are two distinct connected components of Γ∩(2P−Γ); they are proper compact arcs or points. Both complementary open parameter intervals between these two arcs contain a point Q with 2P−Q∉Γ. Otherwise the corresponding closed gap would be contained in the intersection and join the distinct components. Pick Q,Q' in the two respective gaps. They separate the endpoints of any chord in C_P. By the boundary limit of (3), exactly one reflected point is inside Ω. In particular (2P−Γ) intersects Ω. As a point on the reflected boundary is approached by points of its reflected interior, openness of Ω implies Ω∩(2P−Ω) is nonempty. This is exactly P∈U.

Now take P∈Γ\R. The same interior sequence has a limit x∈B_P by the remote monodromy proof. If x is nondegenerate, its endpoints belong to the genuine centrally symmetric compact proper arc whose direction preimage is B_P; if collapsed, it is Δ(P). Every Q with 2P−Q∉Γ lies outside this entire arc (or outside {P}). All such cuts Q,Q' thus lie on the same complementary parameter interval of the arc and cannot separate the endpoints of x. The boundary limit of (3) says all strict reflection signs are the same. There is at least one such cut, since equality Γ=2P−Γ would give global central symmetry, impossible under square-freeness.

We justify that this common sign is exterior, and that the two open domains are disjoint. If all noncontact reflected boundary points lay inside Ω, then Γ'=2P−Γ⊂Ωbar. The unbounded component of C\Ωbar is disjoint from Γ' and lies in its unbounded complementary component, so Ω'=2P−Ω⊂Ωbar. Openness implies Ω'⊂Ω. Both bounded Jordan interiors have equal area by reflection. A proper containment of regular open domains here would leave some nonempty open difference: if Ω⊂closure Ω' then Ω⊂int closure Ω'=Ω', otherwise there is an open subset of Ω outside closure Ω'. Thus equal areas give Ω'=Ω and Γ'=Γ, impossible. So every noncontact reflected boundary point is exterior, and Γ' misses Ω. Connected Ω must lie in one complementary component of Γ'. If it lies in Ω', equal area and regular openness again imply equality, impossible. Therefore Ω∩Ω'=∅, and P∉U. This proves (4). No zero-area assumption on Γ, rectifiability, or differentiability is needed.

## 6. Consequences for the endpoint-order branch and its remaining gap

The nonzero-defect interval J of the prior note is now a closed boundary arc whose open part lies in the open midpoint hull U and whose endpoints lie outside U. At either endpoint P, the open Jordan interior and its central reflection are disjoint. This is true also when its diagonal-containing component is a nontrivial symmetric arc. Any same-side collapsing triples forced by k_I=h_a−h_b therefore approach a center of disjoint reflected interiors. The genuine chord midpoint along the open interval nevertheless lies in the midpoint hull and has a remote odd family.

The exact identity (4) turns the abstract remote locus into a geometric subset of Γ determined by the interior alone. It excludes remote odd components at all boundary points where reflected interiors are disjoint, and excludes the absence of a remote odd component where reflected interiors overlap, in the unique-active branch. Four alternating strict reflection signs anywhere in the closed Jordan disk instead force the three-odd-interior-groups branch. Neither is a contradiction to square-freeness: midpoint hulls of general Jordan domains can have complicated boundaries, and no equality of radii or perpendicular matching is established. The next target is to combine the disjoint-reflection endpoint geometry with same-side collapsing returns, or exploit reflected-domain overlap as the center varies to force a four-direction match. Do not infer regularity, local convexity, or a derivative of reflected-domain intersection area from (4). In particular formal first-variation formulas for smooth domains cannot be applied to a hypothetical nonrectifiable Jordan curve without further proof. The full degree/geometry is paper-level; scalar parity identities have Lean support. ROOT/C4 OPEN.
