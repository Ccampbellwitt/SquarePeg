# Comparable-scale nested crosscuts from signed action

## 1. Scope

This is a paper-level refinement of PR118–119 and the centered chord formula of PR117, with the optional finite-band alternatives of PR122. We extract many crosscuts at comparable physical excursion sizes from one concentrating angular region. They are nested in one complementary domain and carry the same sign of squared chord imbalance. This is not yet an alternating interior/exterior winding model, nor a theorem forcing a square from the extracted family.

For a fixed canonical side let f be its conformal boundary parametrization and fix pivot t. For 0<u<delta define d(u)=max(|f(t-u)-f(t)|,|f(t+u)-f(t)|), q(u)=|f(t-u)-f(t+u)|, D(u)=|f(t-u)-f(t)|²-|f(t+u)-f(t)|², and L(u) the length of the corresponding physical semicircle crosscut as in PR119. Write E for the actual physical half-disk area corresponding to delta, and B=max_(0<=u<=delta) d(u), with d(0)=0. Both E and B tend uniformly to zero as delta decreases, by closed-collar continuity; both are strictly positive for positive delta. The estimates from PR119 give
 |D|<=2*d*q<=2*d*L,
 integral_0^delta L² du/u <= pi E.
All lengths below may be restricted to finite-length offsets, excluding a null set.

Suppose a concentrating sequence has pivots t_n, localization radii delta_n->0, levels r_n->1 and signed near-conjugate integral of absolute magnitude >=c>0, extracted as in PR117. From PR119 the absolute contribution outside L(u)<epsilon_n*d(u) tends to zero for suitable epsilon_n->0, for example epsilon_n=sqrt(sup_t E(t,delta_n)). After passing to a subsequence choose the sign sigma in {+1,-1} of the near integral consistently. On the measurable set S_n of narrow offsets with sigma*D(u)>0, the nonnegative signed near mass is >=c/2 for all large n, because the opposite-sign part cannot increase the integral in direction sigma. The following calculation works for ANY measurable subset S of such narrow offsets with positive normalized mass
 C <= (1/(2*pi))*integral_S Q_r(u)*|D(u)| du,
where Q_r is the conjugate Poisson kernel, 0<Q_r(u)<=2/u.

## 2. Quantitative logarithmic occupancy in one physical radius band

Introduce the finite nonnegative measure dnu(u)=Q_r(u) du/2 on (0,delta). Its density is at most 1/u, and for each fixed r<1 its total mass is finite by the explicit kernel integral of PR117. Then
 C <= (2/pi)*integral_S d(u)*L(u) dnu(u)
   <= (2/pi)*sqrt[(integral_S d² dnu)*(integral_S L² dnu)]
   <= (2/sqrt(pi))*sqrt[E*integral_S d² dnu].
Hence
 integral_S d² dnu >= pi*C²/(4*E).                            (1)

Partition physical excursion sizes into dyadic bands
 S_j={u in S : B*2^(-j-1)<d(u)<=B*2^(-j)}, j>=0.
Every positive d(u)<=B belongs to exactly one band, and all d(u)>0 by injectivity. Write m_j=nu(S_j). Equation (1) gives
 pi*C²/(4*E) <= sum_j (B*2^(-j))²*m_j
                 <= (4/3)*B²*sup_j m_j.
Therefore
 sup_j m_j >= 3*pi*C²/(16*E*B²).                             (2)
In particular some band has mass at least 3*pi*C²/(32*E*B²) (take a value above half the supremum lower bound; no maximizer required). Unlike the angular span estimate of PR118, this mass is all at comparable PHYSICAL excursion sizes. In a concentrating sequence E_n B_n²->0 with C fixed, so this band mass diverges.

Every original angular dyadic interval (delta*2^(-k-1),delta*2^(-k)) has nu mass at most log 2. Its endpoints are nu-null. Consequently the selected physical band intersects at least m_j/log 2 such intervals in positive nu measure, with the obvious meaning if infinitely many intervals are occupied. We can choose one offset from each of arbitrarily many distinct occupied angular blocks. For any fixed finite requested number N, this is possible for all sufficiently large n. More quantitatively, one can select at least floor(3*pi*C²/(32*E*B²*log 2)) distinct blocks, when this number is positive. Every selected offset has the same imbalance sign and the uniform narrowness ratio <=epsilon_n.

Put R=B*2^(-j) for the chosen physical band. Then R/2<d(u)<=R and L(u)<=epsilon_n R for every selected offset. Ordering the offsets gives a strictly nested family of caps in the chosen complementary domain, because the upper half disks in the Cayley chart are strictly nested and their images under F are injective. Their crosscuts are pairwise disjoint; their corresponding boundary intervals all contain the same pivot t. This gives arbitrary multiplicity of comparable-scale nested near-returns within one shrinking localization region, not merely a single near-return selected from each n.

The actual physical band R_n may shrink much faster than the overall localization bound B_n, and its selected cap diameters need not be comparable to R_n: d measures the pivot-to-endpoint excursion, not the entire cap diameter. Its cap closure still shrinks uniformly on the original scale. The result does not claim a lower bound on each individual imbalance or signed mass, or that each selected offset corresponds to a full winding turn.

## 3. Clustered necks at a common physical separation

For any finite selection of M distinct blocks within the chosen band, choose one offset each and at each offset one farther endpoint a(u) satisfying |a(u)-p|=d(u), where p=f(t). Its location lies in the annulus R/2<|a-p|<=R. Cover the disk B(p,R) by at most (ceil(4/eta)+2)^2 squares of side eta*R/2 for any 0<eta<=1. Each square has diameter at most eta R. By the finite pigeonhole principle at least ceil(M/(ceil(4/eta)+2)^2) selected farther endpoints lie in one square. Choose a reference endpoint a_* from that square. Every point of any crosscut in this subfamily is within eta R+epsilon_n R of a_* by the arclength bound. All the caps still contain the pivot in their boundary and are nested; all the corresponding crosscut endpoints are confined to this small neck cluster. The pivot stays at distance >R/2 from a_*.

Taking a sequence of finite selections M_n->infinity supplied by Section 2, choose eta_n=M_n^(-1/4) (for M_n>=1). The number of covering squares is O(M_n^(1/2)), so the clustered subfamily size tends to infinity, while eta_n+epsilon_n->0. Thus in each concentrating region there are increasingly many disjoint nested crosscuts whose lengths are o(R_n), whose union lies in a disk of radius o(R_n) around one neck, and whose common pivot is at distance comparable to R_n from that neck. Each selected neck comes from a distinct angular dyadic interval, and all selected imbalances have the same sign.

For each finite family choose an interior point x sufficiently close to p inside the smallest cap (distance <R/8, for instance). It is in all the larger caps. Every path in the chosen complementary domain from x to outside the largest cap must cross each selected crosscut, in nested order at its first exits from the corresponding caps. This statement concerns ordered crossings, not a sum of lower bounds on travel lengths: the necks may cluster, so their crossing locations need not be separated. After rescaling by R_n, the pivot and clustered neck remain distinct, but no separation of consecutive crosscuts is guaranteed. A family of many short crosscuts near one neck can simply reflect compression of angular parametrization. Thus multiplicity by itself cannot be equated with many turns of a spiral.

## 4. Optional refinement by the finite-band dichotomy

If using PR122's paper-level finite-scale estimate, remove from S_n the offsets whose contribution is controlled by its energy bounds. The surviving mass is supported on the union of (A) blocks of degenerating finite-scale welding weight, or (B) balanced blocks with an opposite crosscut also narrow relative to d, and a connecting boundary arc of diameter at least (1-o(1))*d/2. These are measurable sets in u at each fixed pivot (the selected opposite crosscut for each countably many block is fixed). On a subsequence at least one of these alternatives contributes a fixed positive absolute same-sign mass, after reducing C. Apply Sections 2–3 to that subset S instead. In alternative A the entire extracted comparable-scale family lies in degenerate blocks; in alternative B each selected block has its own opposite narrow crosscut and a substantial connector excursion, with no assumed alignment of the two necks.

This does not prove that alternative B must occur, or that its opposite crosscuts have alternating endpoints in any particular order. Nor does it allow repeated extraction inside the connector arcs without establishing that they themselves carry action concentration. The two sides of PR111 may supply separate comparable-scale families near the same physical point; their physical scales and their neck clusters need not match. The necessary properties above do not imply any particular affine or nonlinear winding law of the earlier coil results.

## 5. A local sufficient criterion and next step

As a contrapositive quantitative criterion, suppose in an angular neighborhood on one side every set of narrow offsets with d in a dyadic physical band has uniformly bounded logarithmic occupancy (integral du/u), with a fixed bound M across pivots, sufficiently small delta and all bands. It suffices to use the narrowness threshold epsilon(delta)=sqrt(sup_t E(t,delta)), which tends to zero. The estimate of Section 2, with C replaced by the normalized absolute near mass, gives a uniform bound 2/sqrt(pi)*sqrt[(4/3)*E*B²*M] on the narrow contribution. The non-narrow contribution tends uniformly to zero by PR119. Thus the centered conjugate Poisson near tail is uniformly small, and the continuous far-term argument of PR117 gives local action-goodness. This also works if the occupancy bound depends on delta but E_sup(delta)*B_sup(delta)^2*M(delta)->0. Under the mixed-side criterion PR110 such control at every physical boundary point on some side yields Liouville regularity and hence a square by Asano–Ike. This hypothesis is not asserted to hold for every Jordan curve or to be a new known curve class.

The next meaningful question is whether the physical region between the common pivot and clustered neck necessarily supports substantial angular winding or another exact-square mechanism once one also uses nonvanishing signed action and the opposite-side energy. The result above supplies multiplicity and physical scale comparability but does not establish winding, an absolute square-size bound, or interlocking two-sided configurations. The general Square Peg Conjecture remains unresolved.

Lean declarations in ArcDistortion.lean formalize the scalar occupancy rearrangement, block-count estimate, radius comparability, and clustering triangle inequality. The integral estimates, countable band decomposition, planar covering, cap nesting, and deductions from previous paper-level results require independent review; they are not full Lean proofs. No priority claim is made.
