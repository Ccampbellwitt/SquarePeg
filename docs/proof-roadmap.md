# Living proof roadmap — Square Peg conjecture (December 30, 2026)
**The unrestricted conjecture remains open.** The current task is to put the fourth vertex on the same Jordan curve while the side is still positive.

## Current proof route

| Step | Status | What the result gives |
|---|---|---|
| [1. Winding on ordered pairs](https://arxiv.org/pdf/2301.01340) | Published input, Lemma 1 | Under square exclusion, the phase winds an odd number of times. Lean uses nonliftability as a hypothesis. |
| [2. Choose a single region](../SquarePeg/QuadrantComponent.lean) | Lean | One connected region with both predicted corners inside carries nonzero winding. |
| [3. Transfer at positive size](../SquarePeg/ProtectedTransfers.lean) | Lean | The selected motions share a positive separation bound. Balanced positions connect by a bounded number of one-mark moves at each fixed size threshold. |
| [4. Control transfers across scales](protected-transfers.md) | Paper proof | A chosen route has two ends, each converging to one point. The side may tend to zero there. |
| [5. Keep three exact contacts](protected-transfers.md) | Paper proof | Each choice of the third corner gives a connected family in the closure of that same region. The two base marks together cover all but at most two parameters. |
| 6. Force the missing contact | **Open** | Obtain both predicted corners on the boundary at the same configuration with positive side length. This would settle the general case. |

**Proved special case.** [Three supporting right angles](../SquarePeg/ThreeSupports.lean) suffice, by the [two-arc bound](../SquarePeg/ThreeMarks.lean) and [quadrant exclusion](../SquarePeg/RightAngleSupport.lean) using the winding input. This includes any Jordan curve contained in a nonobtuse triangle and passing through all three vertices. This branch uses steps 1–3 directly.

**Two supports with a graph at each.** [The cap argument](graph-cap.md) proves on paper that two supporting right angles suffice if one arm at each is a graph of Lipschitz constant less than $\sqrt2-1$ along a direction in its angle. The other arms may fold. A second version requires no graph when two distinct lines through an interior point each meet the curve only at their two ends and the perpendiculars there support the curve. The [compact bound](../SquarePeg/GraphCone.lean), [inverse displacement](../SquarePeg/GraphInverseStep.lean), [contact geometry](../SquarePeg/GraphContact.lean) and [cap contradictions](../SquarePeg/GraphCap.lean) are Lean results under their stated inputs. Balanced localization, the planar area calculation and the Jordan-domain inclusions are on paper.

**Finite anchored arcs.** [One balanced crossing realizes every interior rank](../SquarePeg/AnchorBands.lean). This fixes a partner interval relative to the marked endpoint and gives a graph-free square criterion under support inequalities, given the winding input. [Section 8](graph-cap.md) gives the finite route, a version allowing different partner intervals, and a six-sided polygon showing why one fixed support normal per anchor cannot be a universal requirement.

**What a fourth contact means.** The [exchange rectangles](../research/2026-12-15-c4-lifted-side-turns.md) can have unequal adjacent sides. The [joined motions](joined-motions.md) keep four distinct boundary points, yet the diagonal midpoints can differ. For the two exact three-contact families a common pair of distinct base marks would suffice, but a shared single mark is insufficient. The cap proof uses a different four-point configuration.

**Obtuse triangle case.** [The opposite arc theorem](../SquarePeg/OppositeStrip.lean) extends the triangle application beyond nonobtuse triangles. With altitude $h$ from the obtuse vertex and larger base projection $L$, the opposite arc may fold freely within distance $h^2/(h+L)$ of the base. The implication is verified in Lean in coordinates with the external winding input. The [pair-dependent separation test](../SquarePeg/AnchorBands.lean) permits a different separating line for each placement.

**The fixed apex.** [Exact examples and the return argument](apex-transfer.md) show that a full positive-size transfer, even in both orders, can occur with winding one and no square using the apex. In a hypothetical counterexample [one partner order](../SquarePeg/PartnerCoverage.lean) must serve the entire upper arc. [Successive contacts](../SquarePeg/SuccessiveContacts.lean) and [the tilted maximum](../SquarePeg/ReturnSlope.lean) rule this out in two larger classes. The formal square implication uses the embedding, defining function, supporting corners, winding and explicit bounds. The old uniform strip is the zero-return case. At two acute corners the local argument on paper permits both arms to fold if one has a limiting secant direction and the other fails to converge to that direction at each end.

**One prescribed mark and three contacts.** [The signed degree argument](acute-triples.md) gives an ordered family for each of the two arcs between acute supports, with an interior missing corner. One compact connected part straddles the apex and includes an axis-aligned square with three contacts. The [local and equal-height calculations](../SquarePeg/AcuteReturns.lean) are checked in Lean. Degree, continuation and the local corner charts remain on paper.

**Shared direction.** [A chain on each arm](corner-chains.md) under square exclusion forces a displacement of at least the squared step divided by depth at arbitrarily small scales. Two acute ends with sufficiently small transverse variation give a square even for folded arms with a common limiting direction. [CuspChain](../SquarePeg/CuspChain.lean) verifies the record argument and the displacement contradiction. Selection of chains and the geometric application are on paper.

**Turning at every scale.** [The annular test](arms-at-small-scales.md) compares the two arms over comparable radii. A fixed positive separation with vanishing angular variation in those intervals suffices at both acute ends even when the limiting directions do not exist. [AnnularWindow](../SquarePeg/AnnularWindow.lean) checks the sharp radial window and angular bound given the relevant coordinate inequalities.

**No supporting corners.** [The global selection and two-ray test](arms-at-small-scales.md) separate the two cyclic orders on a full leg crossing. The total degree in each order vanishes before separating the missing signs. Odd winding then gives both signs in the same order. Choosing the appropriate sign puts an acute middle mark at one end of a global crossing. At each sufficiently small qualifying scale there, short acute triangles on a single arm involve every outer mark in the specified interval. [LegOrder](../SquarePeg/LegOrder.lean), [RayTriangle](../SquarePeg/RayTriangle.lean) and [ArmShortcuts](../SquarePeg/ArmShortcuts.lean) check the algebra, geometric signs and descent. Degree and planar separation are on paper. [The crossing endpoints](crossing-ends.md) show that two chosen parameters including that point control one end of every opposite-sign crossing in the same order. Four suffice for all orders. The endpoint restriction requires no angular approximation.

**Repeated sharp bends on one arm.** The [two-disk argument](bend-barrier.md) rules out this alternative at every sufficiently small qualifying two-ray scale of the selected global end. Two nearest points would make one integer winding take consecutive values on a connected set. The argument also permits radial folds in separated turning bands at all small scales. A [local cap argument](landing-cap.md) handles a shared limiting direction with one sufficiently small-slope graph. None of these three tests requires a supporting corner. [BendBarrier](../SquarePeg/BendBarrier.lean) checks the disk inequality and the connectedness and maximum contradictions. The winding and area comparisons are paper arguments.

**[Opposite signs and the same scale](positive-pairing.md).** [Two chosen parameters](two-landings.md) improve the earlier four-parameter bound for the opposite global crossings. Separately, [matching at one point](matched-ends.md) gives both signs with the same cyclic order and the same three integer winding labels at equal prescribed small lengths or equal short parameter gaps, separately. At a common gap the complementary contact lies strictly between the two bases, and this strict order can be kept on a connected family over each compact band. [The interval argument](odd-interval.md) chooses a point of matching at which the ordered two-ray test eventually fails. This choice need not identify a prescribed global crossing.

**What the fourth contact now gives.** The [moving third vertex](matched-ends.md#7-four-distinct-genuine-contacts-at-every-small-prescribed-size) gives a connected passage at fixed positive side and four boundary contacts for a parallelogram. Its diagonals have lengths $\sqrt2$ times the respective adjacent sides. All six distances are at least $(\sqrt2-1)L$ for prescribed first side $L$. The parallelogram may be collinear. A second version retains three exact square vertices and a distinct fourth mark on a circle through the missing target. Equal side lengths on the same parallelogram or hitting the precise target on that circle still needs proof. [PairedSigns](../SquarePeg/PairedSigns.lean) checks the geometry and intermediate value implications. The degree construction is on paper.

**Both inequalities in one family.** [The Euclidean error calculation](connected-contacts.md) and [ContactTurn](../SquarePeg/ContactTurn.lean) give a connected set at fixed positive $|YZ|$ containing both strict inequalities at placements obeying the two diagonal identities. All six distances have a positive lower bound. The family uses a single order. Between the two ends it satisfies $|XZ|^2\le 2|YZ|^2$. At the equal-sided witness this inequality is strict under square exclusion. Lean also proves the existence of one connected set on which the two errors have no continuous real argument. Inside it there are connected passages on both sides of the diagonal law. Their endpoints can differ. These theorems start from a continuous injection of the circle. They use the existing gap index and level crossing, independently of the preceding triangle selection. The localization to a single point over arbitrarily small positive size bands is a paper argument.

**Simultaneous diagonal equations.** [Opposite boundary arcs](opposite-arcs.md) and [ArcBalance](../SquarePeg/ArcBalance.lean) give a second connected family at the same positive base length under square exclusion. It has a uniform lower bound on all six distances. It contains both exact triangle roles for one rotation and a placement where the actual diagonals are equal and perpendicular. Moving the two contacts can separate their diagonal midpoints. Lean checks the simultaneous equations and the implication from midpoint coincidence to a square. Section 5 proves on paper that the original winding family at short gaps must split into different translation components at some repeated oriented chord.

**A shared base and one bisection.** [ChordSplit](../SquarePeg/ChordSplit.lean) upgrades the winding alternative to a connected family of pairs with the same real reading and with relative error that has no real argument. At one common chord vector a recombination keeps one entire base fixed while two candidate opposite edges straddle both predicted corners at the same fraction, unless the original side direction itself has no angle lift. The first placement has the original protection. The recombined parallelogram may have a diagonal collision. On paper at least four translation components persist over an open sector inside every sufficiently small open band of lengths. The [degree argument](shared-chord.md) separately keeps equal perpendicular diagonals on a connected family at a fixed small positive base length. One projected midpoint difference crosses zero at four distinct marks. The other retains its sign. A second connected family keeps the first projection identically zero while the length covers an interval from any small positive cutoff to the minimum chord length at gaps between one quarter and three quarters of a turn. Only squares at or above the cutoff need be excluded. The geometry is checked in Lean and the continuation is on paper.

**Fixed-label crossing.** [SignedMidpoint](../SquarePeg/SignedMidpoint.lean) proves that adaptive requests for the real midpoint offset yield a connected strict crossing, with uniform separation and both diagonal constraints. The [paper argument](signed-midpoint.md) supplies this input for four quadrant arcs in an explicit elliptic shell. A circle has identically zero error. In general either a strict crossing occurs, a connected square family is invariant by cyclic shift, or nonpositive kites cross every sufficiently small spacing band in one prescribed order. Under square exclusion both signs occur in the same short order at matching positive diagonal lengths near one point. Separate connected sets can still carry the two signs. The small nonpositive branch requires an end failing the local projection, distinct ordered ray and two-graph tests.

**A strict sign change with both diagonals exact.** [The paper proof](folded-rays.md) puts the two relaxed crossings in one connected set with a phase admitting no continuous argument. For each sufficiently small positive diagonal length, one continuum preserves that length and perpendicularity through any prescribed turn below 135 degrees from the negative first axis toward the negative second axis. A separate version covers a closed band of lengths. The first coordinate reverses sign after 90 degrees. The second remains strictly negative after the start. The diagonal bisector direction yields a separate widening family. At the selected landing the two arms cannot have distinct limiting directions, or a common limiting direction with one graph of slope bound below √2−1. At isolated separated ray scales the winding comparison forces repeated deep returns. [FoldedRays](../SquarePeg/FoldedRays.lean) checks the motion test and algebraic bounds. The topological applications remain on paper.

**Both midpoint signs at a fixed gap.** [GapSector](gap-sector.md) keeps the gap from W to X strictly positive and away from one. On one protected continuum both diagonal equations are exact and both midpoint projections reverse sign. The witnesses are separated by a strict side-length inequality. A second sweep forces a distant pair about every interior point under square exclusion. Its angular separation is strictly between 45 and 90 degrees, yielding a sufficient test for a genuine square even with long excursions. [The Lean module](../SquarePeg/GapSector.lean) verifies compact selection given adaptive requests and the geometric estimates. The degree construction is on paper.

**A size guarantee.** [The independent angular argument](gap-sector.md) gives a square of side at least √2 times the nearest radius whenever 45 degrees is not interior to the angles subtended by pairs beyond (1+√2) times that radius. It also forces an open set of four angular and radial readings if such a large square is absent. The mod-two continuation uses a moving angular cut and is a paper proof. The common midpoint for arbitrary curves remains open.

**Alternating arms.** [The area argument](alternating-arms.md) excludes a graph on every small dyadic window in a fixed narrow cone at the selected landing, even if the graph arm changes at successive scales. The switch comparison and its geometric hypotheses are paper results.

**Moving the interior point.** A [two-turn example](spiral-probes.md) with a square passes all four local readings everywhere. Square exclusion would additionally force [essential winding of the radial errors](moving-probes.md) on one component even when the interior point depends on the labels. Tracking Y gives exact right isosceles triangles at every sufficiently small scale. One extra mark lies on the open segment from the probe to the missing corner. At a half turn, the open short side of an inscribed rectangle must pass through each probe. On one protected family of isosceles trapezoids both midpoint coordinates vanish at one end, and the diagonals become perpendicular farther along. Diagonal lengths agree throughout. A separate weighted argument permits a prescribed gap or exactly constant positive base length. Tracking an offset from W protects size and gives either a fifth boundary mark or an explicit configuration with the probe arriving at X. The [power identity](polar-sweep.md) holds on a connected sweep of angular cuts. At 180 degrees it yields a strip criterion. [Lean](../SquarePeg/MovingProbes.lean) checks the phase implication and the scalar estimates. The degree and example are paper proofs.

**Fixed base and signed excess.** With equal perpendicular diagonals, one [connected set](normal-sweep.md) realizes both signs of each midpoint error with every distance at least the base length divided by √10. The two zeros are explicitly separate. An inward test gives a negative real excess or forces both signs of the normal error at every smaller ratio, with explicit separation on each closed band. A second family makes the normal error change sign between equal-diagonal configurations, preserving perpendicularity. The rectangle and the signed tests can also be compared through exact right triangles. [Lean](../SquarePeg/NormalSweep.lean) verifies identities, bounds and conditional connected selection. The degree argument and the example are on paper. A family covering the old parameter interval can have strictly positive excess throughout. The next issue is to join the real contacts across ratio one, or exclude persistence of the two small opposite-side branches near the same scale range.

**Joining the shrinking families.** The [inward passage](inward-passage.md) puts both signs on one connected set with perpendicular diagonals at fixed base length, reaching two centered rhombi with opposite diagonal imbalances. Every compact ratio band has uniform separation. A positive inward ratio at the same base length is available after changing which gap is long. A width reversal on two separated arcs gives an actual square even with horizontal folds. [Lean](../SquarePeg/InwardPassage.lean) checks the formulas, bounds and square implication given the crossing. The construction of the connected sets is on paper. The open step is to cross the diagonal imbalance inside the centered locus, or to exclude persistence of the same width order on the arcs that carry the contacts. The local polygon example shows why collapse at a common triangle alone is insufficient.

**A positive interval of diagonal ratios.** The [centered rhombus proof](rhombus-sweep.md) gives a compact connected crossing for two separated arcs with controlled end caps. It allows horizontal folds and requires no change of width. The [Lean module](../SquarePeg/RhombusSweep.lean) proves geometric estimates and the square implication given the family. The degree and general component arguments are on paper. Prescribing the side can prevent a crossing even on a rectangle. With no square, the general argument still allows a change of sign through a zero-size limit. The next test is to rule out transfer between adjacent long gaps at a positive cutoff or to preserve the connection when collapsed tuples are removed.

**Carrying a point on the diagonal.** The [marked continuation](angle-passage.md) removes both previous angular stopping rules for the prescribed 216° spiral tip. If each arm reverses by at most 45° between any two ordered marks, a component detected by positive initial degree reaches an actual fourth corner with uniform positive separation. The 45° test needs no bound on radial growth. A separate formula permits larger reversals using the phase range. The [initial degree](angle-seed.md) uses nine signed base roots and a degree-one observer equation. The [signed-ray argument](angle-rays.md) excludes the new boundaries, including every lifted turn. [Lean](../SquarePeg/AnglePassage.lean) checks the integer contradiction and conditional component conclusion. The planar and degree inputs are on paper. The [old backward quarter turn](angle-folds.md) also has a direct exclusion with strict reversal bounds. The earlier cancelling component is still possible.

**Arbitrary polar reversals.** [Slicing by square side](side-passage.md) removes both angular cutoffs while retaining a common starting point on components detected by positive degree at every successive truncation. The [old angular boundaries](side-exits.md) actually occur on local positive branches. The new continuation gives either a fourth contact at positive size or crossings of all sufficiently small sides separated from the limiting 216° tip. The [405° turn at the apex](side-observers.md) forces straight exterior segments to shrink to zero along one entire side of a second point. Thus distinct limiting secant directions at every other point suffice, as does the weaker two-sided sequence test. A [single exterior arc](side-access.md) given by a 1-Lipschitz graph suffices at a proposed return point. A [graph cusp](side-cusps.md) is also excluded, even when the exterior lies between arms with the same limiting direction. [Lean](../SquarePeg/SidePassage.lean) covers the positive localization and transfer lemmas, cut arithmetic and conditional side alternative. The degree and exterior geometry remain on paper.

**Opposite signed degrees.** [Two ordered crossings](ordered-observers.md) with a 405° turn give the same translation at the 216°, 243° and 252° tips even when the signed totals cancel. [Integer enclosures](../tests/test_ordered_observers.py) check all 466 normalized model roots. For any finite list including the starting tip, square exclusion forces a connected transfer outside that list to a point failing both exterior and graph tests. A finite cover argument gives a square even with accumulating model tips when all remaining points on the supported arc pass a local test. [Lean](../SquarePeg/OrderedObservers.lean) checks the action, conditional extraction and supporting inequalities. The planar proof is on paper. The [signed extension](ordered-observers.md) selects a component with positive clopen support across the retained model ends even when their total is zero. For a fixed finite list, compatibility across gap collars gives one common seed through all small cutoffs. This component can use either label. This single-projection argument leaves identification with the prescribed component open.

**Keeping the 216° component.** The [two projections](double-projection.md) compare the original marked triangles with auxiliary triangles using both signs of the missing vertex. The [interval test](../tests/test_double_projection.py) at all 466 exact configurations gives a signed prefix of zero in diagonal order and one in side order before every carrier. A sum of squares prevents cancellation of the individual local charges on a selected clopen piece. For sufficiently small initial side, the paper argument keeps any common positively supported seed of the original side construction. The first cap crossing forces the needed order without reselection. A transfer must reach a point outside all three model types, even with accumulating model points. A [one-arm exclusion](one-arm.md) allows arbitrary folds above an incoming graph, and certain folds of that graph as well. With both arms arbitrarily folded on opposite sides of a continuous exterior graph, a shrinking transfer forces the predicted vertex onto the downward vertical at arbitrarily small scales. This excludes common nonvertical secants in the chart. [Lean](../SquarePeg/DoubleProjection.lean) verifies the algebra and the component implication from the planar data. The two projections, collar comparisons and degree transport remain paper arguments.

**No gap wider than 45°.** The [nearest-point winding proof](nearest-winding.md) excludes the repeated downward turns as a mechanism for a shrinking end on the original marked family. It works without any separating graph. Every open interval of directions wider than 45° must contain limiting secants there. The proof uses the zero winding at the middle mark and the nonzero winding at the fourth corner. A nearest point on just one arm is insufficient without separating its disk from the other arm. Normalization by the triangle side retains the case when the nearest-center scale is negligible. [Lean](../SquarePeg/NearestWinding.lean) proves the planar chord and winding implication, annular phases and heights from continuous integer labels, row increments, and integer readings on connected probes. The Jordan and scale arguments, identification of the multiplicities from the marked degree, and conservation across the probe cutoffs remain on paper.

**At 45° and through full turns.** [Turning sectors](turning-sectors.md) excludes an actually empty 45° sector, gaps wider than 45° after a slowly varying rotation, and both arms approaching one rotating direction of speed at most $\sqrt{2+2\sqrt2}$ radians per natural log radius (about 87.3° per doubling). A separate exterior test allows a single exterior arc straightenable with distance distortion ratio at most two. This includes some singularities with all 360° of limiting directions and uses the same positively supported 216° seed. For a limiting 45° gap the nearest middle radius must be negligible compared with the side, yet a boundary point at the side scale must enter the gap by at least a fixed fraction of that middle radius. Treating a limiting gap as an empty sector would lose this case. [Lean](../SquarePeg/TurningSectors.lean) constructs continuous signed fiber multiplicities and proves cancellation on closed rows of a probe cylinder with the given height projections. The joint degree formula, the geometric identification of the cutoff rows and matching the two projections remain paper arguments.

**A second marked point.** [The connected diagonal lift](diagonal-fibers.md) keeps the same 216° seed and forces another boundary point between the first diagonal mark and the interior prediction. Any positive gap in limiting directions excludes the local order C,A,B on shrinking crossings. At a 45° gap the remaining order B,X,C,A requires an unbounded ratio of short subarc diameter to distance from the singularity, even at nearest marks. A bound only for arcs with that fixed endpoint suffices for exclusion. [Lean](../SquarePeg/DiagonalFibers.lean) proves the signed clopen transport and connected lift from scalar endpoint data, plus the angular inequalities. [Integer enclosures](../tests/test_angle_lifts.py) check the initial margins. The geometric selection and radial argument remain on paper.

**The predicted corner goes farther.** The [opposite-ray test](fold-transport.md) places C strictly between A and a further observer S on the same lifted crossing. A farthest marked observer can never coincide with C. The 360° extension beyond Q cannot carry the crossing. At a 45° gap, C itself must trace a deep excursion and the interior Q must reach farther than the entire A,C,S,P projection. The [Lean support comparison](../SquarePeg/RadialReach.lean) uses explicit observer hypotheses. The [winding calculation](../SquarePeg/FoldTransport.lean) and [common-section theorem](../SquarePeg/CommonSection.lean) prove equality of the two signed gap rows from Jordan winding data, clearance and the same marked fiber, with arbitrary compact sets of intersections. The subdivisions are constructed in Lean.

**How a small radial gain can persist.** On the [same lifted family](interior-excursion.md), put $m=\max|C|$, $M=\max|A,C,S,P|$ and $N=\max|Q|$. A connected family of predictions sweeps 60° within $2(N-M)$ of one farthest observer, with sides at least $M-m$. At a limiting 45° gap, if $N/m\to1$ the boundary retreats from a farthest $C$ to radius $o(m)$ and returns on a 60° arc within $3(N-m)$ of that same point. The angular interval grows to a full outward semicircle when the side there stays comparable to $m$. The [connected lifts](../SquarePeg/ReturnBand.lean) and [sector bounds](../SquarePeg/CapSector.lean) are in Lean. The clipping and angular placement are on paper. A strict gain at each scale supplies no common ratio.

**Signed Jordan comparison.** The [actual Jordan rows](../SquarePeg/JordanRows.lean) and the [inner physical collar](../SquarePeg/JordanSide.lean) now give both low-row degrees equal to the same scalar physical side index in Lean for a common clopen selection with clearance. The winding readings, determinant fibers and common edge are constructed. [Index locality](../SquarePeg/PhysicalSideIndex.lean) uses agreement only at joint zeros. The [component comparison](../SquarePeg/JordanCarrier.lean) constructs this weight on every clopen part. A point positively supported for it has one component meeting the physical slice and both gap rows.

**Initial joint degree.** The [common collar proof](joint-degree.md) identifies the initial Brouwer degree on every clopen part of the original 216° family with the sum of the local marked weights, under the earlier cap and persistent cluster hypotheses. Discarded classes vanish by continuation. The [marker lift](../SquarePeg/FiberAngle.lean) and [finite assembly](../SquarePeg/JointAssembly.lean) give the local identities. For a fixed positively supported seed there is one cluster with positive support at that seed along a subsequence of arbitrarily deep truncations. The ordinary Brouwer homotopy and the geometric construction of the collar are paper arguments. A total signed degree alone would not identify the original component.

**Nesting at a 45° limiting gap.** The [two-mark comparison and chord test](return-sector.md) remove the small-gain restriction. On every late clipped piece one connected set pairs an outgoing boundary arc with interior predictions farther out on the same rays over at least 90°, including the fixed interval $[0°,45°]$. At the 45° ray let $\rho=|Q-C_*|$. The corresponding moving $C$ stays a positive multiple of $\rho$ off that line, and more than $\rho/2$ away if $N/m\to1$. The [coordinate estimates](../SquarePeg/ReturnSector.lean) take the geometric missed-chord inequality as input. Neither $\rho$ nor the side has a common lower bound from this estimate.

**The outgoing arm.** The [cone argument](outgoing-limit.md) forces that arm alone to cover every direction from 90° to 360° when the limiting gap is $(0°,45°)$. This excludes a separated return if the outgoing arm covers less than 270°. At outgoing nearest hits, the prediction has lift $-270°+o(1)$. Along the component in the last 45° of outgoing directions, with any fixed positive margin, $|C|/s$ tends uniformly to zero. A connected part covers $45°-o(1)$ of middle directions before any possible visit to $Z$, with $Q/s$ uniformly tending to $i$. At the incoming cone maxima of §3 the same ratio tends to zero. A [single Jordan curve](nested-quadrant.md) realizes separated quadrants on arbitrarily small scales with the prescribed winding labels and local degree $+1$ at each displayed root. Its outgoing directions tend to zero. Its retreat maximum is absent from its displayed middle projection, which prevents using these roots as a substitute for the original family.

**Chords through the shrinking point.** The [sector sweep](chord-sweep.md) forces $Z\in[A,B]$ on the same clipping and a connected set of chord hits covering a sector. At the central interior probes the limiting maximum angular difference is at least 254.067° by convex support. Write the incoming and outgoing limiting sets as $[45,\alpha]$ and $[\beta,360]$ in degrees. If $\alpha<135$ and $\beta>45$, a configuration has $B<Z<C<A$, $W_Z=180$ and $Z\in(A,Q)$. This mark can differ from the prescribed $X$. For $\alpha<90$ and an incoming barrier encounter the prescribed $X$ itself reaches $Z$. For $\alpha<135$ the barriers can instead be chosen to exclude the incoming exit and force an outgoing encounter. These are paper deductions. The [numerical test](../tests/test_chord_sweep.py) checks the relaxed hull constraints.

**Two visits to a boundary observer.** The [second diagonal projection](record-return.md) covers the entire returning arc. At each sufficiently near outgoing observer an earlier equal-radius pair turns clockwise by more than 90°. When $\alpha<360$ the apex also visits every such observer. At most five earlier marks then give over 270° of angular variation. On one fixed positive-side family, approaching the 90° threshold for the supremum of the clockwise drops or the corresponding variation threshold forces contact by compactness. Decreasing scales alone can lose the positive lower bound. The [single polygon test](../tests/test_record_return.py) shows why one diagonal visit does not finish the argument. The geometric passage is on paper. [Lean source](../SquarePeg/ReturnSector.lean) derives positive-size contact when the squared chord excess for earlier equal-radius pairs has arbitrarily small upper bounds on that same compact family.

**A fixed cut and positive size.** Fix late barriers first. The [arc before the first doubling](record-return.md#freeze-a-cut-before-choosing-the-observers) contains a fixed compact interval of second diagonal marks $Y$ separated by $d_0>0$ from the earlier arc containing $B,X,C$. Even on different low crossings with these barriers the side exceeds $d_0/\sqrt2$. An [oscillating Jordan arm](observer-sweeps.md) realizes both earlier turns and positive excess at every observer, even with deep folds and earlier witnesses behind a nearest cut. The example does not realize the selected triangles on a continuing component.

**The selected configurations.** At a limiting 45° gap the [two right-angle visits](selected-visits.md) cover the same fixed interval on opposite quarters of the circle of diameter $BC$, with $s\ge d_0$. A separate connected set covers the full product of observer position and angle from 90° to 270°. The [rectangle argument](../SquarePeg/ReturnBand.lean) and [joint error identity and conditional contact](../SquarePeg/ReturnSector.lean) have Lean source. The real angle comparisons and geometric lifts are paper deductions. A [local positive branch](selected-example.md) has all these projections and chord excess above 15. It lacks the original seed continuation and the full clipping. When $\alpha<135$, [the shrinking point](apex-cut.md) is forced onto $(A,X]$ even if $\beta=45$, with no claim that $Q=Z$.

**One exterior probe on the original continuation.** Under square exclusion and the 216° collar hypotheses, [the distinguished exterior cluster](exterior-probe.md) has degree $+1$ and precedes all carriers in the side order. If a common carrier seed has no upper shrinking sequence, one continuing probe has all its lower limits in the shrinking set of every such carrier. Upper ends require all 360° of limiting directions. The [integer tests](../tests/test_double_projection.py) separate the five exterior clusters and check their zero windings at the prediction. At a common 45° end an [earlier boundary point](exterior-clearance.md) approaches the exterior prediction relative to the side. This can still happen at vanishing side. A separate [support record test](record-sector.md) constrains the angular escape of the actual interior predictions.

**Matching one endpoint.** At a common 45° end with $\alpha<\beta+45$ the [two ordered side pairs](common-base.md) can be matched at their first endpoint over one fixed outgoing arc. The sides are uniformly positive. The other endpoint distance equals the distance of the original prediction from the actual third probe point. [Lean source](../SquarePeg/DoubleProjection.lean) treats the scalar choices, depth estimate, identities and conditional contact. The degree comparison on the physical curve, outgoing sweep and connected matching are paper deductions.

**Using both continuations at the shrinking end.** Under the exterior probe hypotheses, the [alternating endpoint argument](alternating-ends.md) forces both actual families to attain $C=Z$ at arbitrarily small positive sides at any common lower end with limiting gap $(0,L)$ of positive width. The direction intervals must satisfy $\beta\le90$ and $\alpha\ge\max(L+90,\beta+45)$, including $\alpha\ge135$ when $L=45$. For $\alpha<L+315$ both families must also attain $B=Z$, with an exact earlier quarter turn and strict radial increase on the probe. The fixed observer $Z$ lies inside a carrier diagonal and on the extension of a probe diagonal on separate compact passages. At those hits the equal radii are respectively below and above the side. This conditional paper proof uses the two original seeds, compact connections at positive cutoffs, and a slit on each individual arm.

**Both signs on the original crossing.** Under the same starting, degree and no-upper-escape assumptions, [reversing the order on the side cylinder](side-attachments.md) gives all three separate incidences $A=Z$, $B=Z$, $C=Z$ on both families for every positive gap. [One compact original crossing](radius-transfer.md) has both signs of $r^2-s^2$ at the fixed observer, at two equal-radius configurations. When $\beta<L+45$ it can also keep $A$ off $Z$. Without that inequality the positive sign may be reached on the other side of $A=Z$. Even a single actual triangle has the two signs for a moving boundary observer. Equal radii are not preserved in between.

**Equal radii throughout.** A [separate connected family](radius-transfer.md#4-one-connected-set-preserving-equal-radii) keeps $B,C$ on the curve, $|B-Z|=|C-Z|$, and a positive minimum side, with both signs at actual triangles. The reconstructed apex need not stay on the curve. The winding computed around the two passages is one for $A$ and zero for $Q$, giving a reverse-order family with the apex covering an interval about $Z$. [Lean source](../SquarePeg/RadiusTransfer.lean) treats the lift obstruction, localization and conditional corner identification. The Jordan geometry and application of degree remain on paper.

**Two classified crossings.** The [moving segment calculation](reverse-passage.md) on a single positive-size band gives one reverse component with all three visits and turns $270,-45,-45$. A second component has $B<C<Q$ and the 315° reading at $C$. It reaches both axes with the apex separated from $Z$. One connected equal-radius set meets both components, possibly at different pairs. [Lean source](../SquarePeg/ReversePassage.lean) treats the marked boundary index and extraction from its clopen classes under stated inputs. The geometric application remains on paper.

**Opposite signs with the same order.** Under these hypotheses with sufficiently small initial cutoffs, [transporting the separate signed classes](return-classes.md) from the original 216° tip gives two earlier-$Q$ families with the same three turns and opposite missing-apex signs. [Integer intervals](../tests/test_return_classes.py) check the starting calculation. One compact connected set of **pairs** covers a fixed boundary arc of observers $T$ about $Z$. Each member has $Q<B<T<C$, actual $B,C,Q$, equal radii and uniform separation from collapse. The squared radius minus the squared side is negative in one member and positive in the other. The geometric transport and matching are on paper.

**A fixed point prevents collapse.** The [two sides of the reverse class](return-sides.md) give a conditional paper exclusion of the positive-gap return. Retain the full connection from the 216° tip to each shrinking comparison. Alternating attachments force strictly closer side pairs at a single exterior tangent-disk mark. Only one of the two sets needs protection from collapse there. Their common limiting pair completes a positive square. This bypasses matching the two earlier-$Q$ triangles directly. [Lean source](../SquarePeg/ReturnSides.lean) treats compact connected intersections, the strict gap step and the limiting square under specified inputs. [Integer enclosures](../tests/test_return_classes.py) check the reverse clusters. The starting attachments, tangent-disk argument and application of degree are on paper.

The [one-sided extension](return-sides.md#6-what-survives-without-a-gap-of-directions) also excludes every common lower end after the starting tip and allows at most one before it. At that point both lower families must approach strictly along the outgoing arm.

**Lower escape excluded under the comparison hypotheses.** [Iteration over a fixed interval](return-iteration.md) uses the opposite starting orders of the probe and reverse families on two projections. Each comparison keeps the last mark and moves the new apex past the previous middle mark. A fixed tangent-disk observer forces a uniform gap somewhere in every connected passage, contradicting finite iteration. [Lean](../SquarePeg/ReturnIteration.lean) treats the abstract iteration with geometric inputs. The [interval test](../tests/test_return_classes.py) verifies the starting ratios. The curve application is on paper.

The same argument forces [a single upper probe limit](return-iteration.md#6-a-second-finite-iteration-and-the-upper-bound) before the starting tip, shared by every shrinking sequence of the original carrier without upper escape. The probe and reverse connections satisfy $c-1\le z$ everywhere. A [later boundary mark on the chord](return-iteration.md#7-a-later-point-of-the-chord-must-sweep-the-outgoing-arm) must sweep an outgoing interval.

**Later chord lifts and the precise local obstruction.** [The next continuation](return-chord.md) forces a later extension mark $W$ at 360°, fixes its side of the chord by the first-radius exit, and yields two perpendicular genuine chords at $A$. Two additional radial equalities would complete a square centered at $A$. The chord mark $Y$ is protected against small configurations at fixed exterior disk tangencies. The [Lean implications](../SquarePeg/ReturnChord.lean) take the geometric inputs as hypotheses. A double-logarithmic germ at pitch -30 has all three local labeled $I,E,R$ families, the later probe marks and a shared full-direction limit. The outward interval computation excludes squares confined to those infinite arms (97,814 cells, none unresolved). This is a local obstruction, not a closed square-free Jordan curve; the closing cap and original global starting attachments are not covered.

**Strict shared-return order from global comparisons.** [The new return-order theorem](return-order.md) reverses the exterior diagonal and attaches it to the upper edge. For a carrier with $c_i\le z$, alternating comparisons give $b_i<a_e<b_e<c_i$ and a new carrier $c_i'=a_e<a_i'<b_e$. After the first step all probe replacements lie uniformly away from the unique shrinking limit; uniform continuity yields a fixed positive descent, impossible in a bounded parameter interval. Thus $z<c_i<a_i$ for the original carrier, $c_e-1<z<a_e<b_e$ for the distinguished probe, and $c_r-1<z<a_r$ on the reverse connections. The named incoming-$C_i$ spiral carrier cannot extend to these original continuations. The adversarial all-root interval enumeration has been recovered and independently replayed (1,760 roots, zero unresolved, no upper I label); see the [standalone replay](../research/common_end_all_roots.py). [Lean](../SquarePeg/ReturnOrder.lean) formalizes the abstract descent and order implications under geometric inputs.

**Auxiliary X strict observer.** [The X return comparison](return-x.md) uses the reversed exterior diagonal to force $c_x>z$ on the compact X connections meeting the starting comparison and reaching the fixed top. Approaching equality at positive side is impossible. Swapping the diagonal excludes upper X returns at or before P. A further side attachment excludes upper returns after P for connections through the incoming-C initial cluster; the total index has not yet been restricted to that cluster. Exact interval root margins and abstract Lean implications are recorded separately. That comparison leaves the E upper return and X lower escapes unresolved.

**Conditional completion of the no-upper-carrier branch.** [The exterior/reverse side contradiction](return-upper.md) compares E_F=(a_e,c_e) and R_L=(b_r,a_r). Common physical pairs give complementary third points. The strengthened E confinement and exact starting ratios 1.5261<1.55<1.5920 reverse the starting order so E lands before R. R's upper-diagonal visits now supply lower side visits at z, E has uniform lower clearance, and E's upper-side visits force alternating endpoints. This contradicts square exclusion under the original model, degree and no-upper-carrier hypotheses. The abstract strip crossing is in Lean. The geometric model and degree inputs remain paper steps. [Auxiliary X charge isolation](return-x-charge.md) independently separates incoming from outgoing starting clusters and transports the negative charge to lower visits at z. No X lower exclusion is needed for the preceding conditional result.

**Conditional completion without original upper clearance.** [The revised carrier argument](carrier-upper.md) extracts the distinguished E seed using the marked side height alone, which has upper clearance even when the original diagonal does not. Assuming original upper visits, a protected-cut comparison forces remote R visits if E is lower; opposite starting orders force R lower at that same end. The left finite iteration and right self-side/first-radius proof exclude E lower. The high-rail comparison then forces R upper, the complementary R sides force its limit before P, and the prior E/R side contradiction excludes E upper without requiring a shared limit. This removes the no-upper-carrier assumption within the positive 216-degree starting model and original signed geometric inputs. Independent review of the earlier geometric degree is still necessary; Lean handles abstract order and crossing implications, not the full geometric application.

**Beyond the 216-degree seed (partial).** [The new seed profiles](seed-profiles.md) isolate a model-free marking target: on a positive-size refined inside class, the number of signed odd observer-level crossings is governed by `m=1+n_A-q_A`. A nonzero degree class with nonzero m would supply a marker, but ordinary inside parity does not force it (convex pentagon obstruction). Exact interval checks at openings 243 and 252 show that the early exterior cluster is absent; an interior 270/405 probe T instead has signed side prefix +1 before every I, and the R comparison contributes -1 up to every T. The final outgoing T has cancellation of two outgoing R hits without geometric separation, so the old attachment proof does not extend yet. Neither the wider model proof nor unrestricted theorem follows. [PhysicalSideIndex.index_recut](../SquarePeg/PhysicalSideIndex.lean) compares cutoffs with unchanged row charge; source-level proof subject to CI. Moving-slice transport and construction of the actual Jordan charts remain open.

**Model-free marked pairing (new paper result).** [Three opposite-arc counts](observer-markers.md) sum to 1 for positive-order exterior or reverse-order interior triples. Taking the disjoint union of all three segment types preserves odd degree in every original nested cell. Hence at the SAME point p and on each sufficiently small compact positive-side/gap band one connected paired family of opposite-sign triangles has an additional genuine boundary mark in an open segment TQ on its corresponding opposite arc. The mark need not be Q or be on the diagonal. An empty-wall gap-cell cap and nested clopen degree extraction give a fixed marked seed with a positive-size excursion before arbitrarily small outer visits; a remote limit can still be p using the other gap end. Exact polygon checks show why the sign and all three types matter. Lean source checks the abstract count balance and strict intermediate level subject to CI, not the full geometry.

**Moving degree ingredient.** [Selected masked cube flux](joint-degree.md#8-moving-selected-layers-with-unselected-lateral-roots) weakens lateral clearance to selected zeros only; a weighted side with zero charge cannot obstruct discrete flux conservation. This is a Lean source generalization subject to CI. Transport of full integer marker masses and the actual geometric degree still needs endpoint assembly and isolation.

**New team results.** [Local gap switch](marker-gap-switch.md) exhibits both cyclic gap-end roles in the same 180° spiral germ with identical marked winding labels and both fractions above 3/5; this challenges label-only exclusion, not the original actual connected family. A complementary marker-fraction identity gives a positive square if two opposite charts share the ordered pair and their fractions sum to one (Lean submitted). The [extra exterior X probe and closing-row index](seed-profiles.md#7-extra-exterior-probe-and-signed-closing-row) improve the 243°/252° route, with exact interval profiles; the folded-row conservation and full continuation hypotheses still require proof. [Integer moving-grid flux](joint-degree.md#9-integer-layers-on-the-actual-moving-zero-space) adds source-level conservation of integer labels on the actual zero locus and vanishing at an empty selected end, independent of any label extension to the half-locus. Endpoint geometric identification and new CI remain pending.

**Fixed-gap joint degree identified on paper.** [Endpoint comparison](endpoint-degree.md) shows that every sufficiently fine mesh of the fixed-gap base slice gives exactly 2π times the isolated geometric degree of each selected clopen integer layer. It handles nonisolated roots, holes, corner contacts and unselected lateral roots; summing weighted layers identifies the original joint marked degree in this chart with eventual grid flux. The new finite-boundary and local-path Lean ingredients do not yet establish the full Lean geometric comparison or the physical-side chart. [Diagonal mark protection](diagonal-marker-disk.md) gives the sharp tangent-disk estimate and additional conditional exclusions of a same-point switch; explicit side-marker polygons show why it cannot cover all marker types.

**Wider-model signed closure.** [Folded-row transport](wider-left-return.md) repairs the zero total local R row and +1 closing index under the inherited wider cap and persistence hypotheses, and extracts actual connected R targets at a fixed positive gap via compact saturation and clopen limits. Enlarged outgoing-R side anchors and an auxiliary top are necessary, independently audited. Final second-pass geometric inequalities, full wider-model continuation and unrestricted selection remain open. Previous Python and site CI passed; MarkerComplement compiled. IntegerFlux compilation failed only on Set/Finset namespace ambiguity; repair and new Lean files await CI.

**All-gap charge and distinct shrinking point.** [Model-free criterion and exact 180° profile](all-gap-charge.md): protected true-observer cuts hold at both gap ends; the physical-side degree is the difference of their local gap degrees. A nonzero cell difference gives an actual cap with NO gap wall and forces a remote shrinking point. For the exact negative-pitch 180° germ the fixed AQ/q=(0,1,0) class has odd charge across both ends (11+2 roots). Even though individual gap switches with identical labels exist, they cannot carry the whole local charge back to the same point. This is not established for merely limiting/folded germs or arbitrary curves. Two split long-arc BQ marks would also exclude switching, but their split counts are zero on the 13 exact middle-B roots. Exact regression passed locally; scalar Lean implication submitted.

**Wider conditional branch audit.** [243°/252° reduction](wider-branch-audit.md) gives conditional contradiction routes for left, right and upper-only T escape, including folded two-leg transport, same-seed height grouping, enlarged attachments and finite second-pass descent. It requires the widened marked I physical-side charge (I has sign −1), cap wall K=10, and the full uniform persistence and micro-deletion hypotheses on the actual carriers. Those are not yet integrated. Exact ratio/profile regression passed locally; not a wider-model theorem.

**Formal mesh stabilization.** The repaired Lean library built at f9d0bdc; Python and site CI passed. The full axiom/review audit was still pending at submission. New EndpointNeighborhood and GridRefinement source gives compact neighborhoods, exact boundary-path increments and common-refinement stabilization, awaiting CI. Ordinary planar degree identity is still on paper; full marked physical-side Jordan degree is open.

**Upper escape of the original carrier excluded under the starting hypotheses.** [The side reading](upper-carrier.md) produces the distinguished exterior seed without any clearance assumption on the carrier diagonal. Comparing the reversed diagonal first, then the first mark and apex, excludes the upper-probe branch of a hypothetical upper carrier. At the last lower probe limit the two reverse sides force a strict barrier and a semicircle contradiction. [Lean](../SquarePeg/ReverseLimit.lean) proves upper clearance for explicit projection and transport data. Extraction of those data on the curve is a conditional paper argument. The clearance can depend on the chosen seed. The return iteration therefore leaves one shared point with upper probe and lower carrier in this model.

**Upper probe excluded under the 216° comparison hypotheses.** [Two diagonal windows and a side test](probe-end.md) rule out a left upper probe when there is no left lower probe. The two actual auxiliary triangles can shrink at different points or at opposite gap ends. Move to the supporting cut at their respective gap levels. An additional reverse family then reaches the lower edge before the exterior attachment and alternates with the upper probe. [SelectedJump](../SquarePeg/SelectedJump.lean) checks the localized jump under backtracking. [ProbeEnd](../SquarePeg/ProbeEnd.lean) and [ProbePassage](../SquarePeg/ProbePassage.lean) check the uniform floor, continuous lifts, same-square identities and conditional square implication. [Integer checks](../tests/test_probe_end.py) cover the model. Geometric extraction and persistence remain paper arguments. In particular the full last row can have unwanted roots. Only a localized signed window is transported.

**Direct diagonal extraction at a positive limiting 216° tip.** [The two jumps and the return argument](direct-probe.md) give a conditional paper proof for this model with an arbitrary joining arc, dispensing with the initial marked degree and carrier. Fold two windows of the opposite diagonal test together, then use the first diagonal test to reach one of two floors. The [polygon](../SquarePeg/ProbePolygon.lean) and [nested seed](../SquarePeg/ProbeSeed.lean) implications are checked in Lean under explicit wall signs and geometric isolation hypotheses. [Integer intervals](../tests/test_probe_polygon.py) check the three model boxes. Six upper candidates prevent using the short-edge list globally. To exclude a left lower end it suffices to repeat one fixed incoming slice. The 1.57 cut separates every incoming probe apex from the reverse side, so a single reverse family rules out both upper ends. Use different attachments for its two comparisons. At the final fixed-parameter comparison the reverse top must be chosen inside the neighborhood already cleared of shrinking probe limits.

**A finite chart and an arbitrary smaller core.** The [fixed-scale argument](finite-spiral-chart.md) gives a tagged square on paper under a sufficiently accurate, isolated, parametrized approximation to the positive 216° model on one arc. A [radial change of parameter](../SquarePeg/FiniteArm.lean) recognizes the chart under a bound on backward radial motion. [Connected exclusions](../SquarePeg/FiniteDeletion.lean) at a fixed side clear both probe ends but only the upper reverse end in the core. The [tagged reverse bound](../SquarePeg/ProbeCut.lean) uses actual boundary targets and preserves the observer at positive limits. A local insertion into a line already has a square of the modification scale. No uniform side follows by that surgery.

**An interior point and four ordered rays.** [Common increase of squared radii](inflated-radii.md) gives a paper proof of a plane-elegant square of side at least $\sqrt2\,\rho$ in the closed radius ratio $1+\sqrt2$, where $\rho$ is the distance of the interior point to the curve. For arbitrary ratios the odd-degree test retains the radial graph class relative to the observer and all four marks. [Reconstruction](../SquarePeg/InflatedRadii.lean) and [both diagonal tests](../SquarePeg/CenterRays.lean) are checked in Lean. Given the no-lift obstruction and square exclusion, [one connected set](../SquarePeg/CenterPhase.lean) spans a 225° sector with a common scale floor for the first middle mark. It contains all four types of genuine triple at separately quantified configurations. A [polygon](../tests/test_center_rays.py) shows why the radial sign of the extra mark does not fix the side of the predicted vertex.

**Odd nearest intervals at a single boundary limit.** [The medial branch](medial-branch.md) uses the loop degree on every odd loop and a finite-length extraction. At ordinary centers of one simple arc the count between its two nearest contacts stays odd through a 225° sector. The eligible and all-orders versions require separate constructions. The paper argument finds intervals of decreasing radius records with aperture strictly between $2\arccos(\sqrt2-1)$ and $\pi$. Reflex apertures alone give no chord bound. At the limiting point there is no inward tangent disk, and on the eligible branch there is no monotone projection on a two-sided germ. Under square exclusion a single eligible arc sweeps more than 267.5° around a predicted corner. Lean checks [nearest contacts and countability](../SquarePeg/MedialContact.lean), [the degree-to-radius comparison](../SquarePeg/MedialBranch.lean) with explicit cut data, and [the scalar sector and projection estimates](../SquarePeg/MedialFan.lean). [Exact tests](../tests/test_medial_branch.py) cover the angular margin, cyclic cuts and reflex error.

**Colors at a fixed acute vertex.** [Two acute tests](acute-excursion.md) use the all-orders branch afresh. Under square exclusion let $Z$ be its terminal point. If the interior meets its image by multiplication by $(1+i)/2$ about $Z$, one nearest pin has true acute contacts of opposite colors on one exterior excursion, with a right triangle at that pin in between. A distant circle corrects arbitrary turn defects. If the interiors are disjoint the two odd colors split between the two pins. These are paper degree arguments. Lean checks the [weighted scalar passage](../SquarePeg/WeightedExcursion.lean) and the [physical configurations](../SquarePeg/AcutePin.lean) under explicit index hypotheses. An [exact polygon](../tests/test_acute_excursion.py) realizes the two pin counts without a square at either pin.

**Local signs and a separating chord.** [Joint excision at the two pins](local-acute-tests.md) gives an acute crossing of each color near the limiting point at every sufficiently late ordinary center of the all-orders branch. This works even with coincident arms. Each sign can use a different pin. At a strict radius record $r$, a selected true contact has side $>2r$ and a separating crosscut on its opposite side. [Scalar excision](../SquarePeg/PinExcision.lean), [arm secants](../SquarePeg/AcuteArm.lean), [connected selection](../SquarePeg/AcuteSweep.lean) and [chord estimates](../SquarePeg/ChordSweep.lean) are checked under explicit inputs. The branch, comparison degrees, planar secant implication and crosscut argument are on paper. [Rational tests](../tests/test_acute_excursion.py) exhibit failure of individual fixed-cut conservation.

**Three distance ratios.** The [two pin disks and their joining cylinder](pin-sphere.md) give odd degree for all exterior distances of $A,D$ and either sign at $C$ on a normalized target diamond. At almost every target there is odd local degree at a nearest pin. Failure forces a continuum with the exact ratio at the limiting pole. For equal physical distances it must expose shared nearest points subject to a normal restriction. The [polygon test](../tests/test_acute_excursion.py) shows a contact can stay fixed on a moving family. Lean checks [geometry and signs](../SquarePeg/PinSphere.lean), [compact extraction from cuts](../SquarePeg/PinLimit.lean) and [the three-copy contact implication](../SquarePeg/CommonTangent.lean). The degree, geometric cuts and normal calculation are on paper.

**One ray at a single pin.** The [opposite contractions](../SquarePeg/TwoPoles.lean) put both missing vertices on the frontier if two containments and one separation hold. Applying this to the original and mirrored all-orders branches gives a [radial fourth mark](two-poles.md) on paper in at least one orientation. Lean verifies [the signs and distinct marks](../SquarePeg/RadialPair.lean) from the mixed minimum equations. The branch and degree arguments remain on paper. The [rational polygon](../tests/test_acute_excursion.py) has a single selected correction at the tested pin, strictly farther out.

**Next question.** Recover equality of radii at positive scale, or obtain a connected family of genuine triples with a change of fourth-vertex side. A shared pin and a ray with two different radii still leave C4 and ROOT open. Track the three distances together through the two pin disks and the region between their boundaries. A relative lower bound on the side still permits collapse as $r$ tends to zero. Track the three missing-corner tests jointly as the pin moves. An actual fourth contact needs the same diagonal or a connected family of true triples. A path of possible predictions between distinct true triangles does not suffice. Can the all-orders branch force an actual side change at a fixed acute vertex? A fixed pin can keep distinct true triangles without keeping their second acute vertex. The diameter and angle estimates still permit arbitrary returns on smaller scales. For the interior-point route, follow the first middle mark toward the boundary. Can the odd count between two nearest contacts persist under total collapse, with arbitrary returns on both sides? One needs the same physical diagonal or a side change on a connected set of true triples. For the finite-chart route, remove the order and shape conditions on the chart or replace its signed tests by ones forced by arbitrary paired winding. Thin angular tubes alone allow long radial returns. In parallel, exploit the distinct-point all-gap marked continuation to force a fourth contact at positive side; derive a nonzero all-gap cell mismatch without an exact germ or find another way around gap switching. Complete the widened marked degree/cap construction and actual side-height comparisons. Formalize the intrinsic stabilized grid index, geometric identity and physical-side transfer. The unrestricted conjecture remains open.

**Parallel model-free track.** The direct-C4 and marked-continuation developments below are independent; both are retained. The unrestricted theorem remains open.

**Synchronized two-ended continuation.** [Capped-size pairing](synchronized-caps.md) retains the original fixed seeds of both marked/opposite-sign caps and actual connected joint configurations, with min(s_I,b)=min(s_E,b) at positive b. Below b sides are equal; otherwise both are high, and their ratio is bounded throughout. Both remote visits can shrink simultaneously. Proof by separated low sets, finite chains and exact equal-level segment graph, not path-connectedness or a selection of interpolated fake roots. Euclid and Erdős independently audited it. Full equal-side equality through the high excursion need not hold.

**Finite 180° all-gap profile (conditional).** [Two-sign degree transfer](finite-all-gap.md) survives one sufficiently close isolated parametrized finite negative-pitch 180° chart with arbitrary smaller core: 13 AQ interior and 9 exterior roots give odd degrees for fixed refined labels on a common positive side. Uniform protected cuts work through both gaps. No-gap-wall capped synchronization gives simultaneous remote limits outside the original cell. [Exact same-observer polygon](same-observer-180.md) nevertheless realizes these two labels, same B and same positive side over a whole compact band with opposite strict clearances, so even that is not enough. [Endpoint order table](endpoint-orders-180.md) of three complementary projections forces cross-matched edge-end limits in alternating cases, but majority B-middle start / B,B return modes allow no alternation. Minority I and last E starts have helpful order but degree does not force them active. All expanded exact tests passed locally.

**Widened model construction (paper conditional).** [Widened starting transfer](wider-start-transfer.md) supplies the original I marked degree (base −1, marker +1), K=10 cap, actual observer label equivalence, micro-deletion, common collar per original clopen part and same-seed T height group under the inherited positive 243°/252° model hypotheses. Combine with independently audited branch comparisons; still dependent on inherited geometric lemmas and complete end-to-end review, not a Lean geometric theorem. R/X positive supporting-cut avoidance must not be used as shrinking-limit exclusion. First-radius right contradiction uses global c_T<w directly.

**Intrinsic angular index sources.** AngularMask/Index/Physical/Weighted on top of the previous grid refinement provide source-level mask and germ independence, disjoint additivity, earlier gated-layer identification and moving integer transport on actual zero space. New Lean source awaits CI. Original ordinary planar Brouwer identity and full Jordan physical-side geometric instantiation remain paper work.

**Model-free both-sign ray marking (paper).** [Common ray-marker theorem](ray-markers.md) shows the positive and negative ray degrees on the avoiding arc of true observer T are n_T+ε1_{T=A} and −n_T, independently of q and the prediction sign. Choose an odd positive ray for positive boundary order, an odd negative ray for reverse order; certain reverse classes have a nonzero positive-ray count as well. Both opposite-sign selected families now carry a genuine fourth mark of the SAME fixed role and ray type on the original positive bands and synchronized caps. Negative rays are auxiliary, extensions need not shrink, and positive rays may have the same coefficient regime; neither Q-contact nor a common physical ray/base is established.

**Signed 180° compensation (paper with exact interval certificate).** [Both pitches](signed-180-charges.md) give I=−1 and E=+1 in the actual increasing three-parameter fixed-physical-side orientation, with exact profiles and root-radius bounds. The E class has a genuine beyond-Q extension level of scalar degree −1. In the common four-contact row convention, both marker scalar degrees are −1, yielding I=+1, E=−1. Under square exclusion each global selected degree is zero, so N disjoint certified cells at the same physical side force the opposite signed complement degrees. No universal local defect or coincidence follows. Independent physical Jacobian checks agree in aggregate (not at every root with the old gap crossing convention).

**Further intrinsic index source.** [Boundary readout, recutting and normalization factors](joint-degree.md#13-boundary-readout-and-geometric-chart-transformations) extend the pending Lean intrinsic index to signed overlapping finite marker classes and true positive rectangular recuts, and preserve it under arbitrary continuous nonzero complex normalization factors. These source theorems need CI. The actual selected physical-side geometric chart and direct BaseZero joint marked mass identification still require assembly; the diagonal-means index is for its own residual, not automatically the original odd inside chart.

**Model-free outward-ray winding ladder (conditional paper theorem).** [Two winding coordinates](ray-ladder.md) split the actual outward ray into short/long hits and isolate signed threshold degrees for every reverse exterior triangle with q_A=−1, independent of a spiral chart. The wide short marker Y has mass −1 and collapses with the original base; a narrow long marker Z has mass +1 and the ordered Y<Z fiber has product mass −1. An actual closed-interior ray bridge exists between such modes (not yet a clopen degree-selected bridge). Positive base side gives five distinct genuine marks, but neither beyond-Q mark equals Q. A remote Z remains possible. The [exact profile](exterior-marker-wide-180.md) also bounds every beyond-Q marker in both finite 180-degree charts. Both exact tests and the separate integer ladder examples passed locally; the integer-only Lean source awaits CI.

**Shared physical limit under seed-admitted continuation.** [Late-seed isolation](late-seed-isolation.md) combines the previously complementary pair projections with same-label disjointness and a nonzero late seed block in the negative-pitch finite 180-degree chart. Every remote active E limit is an I shrinking limit reached by the seed-admitted collection in positive-side truncations. The original cap and all original I seeds are retained; this is not a single fixed I component or common positive-size pair. Independent checks of barriers, clopen isolation, start words and cut lifts support the conditional paper argument. An [exact rational obstruction](common-marker-acute-pair.md) shows that even a genuinely common diagonal mark and acute vertex with opposite prediction signs and wide observer labels may have two disjoint lambda values and no square on that pair. A uniform size ratio greater than one on a positive common-pair band would exclude a separately established directed incidence cycle; no such cycle follows from current projection crossings.

**Actual marked cut sources.** [Joint degree §14](joint-degree.md#14-actual-marked-product-and-physical-side-cut-interfaces) adds actual BaseZero marked fiber masses, gate-independent product-grid index, true marked chart normalization, oriented shear identities, weighted nonzero-factor transport, and moving marked oblique cut accounting for all scalar folds. The original cap's chart clearance and end signs, ordinary joint geometric degree identification, and initial odd cylinder comparison remain geometric obligations. Source submitted, Lean CI pending.

**Full-color continuation and angular cut (conditional paper result).** [Ray-color continuation](ray-bridge-continuation.md) supplies pointwise open-interior bridges, a continuous separator with +1 scalar degree on every base, and an actual connected interior-probe continuum reaching both true boundary modes over a positive-side base continuum. No fixed-base graph is obtained. The outward half-circle carries arbitrary finite jointly marked ray products. A closed radial segment forbids strict angular crossing of its direction; two distinct limiting bridge directions prohibit all 360° coverage by either single arm. At a full-direction foot all escaping actual bridges must therefore share at most one limiting direction. A one-ray oscillating Jordan germ and [two-tangency fixed polygon](ray-bridge-switch.md) demonstrate why neither a single escape nor continuation of bridge pairs suffices: even the transition-interior witness relation can disconnect while the level continuum survives. Original E/I connection and positive-size fourth contact remain open.

**All-gap protection for every original label (new model-free paper result).** [Adaptive local-middle cells](arbitrary-all-gap.md) cover the positive all-zero winding case using interior tangent disks at the uniquely defined short-arc middle. Other labels use fixed-wide exterior cuts. The guarded two-collar identity now applies to each actual original label, without the finite model. For the unmarked label, rotating the protected observer's lifted rational coordinate gives signed total cancellation at BOTH collars (also each high middle role). Any nonzero difference supplies two opposite-sign remote caps. If nested odd cells all balance, the same physical collapse point has both signs in low-middle Z and one other high-middle role, with odd product degree and compact connected matched-size four-triple families on positive bands. The parity/charge mismatch or positive contact between these actual families is still open; no cancellation of independent q/marker refinements over moving targets.

**Actual degree chart and insertion.** [Denominator-free gap chart](actual-gap-chart.md) removes the offset denominator walls, explicitly puts the true side in a compact positive band with both uniform shrinking end signs, supplies actual observer recuts and true geometric equation, and gives a paper signed-distance-to-expanded-parameter degree equality by an orientation-preserving plane homeomorphism and scalar insertion. High collar comparison still requires the same marked selection extended throughout the guard. [Lean chart interfaces](../SquarePeg/ActualGapChart.lean) await CI; ordinary degree comparison and original label/cylinder attribution are not formalized.

**Positive-size and escape advances.** [One-sided exact synchronization](one-sided-exact-sync.md) gives all smaller-range base points and retains common extrema without path connectedness, not full two-ended equal sides. [Outward incidence](outward-marker-incidence.md) rules out a same-side common marker/acute pair at the I midpoint (square or inconsistent prediction), derives strict orientation sign and side inequalities; existing same-B/equal-side polygon can put I's mark strictly behind the entire E outward half-plane. Ordered double-marker universal direction components project to actual spanning boundary subarcs, but the [nested-strip polygon](nested-outward-components.md) has a nonzero signed outer component containing no actual bridge at any direction. [Remote visibility and signed prefixes](remote-bridge-visibility.md) confine remote bridge starts to one semicircle of a full-direction arm and localize full signed ray mass on any inaccessible limiting direction. A scalar gluing counterexample shows local cuts need not give a universal low component. The [audited escaping germ](escaping-bridge-germ.md) and [stronger same-side germ](refined-same-side-oscillating-germ.md) realize both refined classes at a common full-direction point, equal-size connected local bands, and only one actual escaping direction. They are not original positive connected caps across scales or globally square-free. Exact nested-strip JS checks passed; new Python/Lean sources await CI.

**Strict-interior foot and protected-order sectors.** [Odd-cell selection and global relative-order separation](protected-observer-order.md) replace the potentially one-sided odd-cell limit by a point strictly inside every nested odd cell. A global support cut away from that point supplies continuous lifts for all wide true observers through every positive-size excursion. Splitting the SAME all-gap charge by their clopen order forces opposite signed remote caps when both original gap endpoints X,Y are wide, even if the total charge balances. With another wide pair one high role is blocked and its net charge is zero if all sectors balance. Zero/one-wide labels remain. No independence of the two leg parity equations is assumed. Scalar Lean sources submitted; ordinary topology and degree remain paper.

**Common acute-diagonal gap and alternating actual fibers.** [Common diagonal-gap transfer](common-diagonal-gap.md) retains the original odd opposite-sign pair degree at common positive parameter gap beta. The actual diagonal-test winding is zero by exchange at half-period. The short and complementary first-parameter intervals between the original pair feet have opposite signed R-root masses separately for each missing-P sign. Requiring two additional actual right triangles, one on each interval and with the same prediction sign, multiplies the original joint degree by the odd mass minus the sum of the two squared short-arc masses. This gives one compact connected quadruple over each compact beta band, cyclically alternating four distinct acute-pair feet, with positive size and clearance throughout the band. The complementary triangle can still shrink at the same p and the new triangles may have different order/vector and physical size. No common ordered pair or square is obtained. Scalar Lean bookkeeping submitted.

**Adversarial checks of local modes and recuts.** [Transverse polygon bubbles](positive-role-bubble-bands.md) give both signs and both prescribed local-middle roles at every sufficiently small side in one oscillating Jordan germ, with nonzero isolated local signed degrees. Their explicit same-bubble opposite-index partners cancel each designated contribution (and the exterior cut-neck folded family has actual square contacts). Therefore neither pointwise local transverse degree nor equal-size bands prove an active full-cell component. Exact rational prototype checks passed locally. [Three-gap parity and shared side phase countermodels](three-gap-charge-obstruction.md) satisfy the elementary recut parity and pair projection restrictions abstractly, but not full actual diagonal-to-side incidence; the new alternating diagonal fibers exploit precisely that missing geometry. No global square-free counterexample.

**Actual moving-arc winding threshold transport.** [Moving arc thresholds](moving-arc-threshold.md) transfer the same original odd opposite-sign pair to a common gap of any two true marks. Comparing moving chord-closed arc windings gives threshold-specific opposite scalar masses on complementary foot arcs, with fixed new true winding and role. Absence of changed wide thresholds is exactly a one-hot interior q and all-zero exterior q; nonbinary endpoint patterns force a wide new observer. Same-sign/opposite-sign new pair parity depends on global sign-specific threshold mass. Periodic reciprocal and two-ladder products transfer odd sign/q-selected charge, not necessarily unweighted true-vector parity. The narrow abstract plaquette obstructs automatic winding escalation. Lean arithmetic submitted; degree paper.

**Symmetric actual gap charts.** [Any directed pair](symmetric-directed-gap.md) now owns a denominator-free chart, including an acute diagonal, with targets -i,1-i,(1-i)/2 and identical protected all-gap machinery after a positive size factor. Odd verified global full-vector or retained globally clopen weighted charge applies to both collars. Wide endpoints exclude both high roles from low order; just one wide new middle insufficient. Unmarked cancellation does not extend automatically to arbitrary q/bit weights.

**Project the original pair degree rather than forget it.** [Local prefix projection](projected-local-prefix.md) uses actual mod-two bracketing-pair mass on alternate roots, producing a fixed new refined odd class over every sufficiently small gap in the FIXED original guarded cell/q selection. Other roles can contaminate global recuts. On the ORIGINAL leg cylinder [global directed-arc bit](moving-arc-threshold.md#9-actual-projected-pair-degree-as-an-additional-clopen-label) uses globally odd original I/E q degrees; clopen on every positive gap, with odd projected new class. No moving-target extension, same local p or unweighted cancellation.

**One globally connected alternating quartet.** [Complement bit and reverse incidence](global-dual-projected-carrier.md) prove BOTH global bit classes odd, as total threshold mass vanishes. For actual new roots of opposite bits the old I/E alternating insertion fiber is odd. The odd joint selection supplies nested clipped compact continua and one connected carrier across the full positive gap cylinder, four distinct ordered pair feet alternating original signs/new bits. All true triangles have positive size and clearance on compact bands. Global q choice may differ from local p; all feet may still collapse together and physical sides need not coincide. No contact or remote point theorem yet.

**Three-support global elimination.** [Three independent supporting cuts](three-support-sectors.md) imply every globally clopen actual selection with both directed endpoints avoiding all support cuts has zero degree. A fixed support-cell and lift-order sector must omit one extreme gap row. Thus both endpoints cannot be wide on an odd chart. If an original shared endpoint is wide, choose old odd inside/outside classes in one support cell; one global projected complement bit inherits that cell, even if the new true role is narrow. New odd class must have a narrow other endpoint. Both bits can be chosen odd at the same new full true vector after threshold cancellation. [Lean](../SquarePeg/ThreeSupport.lean) encodes scalar sector and parity implications (fresh CI pending); geometric support and degree remain paper.

**Global role parity on the same roots.** [Role recut and half-turn reciprocity](global-role-recut.md) show the three directed middle-role degrees sum to zero mod two. Every odd selection thus has exactly two odd charts; two-wide selections are odd precisely in the wide-middle charts. Global projected weights pull back along actual role permutations; local-only prefixes do not. In the diagonal chart exact signed reciprocity of two corrected winding thresholds gives D(j,1-j)=0. Even diagonal total does not force each label even. Conditional narrow exceptional patterns remain, notably the sole right-hot class; weighted-wide transfer cannot be identified with an unweighted full-vector degree.

**Actual marked gap colors and localized two-ladder.** [Cyclic break colors](three-support-sectors.md) extend global role parity to proper complete retained marker fibers. All protected marks share a color. With two wide true marks and an inside-ray marker, the two odd breaks, when a true-pair degree is odd, are adjacent to the unique nonwide mark. [Localized threshold transport](support-localized-transport.md) retains a prefix charge through the wide endpoint's support cell and forces a two-wide new class in the nonbinary case, hence an odd weighted diagonal chart when the right role is wide. It does not yet yield a compatible unmarked opposite-sign partner.

**Explicit obstruction and next step.** [Same-point alternating quartet model](alternating-quartet-countermodel.md) demonstrates that the global connected ordered quartet, even with disjoint side/diagonal projections and abstract winding degrees, is consistent with common-point collapse in parameter space. It is NOT a metric Jordan realization. Next force incompatible actual support/marker incidence or use genuine vector geometry to obstruct this model. Retain globally defined weights; do not infer a square from parameter crossings or positive local degree alone. Euclid derived global recut/reciprocity and independently tested quartet; Erdos independently audited three-cut and marker properness; Gauss derived localized prefix transport and challenged unmarked-degree inference; Lead integrated scalar Lean and registry. Limited slots, remaining named roles did not run in this batch. C4/ROOT OPEN.

**Actual fixed narrow vertex and sharp support constraints.** [Fixed-vertex shear](fixed-narrow-vertex-support.md) uses the SAME globally retained degree: if one endpoint is confined to a support-free cell, every other boundary parameter outside its closure has an odd fixed-vertex slice, at positive size. Refine a two-wide odd class by the maximal cells of both wide roles; narrow V must hit everything outside their common closure. Distinct cells must be adjacent in the directed U→R order and have the same collapse p at both ends of the punctured V circle. Connected crossings and the rectangle argument lift force the exact affine completion image of the two closed arcs to contain the closed Jordan domain. No continuation of weights through an interior V is claimed. Inside prediction forces >90 degree cone at every visited support, so all sharper hull corners must lie in the common closure. Joint support inequalities hold but convex-relaxed examples survive. [Lean](../SquarePeg/SupportShear.lean) checks affine/scalar implications after fresh CI; topology and ordinary degree remain paper.

**Exterior pocket marker cancellation.** [Complete cell fibers](support-pocket-marker-fibers.md) use the fact that each maximal support-free arc closed by the hull chord bounds an exterior pocket. With inside Q, full ray-marker degree on a pocket avoiding observing T is zero by winding; combine the fixed-narrow cut and actual retained complete marker fibers. A wide-associated marker must share the other wide observer's cell, and a narrow-associated marker must be in one of the two wide cells. This is a global marked-degree restriction, not a single-visit rule. The explicit annular twist model retains two wide observers in adjacent pockets with both odd complete marker fibers yet disjoint open rays. Thus alternating ray endpoints cannot alone close the proof.

**Metric marker recut and four odd breaks.** [Open diagonal marker chart](marked-diagonal-recut.md) fixes the genuine Y→M pair, t=1/(2λ)>1/2. The two acute predictions on rays (1±i)(M−Y) are simultaneous true roots. At t=1/2, the boundary degree is a diagonal square test; at large t both are exterior. Exact threshold-resolved winding transfers the complete marker pair degree to the lower diagonal threshold mass. Under strong q-refined unweighted no-wide and sole right-hot parity assumptions, complete positive opposite-arc marked degree gives alternating four break colors, all four break charges odd. The E-only marker class may still have odd charge canceled by classes with even true-pair degrees. Neither true order alone nor the midpoint λ=1/2 is a square.

**Next target.** Use the true metric affine image covering the domain and exterior-pocket cancellation to rule out adjacent or same-cell wide carriers, or force fourth contact from the marked recut while retaining the original selected weights. The narrow marker-only cancellation classes require actual control; do not replace the complete fiber with one chosen root. Gauss developed fixed-V degree and support constraints; Erdos independently audited support order, sharpened pocket parity and tested local crossings; Euclid derived metric marker recut and audited remaining narrow parity; Lead integrated scalar Lean and registry. Limited concurrency, remaining named roles did not run in this batch. No unrestricted proof; C4/ROOT OPEN.

**Midpoint-free complete marker ladder.** [Broken two-leg chord](broken-chord-marker-ladder.md) replaces the opposite diagonal chord by two true legs through Y. For cyclic sign σ, original n_Y=N,q_Y=q and new subtriangle winding sum s=a+b, complete signed ray fiber is 1[s<=q−N−σ]−1[s<=0]. Narrow positive exterior has sole odd s=0 complete fiber globally through midpoint contacts. Individual refinements need not retain base degree. [Conditional midpoint half-fiber](conditional-midpoint-ladder.md) and arbitrary local K twist obstruction retained. [Lean](../SquarePeg/BrokenChord.lean) scalar implications pending CI; geometry and degree on paper.

**Exact zero-sum dichotomy.** [Zero-sum charges](zero-sum-marker-charges.md) at fixed nonzero a=-b: X,Z protected. Odd true-pair charge forces Y narrow and M protected, d_X=d_Z=d_YM. Odd marker-only charge can instead have M narrow and all three original true vertices protected. Support at M forces W outside hull and all q zero; in that mode n_Y=0. Fixed nonzero q protects M even for exterior. Even complete threshold degree balances modes modulo two, not individual refinements. Under sole narrow right-hot assumptions all four break sectors are odd already on complete s=0 space. [Extra marker fibers and twist](zero-sum-marker-extra-fibers.md) preserve positive segment incidence but negative ray can lose properness; exact local twist realizes marker-only branch. Zero a=b and marker-only cancellation remain.

**Midpoint-contact transport and finite descent.** [Contact threshold difference](midpoint-contact-transport.md) retains positive-size midpoint contact charge across K labels. Smaller right triangles may both be narrow and either prediction sign. Complete binary midpoint subdivision of both children has uniform finite depth for fixed curve and positive initial side; an odd parent contact can coexist with tangential midpoint test, so degree transfer to a child is unproved.

**Next target.** Exclude globally odd marker-only cancellation with three protected true vertices; distinguish full threshold charge from selected weights. Use affine sheet/inside-prediction incidence to address wide-cell collapse. Erdos derived global broken-chord ladder, Euclid supplied midpoint charge, extra fibers and local tests, Gauss testing affine-degree/area alternatives, Lead integrated parity/support/mesh and Lean. Other named roles not run in limited slots. C4/ROOT OPEN.

**Actual rhombus aspect transfers.** [Support row deformation](support-rhombus-aspect.md) and [reverse aspect and exposed support](reverse-aspect-exposed-pairing.md) transport the full fixed geometric marker-only labels to odd global rhombus degrees on BOTH κ>1 and κ<1. The lower κ wall is clear: X,Z collapse forces M to coincide, so the two short arc loops about remote Y have zero p,r, contradiction. No arbitrary projected bit transported. [Reciprocal half-turn exit](reciprocal-support-deformation.md) converts old n=0 into a genuine two-wide original true label n'=(-a,0,a), still odd MARKED not unweighted. For a uniquely exposed Y'=P and the same protected M' cell, t→0 or κ∞ is excluded via collapse of both acute marks to P contradicting nonzero leg-loop winding about remote M'. Odd open and odd beyond-prediction marker families follow with identical genuine labels. Beyond marker global properness survives unbounded ratio by a short leg-loop winding. Predictions signs not transported, and both odd rays may remain separate on the true right-triangle slice. [Local protected rhombus model](local-rhombus-protected-labels.md) rules out pointwise impossibility at a support.

**Connected kite—not rhombus—crossing.** [Connected shape crossings](connected-shape-crossings.md) uses compact component separation on actual box faces to join both aspect intervals by one selected kite continuum. After half-turn t'=1−t,h'=h the crossing occupies the beyond side. The primed L-shaped union of κ>=1 and t<=.5 produces a connected positive-size carrier from open true-triangle marker to low-aspect rhombus with all genuine labels retained, around the missing square corner. The fourth quadrant still permits partial three-point cluster. For odd a the two complete negative-ray fibers project to a proper nearer marker with odd farther-fiber bit; all protected marks share a color, and the new QM gap degree is odd. Whole-collapse properness does NOT imply partial-cluster protection.

**Actual affine sheets and area defect.** [Affine loop winding and exact finite signed-area deficit](affine-degree-area-defect.md) strengthen adjacent-cell coverage to odd affine degree on compact interior targets. G omits a fixed positive-area patch. Square exclusion implies measure-zero Jordan boundary by translation continuity. Unitary polygon edge area balance in right-role branch forces A+B+C >= |missing patch|−|interior collar|, where A,B are negative winding mass near/exterior to boundary and C excess negative interior multiplicity. Missing uniform integrability / multiplicity control is explicit. [Actual arc-product coverage](actual-arc-product-coverage.md) has inside triangles at every support, so set coverage alone is insufficient. [Local negative degree](local-affine-negative-degree.md) even has two genuine wide triangles and negative multiplicity -2 with disjoint pockets. [Arbitrary negative degree](negative-affine-degree-multiplicity.md) gives degree -m on an interior patch, and good individual endpoint area subsequences but no simultaneous choice. None models full selected F traversal. [Lean](../SquarePeg/AspectTransfer.lean) encodes scalar support/shape/area identities (fresh CI pending).

**Next target.** Use actual shape connection and proper projected near marker to exclude partial three-mark cluster or derive a forbidden linking degree around the excluded square corner; or use global affine traversal beyond local multiplicity to control the area defect. Euclid led aspect/exposed-support work, Erdos independently audited and derived reciprocal exit/countermodels, Gauss developed affine defect and exact local constructions, Lead integrated connected crossing and scalar Lean. Other roles not run in limited slots. C4/ROOT OPEN.

**Partial-cluster and fixed-support linking obstruction (new).** [Exact distinct-cell cluster](distinct-cell-partial-cluster.md) has fixed genuine nonzero labels, adjacent protected cells meeting at a single support, exact local odd degree at every shrinking row, and projected near marker. [Twisted-circle extra-ray model](primed-partial-ray-countermodel.md) has BOTH actual odd ray fibers with remote radii; [local kite obstructions](local-kite-obstructions.md) also give a same-cell local degree. These do not carry the original global selected odd charge and are not square-free counterexamples. [Actual shape winding loop](local-shape-linking-countermodel.md) realizes a compact isolated kite component, winding once around the square coefficient with odd transverse roots on each of the four half-rays. The two unilateral right triangles give opposite prediction signs on different actual midpoint marks. [Fixed-support exclusion strengthening](fixed-support-linking-countermodel.md) retains the loop and labels while avoiding every square incident to the fixed support via polar supporting-line perturbations. Squares at other marks are not excluded; global cross-support coupling is essential.

**Complete fixed-gap polar cancellation.** [Actual polar sweep recut](fixed-gap-polar-charge.md) uses the complete true label m at remote uniquely exposed P and ordered fixed short XZ parameter gap in specified cells whose closures avoid P. The real lift B=A+g/2 turns radial equality into level pi/2+2pi m. Endpoint hull-cap replacement gives B in [-pi,2pi], including the returning-face chord case; complete fixed nonzero m signed radial degree zero. Complete M angular fiber is odd; narrow exterior broken-chord sum-zero fiber also odd, but not each fixed split a. The needed comparison to the actual refined partial-cluster carrier is UNPROVED. [Scalar endpoint and Jacobian identities](../SquarePeg/PolarRecut.lean) added, Lean CI pending. Erdos independently checked cap replacement, chord case and branch signs, and provided distinct-cell countermodel/audit; Euclid provided independent local and fixed-support models; Gauss provided actual shape loop, opposite signs on distinct M and ray countermodel; Lead integrated complete radial recut. Other roles did not run in limited slots. **Next target:** transport and cancel the refined partial-end charge using the original global continuation across support recuts and half-turn labels, not merely fixed-support shape linking. C4/ROOT OPEN.

**Complete bisector fiber and exact-label partial-end cancellation.** [Embedded arc bisector fiber](complete-bisector-fiber.md) straightens the entire short Z→X arc via planar arc tameness and isotopy with moving endpoints; at every equidistance hit both genuine split winds u,v remain defined. The complete selected scalar degree is +1 at (0,0), zero elsewhere, hence exact weight at a=m,b=−m even jointly refined. Compact aspect-to-fixed-gap homotopy uses actual parameter incidences and graph elimination mod two. [Acute-cell-only original recut](acute-cell-complete-partial-wall.md) fixes just old X cell before the original support deformation, not Y. Odd X–M gap follows original four-mark colors. Exposed average and equal acute radii plus cyclic order supply remote old Y and primed M floors WITHOUT fixing their cells. Complete exact marker fiber then applies on all fixed-gap sectors, giving zero net partial boundary charge for the full fixed nonzero m class, including distinct acute cells. This does NOT eliminate local partial roots, assign zero to arbitrary clopen summands, transport arbitrary projected bits or force a compact all-positive loop. Euclid derived the fiber law, Erdos independently audited and redesigned the selection, Euclid checked the redesign. [Scalar Lean identities](../SquarePeg/BisectorFiber.lean) submitted (CI pending).

**Global actual segment carrier across supports.** [Support sweep and pocket obstruction](global-marker-support-sweep.md) localizes all three genuine wide roles on the original complete odd class: common cell closure, directed adjacent distinct cells with uniform two-ended collapse, and eligible supports of aperture strictly greater than pi/2. The odd narrow/wide gap recut via the actual segment's radial sweep pi gives odd true segment incidence for EVERY interior target. Nested clopen extraction gives one compact connected incidence component projecting over the closed interior and obtaining positive-size M=P at every support outside common closure, though boundary collapse elsewhere and component fixed-support degree remain unproved. This is concrete cross-support information beyond isolated shape loops. The partial-pocket chord shortcut fails by an exact twisted polygon with all old labels; the completed detour yields a further tail negative-ray fiber at that anchored support. Gauss derived and checked this route, Lead integrated and verified scope. Other named roles did not run in limited slots. **Next:** exploit the SAME global segment-incidence carrier to identify component-level shape charge or couple support rows while preventing false zeros; the total partial-wall cancellation alone and fixed-support linking cannot prove a square. C4/ROOT OPEN.

**Universal clopen charge and common predicted incidence alternative.** [Localized support charge](universal-support-segment-charge.md) compares EVERY clopen original selection's interior radial/physical segment degree to its actual fixed-M=P row at each eligible support (uniform missing-P semicircle collar signs). Thus all three U–M degrees agree on each clopen A. Nested cofinal odd clopen neighborhoods of a single ORIGINAL component (not every larger neighborhood) carry the same odd support parity and each actual target incidence. Compact incidence extraction and Hausdorff limits retain the same original carrier. Barycentric simplex boundary balance, including collinear Y,M,W, gives d_XW=d_YW=d_ZW and d_MW=μ+d_YW, since protected XY,YZ segments cannot near eligible support. Pass to a cofinal subsequence of fixed bit: either all predicted XW,YW,ZW segments or the beyond-marker MW segment have odd universal incidence on that same original component. No common-root assertion. Exterior angular lift normalized at Y yields a zero-sheet refinement (j,k)=(0,0) carrying complete incidence charge, by strict exterior W at eligible support and compact target continuation. [Scalar support and parity identities](../SquarePeg/SupportIncidence.lean) submitted, CI pending. Lead developed support collar comparison and cofinal restriction; Gauss independently proved simultaneous and predicted incidence refinement; Erdős independently checked support conservation.

**Actual fixed-support shape coupling.** [Enlarged support gluing](enlarged-support-shape-gluing.md) adds complete eligible actual fixed-support rows to the marked incidence compactification and glues compact original shape boxes at their old open rows. A clopen part of the glued space has the same interior and all chosen support degrees; old and primed compact face transfers apply within that SAME part. This does not cancel an arbitrarily selected partial-wall summand. Euclid independently audited. In the odd predicted-side alternative, [fixed-support predicted-square crossing](fixed-support-predicted-square-crossing.md) transfers both predicted side degrees to a single eligible support target P; auxiliary actual square coordinates and compact component separation join XW and ZW faces in one positive-size original continuum at fixed P. Its diagonal crossing gives c<α+β<2c and λ≤λ_P=c/(α+β), with λ_P∈(.5,1), not λ equality or W boundary. In beyond-marker alternative the corresponding square crossing not established.

**Stronger exact local obstructions.** [Clopen old-open escape](clopen-old-open-partial-escape.md) realizes one positive locally odd branch from actual old open through high rhombus and primed open to remote partial cluster, with no low rhombus within branch. Hence complete wall cancellation cannot be assigned to every component even after genuine old seed continuation. [Support-normal countergeometry](support-normal-countergeometry.md) disproves automatic one-sided acute-cell separation by exposed support normals. [Continuous all-support kite countermodel](all-support-kite-sweep-countermodel.md) realizes precise old marker-only labels, one continuous positive family and transverse local odd support rows at ALL eligible supports of a fixed single detour. It has no established complete global odd degree or full interior incidence, and may have squares elsewhere. Thus the complete global charge and shared target component, not mere support sweep or local oddness, must be used. Erdos and Euclid developed independent local constructions; Lead checked routing and scalar signs. Other roles did not run in limited slots. **Next target:** exploit cofinal odd support charges and predicted/beyond incidence on the SAME original carrier, especially the new fixed-support predicted-square crossing, to transport a component charge or force a common fourth contact with positive size. C4/ROOT OPEN.

**Actual M=P bridge in BOTH predicted-degree alternatives.** [Fixed-support marker-side bridge](fixed-support-marker-side-bridge.md) uses forbidden opposite support Q as a permanent M parameter cut for actual fixed-P predicted-square incidence. The additional m=p row eliminates auxiliary square coordinates uniquely (u=v=λ), yielding precisely the original odd fixed-M support degree. Lower/upper half-box sums l_X+l_Z=r_X+r_Z=1; same single-hot vectors in even-total case, opposite in odd-total case. Nested odd cut-degree isolation and compact limits give one positive-size actual continuum on the SAME original K_* reaching M=P and predicted-side roots with M before AND after P. The two sides may be identical. Throughout this continuum P itself is an actual off-diagonal split mark on opposite arc, with unchanged p,r,a,b and supporting α_P=β_P=0. At predicted-side face obtain genuine right triangle at wide X or Z with aspect <1. No aspect-one transfer or W=P. Gauss derived exact half-box cut, Euclid independently found the fixed-row link, Lead checked degree/label scope. [Scalar Lean identities](../SquarePeg/MarkerSideBridge.lean) submitted; topology paper.

**Local degree splits and actual obstructions.** [Convex support collar](convex-collar-marker-side-bridge.md) conditionally identifies local full diagonal incidence at P with M=P row by cross sign when Γ coincides with hull locally on both sides; remote YW equals actual beyond-marker degree at P. Cofinal component either meets both predicted sides or one side and remote diagonal; visibility can exclude remote but still no square. [Component charges](local-support-component-charge.md) for clopen parts of FULL actual fixed-P root space under a fixed original clopen selection give nearby beyond charge ν+μ_B, not degree for an arbitrary nonisolated component. Boundary bumping on original connected K_* connects each support marker to a predicted side. [Strict-clearance crossing](strict-clearance-predicted-square-countermodel.md) gives both locally odd predicted sides and one common diagonal with λ=.6<λ_P=.75. [Full local marker-side bridge](local-marker-side-bridge-countermodel.md) even has odd M=P and both ordered odd local side roots on one exact positive component with W exterior. No whole global oddness/absence of squares asserted; Gauss and Erdos independently checked local constructions. Erdos separately passed the prior all-support rotating countermodel audit.

**Next refinement.** [Actual unrefined angular side fibers](predicted-side-angular-fibers.md) count the complete prefix r winding on Z→P and P→X at level π/4+2πr; only one predicted side has odd complete two-half parity depending on sign r. W beyond supporting line makes full positive-ray count legitimate. This does NOT identify the original jointly refined a,b,α,β fibers; they may compensate even against odd local roots. Use full original component/support charge, new true aspect transitions, and exact split ray fibers, not mere local bridge or unrefined counts. Other named roles not run in limited slots. C4/ROOT OPEN.

**New positive-size side aspect transition.** [Fixed-support side aspect transfer](fixed-support-side-aspect-transfer.md) chooses uniquely exposed P off ALL three closed true cells. Matching P labels retain odd marker cut and an odd COMPLETE side in each half. Actual rectangle high box Y=0,X=i,Z=σ,P=ρ+i, 0<ρ≤1,σ≥1 has positive size, clopen labels/cells/order and clear marker cuts; odd σ=1 transfers to ρ=1,σ>1. New square triangle Y,X,P has fourth prediction strictly between Y and actual Z on genuine longer leg. No fourth contact. Both sides/halves glued to full fixed-P incidence give one connected ENLARGED component reaching marker and new triangle faces, not necessarily old K_*. Empty extreme aspect walls also force actual positive rectangles with aspects below and above one at same P; no rectangle-only connection, marker collision at rectangle wall not counted as square. [Scalar Lean](../SquarePeg/SideAspectTransfer.lean) submitted; topology conditional paper. Lead and Gauss independently derived aspect transfer; Erdos audited compactness, exact labels and complete-degree scope.

**Refined angular half-fiber shortcut disproved.** [Exact joint label counterexample](joint-marker-half-fiber-counterexample.md) uses three exact annular homeomorphisms fixing true X,Y,Z,P, unique supporting P, n=q=0 and matching P split labels. Euclid's [executed interval certificate](../tests/joint_marker_half_fiber_certificate.js) isolates all positive-ray hits (15,5,14,5; no unresolved intervals). Complete r=-1 masses both zero but exact α=β=0 masses -1,0. Pointwise refined parity inheritance fails. No global odd degree or square-free claim; interval computation not Lean. Next force new aspect-one prediction contact on longer genuine leg or connect opposite actual rectangle aspects within rectangle-only locus, using original global charge rather than pointwise local parity. C4/ROOT OPEN.

**Unmarked matching-support recut and global beyond-leg class.** [Matching-P square](unmarked-matching-support-square.md) eliminates old M completely: fixed P remote all true cells, retain its own genuine split labels; u=v diagonal degree is EXACT original M=P row by graph elimination (q=0 automatic at support). Both predicted-side rows odd by compact half-triangle balance, no arbitrary inherited bit. [Unmarked high box and global release](global-proper-beyond-leg.md) transfers complete side to odd ρ=1,σ>1. New locally exact square triangle Y,X,P with actual Z beyond R. Releasing P retains only genuine true/split windings, cells/order; no W/q/M. Positive side bounds σ, σ=1 would square; collapse of new triangle forces Z collapse by nonzero b_P opposite short arc. Fixed P graph recut gives globally proper odd four-mark XP gap; all three protected original marks same color, P opposite. Fixed-P rows outside common cell closure carry odd actual degree. No free unmarked three-triangle degree.

**Clean globally odd actual rectangle classes.** [Unmarked rectangle aspect sectors](global-proper-rectangle-aspects.md) transfer odd side to clean actual ρ=σ faces below and above one. Remote unique P excludes extreme aspect walls; no M collision or q wall. Release P and eliminate coefficients to actual parallelogram complex residual plus orthogonality. If one leg shrinks and other remote, short Z→P or P→X arc forces r or p zero, contradiction. Thus whole collapse, aspect-one excluded; both complete actual four-mark rectangle selections have odd XP gap by graph recut separately, each sweeps P over all parameters outside common closure. **Remaining issue: connect the opposite aspect classes in the actual rectangle locus at positive size.** Their global degree and identical collapse possibilities are not a connection; cyclic rechart changes selected labels and merely reciprocates aspect. Lead and Euclid developed both unmarked recuts, Erdős independent audit.

**Proper wide outer-ray extension.** [Complete normalized ray levels](proper-wide-ray-extension.md) on P→X farther than Z and Z→P negative from Y have signed mass ±1 at exact chosen levels. At fixed supporting P, both genuine auxiliary triangles reverse geometric order, sum n=1 and n_P=0. Therefore one companion wide for |a|=1 and both for |a|≥2. Retaining these wide marks and auxiliary P zero labels after release forbids each remote collapse by short opposite arc; complete fiber product odd at support and global gap shear yields actual proper 5/6-mark family with every mark except P protected. No nearer-radius switch (opposite rays may tie); no assumption of odd a. Gauss developed the extension; actual topology paper-level. [Scalar/integer Lean](../SquarePeg/UnmarkedAspect.lean) submitted; CI pending. Next exploit clean rectangle-only global charges, or proper wide outer markers, without losing positive size, not separate aspect, local fiber or unweighted projection arguments. C4/ROOT OPEN.

**Synchronized actual rectangle pair continuum and full diagonal levels.** [Paired carriers](compact-paired-rectangle-carrier.md) uses complete product fixed-P degree one on each compact interval outside common true-cell closure; clopen separation and Hausdorff exhaustion produce ONE connected synchronized pair continuum in prescribed cofinal odd factor components, covering closed complement, positive both sectors over its interior. Endpoints may collapse separately; no common X/Y/Z or odd isolated component asserted. [Interior diagonal levels](rectangle-interior-diagonal-levels.md) inserts all 2|a|−1 complete unit signed angular levels on the two P-adjacent arcs; fixed support makes each actual marker strict on PY, and exact nonendpoint levels and order preserve positive-band clearance after release. All markers strictly interior H and proper. [Outer diagonal levels](rectangle-outer-diagonal-levels.md) adds 2|a|−1 guaranteed wide negative-ray levels via differences of reverse triangle windings, finite exact label refinement, remote-collapse exclusion by short opposite arcs. Combined proper odd 4|a|+2 actual marks on each rectangle aspect, all except P protected. Möbius ratio chart f=(z−P)/(z−Y) gives exact rectangle imaginary opposite rays with f(X)f(Z)=1; square iff |f(X)|=1. No aspect connection. Euclid derived pairing, Gauss level products, Erdős independently audited.

**Stronger linkage obstructions.** [Exact local rectangles](rectangle-opposite-aspect-local-obstruction.md) have ratios 1/2,2, same support and true cell and exact labels, identical negative nonsingular local degree, common positive P interval; abstract full-gap graph separately permits both odd exits without square. [Common-diagonal sweep](paired-rectangle-common-diagonal-countermodel.md) and [local odd perturbation](paired-rectangle-local-degree-countermodel.md) give actual Jordan families sharing P,Y across exposed supports with same split labels, opposite aspect, local transverse odd support roots, even shared complete interior diagonal levels. They do NOT realize complete globally odd selected rows or square-free curves. Euclid constructed paired sweep, Erdős countermodel and audit. Hence matching diagonals, connected local odd sweeps and diagonal mark synchronization alone insufficient.

**Narrow-right retarget and intrinsic FREE triangle parity classes.** [Rectangle retarget](rectangle-narrow-right-retarget.md) imposes Q=P+L(Y−P), X+Z=P+Q and orthogonality at P, retains exact genuine split labels and individual old n_X,n_Z=0; drops old n_Y (Y may cross midpoint). Compact fixed-P boxes in both L halves and either aspect side transfer odd actual rectangle row to odd equal-leg faces, clean graph elimination. Release P: true right at narrow P, X,Z wide acute, actual wide Y either 0<λ=1/L<1 or λ>1 on predicted diagonal. Positive size and exact labels proper (remote Y excluded by short p/r arcs). Both complete marked classes globally odd. At support negative bisector ray empty; [full exact bisector theorem](complete-bisector-fiber.md) gives unit degree for zero individual prefix labels. In SAME true-cell/complete Y-fiber case inside and beyond parity bits complementary, both odd marked rows identify two disjoint odd FREE true triangle classes distinguished by intrinsic complete fiber bit (negative bit zero), rather than arbitrary projected marker truncation. Distinct-cell case may split Y fiber. Negative ray gives alpha+beta=1,p+r=1 (reverse triangles); unrestricted positive beyond fiber need not whole-collapse, but positive-band base weights valid. No identification of radial prefix parity with predicted corner Jordan sign, no connected λ=1 or aspect-one passage, midpoint L=2 not forced. Gauss derived retarget, Lead and independent retarget reviewer audited. [Scalar Lean identities](../SquarePeg/RectangleDiagonal.lean) submitted; all geometric degree topology remains paper-level. Next force genuine global coupling in actual rectangle or free parity classes, not local common marks. Other roles did not run in limited slots. C4/ROOT OPEN.

**Exact radial-prefix obstructions; stronger complete actual families.** [Refined radial-prefix countermodels](refined-radial-prefix-countermodels.md) give two explicit simple polygons with the same winding parity and Q exterior, but opposite refined inner/beyond bits; stronger exact seven-hit arcs both have signed q_P=+1 and opposite bits, PL collar completion and annular twist give any identical nonzero true acute labels and same-cell fibers. Finite exact tables independently checked by Lead; Python tests submitted. No global complete degree or square-free claim. Thus neither q_P parity nor signed q_P together with exterior status and acute labels determines the exact radial-prefix degree. Retarget auditor developed countermodels.

**Both actual rhombus angle sectors globally odd.** [Rhombus angle deformation](proper-rhombus-angle-sectors.md) starts complete fixed-P narrow-right inside/beyond marker rows. Vary angle g with equal legs and Y=P+λ(X+Z−2P); strict exposure + remote true cells bound g away from π, λ bounded, inner λ=0 impossible by opposite arc order; beyond g=0 impossible by X,Z collision with Y,P remote. All genuine splits and old observer zero loops remain valid, even midpoint in the high-angle inner box. Ordinary boundary parity produces complete actual rhombi with g<π/2 and g>π/2 at P; both proper globally released (g endpoints force opposite corners coalesce with other corners remote, impossible at positive side). Both globally odd XP gaps, same actual n=0, same cells and splits, synchronized P rows; can pair any rectangle/rhombus factors but no shared side or sector linkage. Euclid derived, independent retarget auditor and Lead reviewed. Scalar algebra submitted in RectangleDiagonal.lean; topology remains paper-level.

**Distinct-cell cross-side insertion of all levels.** [Cross-side levels](distinct-cell-cross-side-levels.md): for adjacent cells containing X,Z and intervening support S, full continuous open angular sweeps of P→X about S→Z and Z→P about X→S have endpoint windings 0,b and a,0. All 2|a| intervening oddπ levels are strict actual cross-leg marks in opposite protected cells, independently unit degree, full odd product, proper convex-combination collapse. In a rectangle can combine with diagonal marks; in a right triangle equal legs do not force cross-mark equal radii: local independent interval isotopies supported inside hull order whole fibers either way. For |a|>=2 a reversed auxiliary triangle gives j_U+j_V=-k-l-1, allowed noncomplementary levels give one additional odd strict cross-cell chord mark. This step applies to actual rectangles or beyond markers (inner Y can collide with the added chord), no indefinite descent. Gauss derived, Lead checked angular signs, compactness, auxiliary split identity and corrected the distinctness scope. No full global contradiction. **Next target:** exploit original global component to couple rectangle and rhombus angle/ratio data or cross-side radial orders, not merely pointwise shape linking or refined q parity. C4/ROOT remain OPEN. Other roles not run in limited slots.


**Actual nonacute shape-fan coupling and exact wall charges.** [Global nonacute fan](global-nonacute-parallelogram-fan.md) uses all actual parallelograms with original labels/cells; at exposed P0 far three log-shape edges root-free. Equal localized tall/low/obtuse degree PER global clopen, three proper ray degrees transported over E. One compactified connected component contains all three actual rays at every P in E. Strict convex separation gives genuine positive connected noncollinear fan on compact P intervals. Global angle-π escape may connect. [Complete collinear wall](nonacute-collinear-wall.md) keeps only genuine surviving a,b,w_X,w_Z and r/alpha or p/beta; all marks protected and proper, adjacent/pair gap and fixed-P charges zero per global clopen; missing labels recovered one-sided, not assigned on wall. [Common shrinking-size fan](nonacute-shrinking-size-fan.md) adds the complete wall and uses direct adjacent-gap collars to compare shape paths through wall to k=-1 (opposite collision excluded). Three ray break-degrees agree in every global clopen at every sufficiently small exact max-side. For each P-adjacent odd break one compactified component meets all three exactly at every such size. Distinct-cell collapse same S*, no arbitrary prescribed component or positive fixed-size connected slice. Euclid, Lead and independent retarget auditor checked conditional arguments. Zero-net wall reconnection open.

**Genuine positive fans on terminal-arm radial records.** [Record support fans](terminal-record-support-fans.md): distinct cells and Y in earlier/later cell, nonzero b/a confines opposite wide mark strictly inside short terminal-arm hull. Radial record P on same arm gives strict exposure, uniform positive fixed-P side floors, angle bound. Every record has genuine compact connected noncollinear fan hitting tall/low/obtuse, uniformly shrinking to original common S at P-first/P-last break. Terminal hull aperture >90°, angular tail must straddle radial line at record; no general sharp-record or across-record connection. Euclid derived, Lead and auditor reviewed. [Exact local actual parallelogram loop](local-parallelogram-shape-linking.md) exhibits isolated root circle around missing square, all four local opposite ray degrees odd and exact labels via twist; PL perturbation excludes square at P only. No global odd-sweep counterexample.

**Distinct-cell outer even levels and favorable strict-bracket alternative.** [Outer retarget](distinct-cell-outer-side-retarget.md) inserts 2|a|-1 strict wide outer levels, retarget R=X+τ(T−X) with Y+P=R+Z and orthogonality. Complete boxes give 1=e_low+s=e_high+s for same strict-bracket square triangle P,Z,Y, actual X<R<T, or marked new rectangle T/Z same cell; full w=k equal-radius W in J_Z on bracket, proper. [τ>=1 extension and zero-exit](outer-retarget-continuation-zero-exit.md) bounded τ from positive T-X and wide X, gives q=e_low=e_high for both-inner X<T<R, s+q odd, both proper. Favorable replacement T,Y,Z all same opposite cell (choosable for |a|>=2): recut odd τ1 to P=A other endpoint old X cell, full old-X scalar fiber pocket isotope to hull mouth fixing base marks, exact k≠0 roots stay strict PT, genuine labels and final empty; whole marked degree zero. Bracket odd and both-inner even favorable. Unfavorable |a|=1 open. Gauss, Lead and independent auditor checked. No unweighted projection or completed square; scalar algebra Lean pending.

**Same-root exact paired markers in the favorable exterior pocket.** [Paired bracket](outer-retarget-paired-pocket-bracket.md): at global recut P=A fix all remaining base marks P,Z,Y,T. Full exact X fiber on strict PT zero by pocket isotope even when X extends beyond R (all old triangles genuine). Square exclusion splits scalar fiber, m_in=m_out per base root. Joint independent X_in<R<X_out<T on SAME ray, SAME exact labels and same T gives m_in*m_out=m_in mod2; proper release via a at remote X_out and k at remote T. If R outside closed old pocket D_X, cutoff X<R survives isotope, inner degree zero; odd paired charge localizes R in interior exterior pocket D_X. No equality X=R or connected scalar-root path. Gauss derived, Lead audited. This supplies same-root opposite-side actual witnesses rather than separate shape families; still may nest strictly around R.


**Complete favorable pocket-state projection to free actual triangles.** [Pocket parity](old-marker-pocket-sheet-parity.md) at support P=A extends all four selected old-X labels over the closed disk-ray intersection; finite intervals around the clopen complete state give ordinary scalar degree equal to the interior endpoint-state indicator, without finite or transverse crossings. [Free triangle projection](pocket-bracket-free-triangle-projection.md) derives disjoint-arc sweep identity, exact virtual p_R=q_Z, w_Z=q_Z+q_P, v=q_P, and full unit outer T fiber including both actual T/Y orders. Thus the proper paired marked class projects mod two to an odd UNWEIGHTED free actual triangle P,Z,Y right Z, exact n=q=(a,b,0) in roles Y,Z,P, Y,Z in the same adjacent cell, R exterior in D_X. Nonzero q_Z excludes mouth exit; total collapse only S. No auxiliary marks kept globally. Conditional paper, Gauss and independent retarget audit. [61-vertex rational countermodel](pocket-n-equals-q-local-countermodel.md) verifies this exact n=q, paired/pocket geometry with strictly missing selected R; has another actual square at P, not global square exclusion. Exact integer/rational check, Python regression added; CI pending.

**Complete split marker and aspect transfer.** [Diagonal marker](free-pocket-diagonal-marker.md) inserts full odd M on open ZR in old cell, exact split n(P,M,Z)=(0,a,b), n(M,Y,Z)=(0,0,0). Genuine wide marks and gap-color identity give proper released odd marked class in order P,M,Y,Z. [Upward aspect retarget](free-pocket-diagonal-upward-retarget.md) proves full t=1 entry remains odd even after forgetting q/pocket, via full state parity; in P=0,Z=i,Y=t+i,M=u+i(1−u), t>=1, bounded t and opposite cyclic order exclude u=0, so odd u=1,t>1 face. Actual true right-P triangle, old Y strictly beyond missing corner. [High-face projection](free-pocket-high-face-projection.md) computes complete state in new pocket D_Z for both actual orders of y, excludes selected mouth by disjoint identity; complete before-order odd equals free narrow-right n=q exterior D_Z plus proper marked after-order reverse branch with n(P,Z,y)=(0,1−b,b). Exactly one odd mod two. All proper; no t=1 or square forced. The reverse branch has adjacent M,Z, so cyclic order alone cannot exclude a collision at shared S; the next fixed-support retarget below handles this wall geometrically. Gauss and independent retarget auditor passed conditional arguments. Scalar row-change, split determinant, aspect bound and midpoint identities added to Lean audit; CI pending. **Next:** exploit exact free/after-order dichotomy and original full continuation, not bare pointwise n=q. Unfavorable first replacement, the unrestricted model-free replacement of the starting hypotheses, and full joint geometric degree remain OPEN. The earlier 216° carrier-upper contradiction is conditional on its starting/degree inputs, as stated above.

**Same selected lower-half degree on both shrinking terminal arms.** [Virtual inner levels](virtual-inner-levels-radial-half.md) insert complete late-cell W on PR using the exact disk state, yielding a unit half-circle radial crossing at A. [Proper half marker](proper-half-circle-marker.md) continues the target through the antipodal point down the negative ray to P, with positive-size endpoints excluded, rather than dropping roots at the half-wall. [Bilateral lower-half refinement](bilateral-lower-half-terminal-markers.md) selects the previous half-level for k>0 and the subsequent half-level for k<0, both yielding the LOWER geometric half and exact virtual m_U=k. Full fixed-A old-X isotope for each scalar variable shows its mismatching genuine w_i(U),w_o(U) subfiber has degree zero, so retain both exact windings k. One globally odd proper marked row through the detour has genuine lower semicircle U at BOTH early and late terminal radial supports, because U/R are in the relevant short-arm hull and a negative marker would put P interior. Equal-radius U,Z have angle strictly >90° there for either sign k. Optional opposite half uses disjoint ordered actual arcs. Reveals no uniform angular margin. Euclid derived, independent auditor passed, Lead corrected dependency to complete #313 virtual sheet.
[Quantitative record inequalities](terminal-record-radial-bounds.md): d side, r=|P−S|, T=λd, U/d=(x,y) in normalized frame, λ>1, y<0. Record disk gives (λd)²+d²≤4r² and d²≤2r²(1+y); in particular d<√2 r, and U approaching antipodal Z forces d/r→0. Lead elementary derivation, Gauss independent check passed, scalar Lean submitted; neither θ→0 nor d/r→0 excluded.

**Reverse order return and bilateral signed edge ladder.** [Reverse u-box](reverse-order-diagonal-return.md) excludes the new adjacent M=Z=S wall at fixed P=A: Y=S−it(S−A) would be strictly outside the supporting hull mouth. The odd complete t=1 face gives exact reverse free square-triangle n=(0,1−b,b), q=(0,−b,b)=n−e_Z in old exterior D_X. Fixed-A compact even b=1; global proper free release for b≠1 (zero Z-label support wall remains b=1), retain marked branch there. Derived by auditor, independently passed by Gauss.
[Bilateral edge retarget and signed label ladder](bilateral-edge-label-ladder.md) retains all finite predicted winding states s, not only q=n. Full t≤1 and t≥1 boxes give both inner and beyond actual markers on the new square triangle, and exact signed degree recurrence N_s+U_(a−s)=A_(s−1)−A_s, so sums telescope and all label arrays finite. Matching-only nonzero array satisfies this relation: no sign contradiction. Odd *free* class allows full same-base paired inside/beyond marker fibers; independent face totals cannot justify such pairing, and simultaneous retarget could collide the markers. Gauss derived; independent auditor passed orientations and every listed wall. Scalar signed relation/telescoping and mouth determinant submitted to Lean; full geometric degree remains paper. Other team roles not run in four-slot batch. **Next:** leverage the supplemental radial-fold obligation or the exact signed finite ladder with geometry to exclude an actual remaining branch, while preserving original degree and positive size. C4/ROOT OPEN.

**Actual one-arm radial fold and connected outside-strip continuation.** [Prior chord sweep](exterior-pocket-radial-fold-obstruction.md) uses full odd P row B→A, Φ(P→S;R) at A in (−3π,−π) and B in (−π,π); odd Φ=−π chord row, full L beyond T before S. Third protected cell full selections even by S' release and whole collapse at S. [One-arm obstruction](exterior-pocket-one-arm-obstruction.md) refines sign-neutral W row: genuine h=wind(I+WT;P) nonzero classes in third P-cells have even outside degree (h protects P after S' release), so full h=0 outside row odd. Lower S-centered cut through old pocket forces wrong upper sweep, contradiction. Every such root has either strict earlier C radial overshoot, or disconnected radius level with two C hits surrounding outside angular gap. Weak radial monotonicity of C ALONE excludes favorable class; D arbitrary, plateaus allowed. [Outside strip](outside-strip-angle-continuation.md) inserts complete Q and protected V on lower S-circle, releases S' with ordered arc/detour and g=sign(k), keeps P in compact B→A. Per-clopen face balance gives ONE positive compact connected component meeting S'=S AND endpoint P=A/B on both S'<S and S'>S sides. These are S' parameter inequalities, NOT square-completion inequalities. Outside restriction not a full global recut; if odd endpoints differ, total fixed-P odd and full released class may recut, otherwise cancellation. Euclid, independent auditor, Lead checked; arbitrary radial folds remain open.

**Compensating labels and exact opposite-pocket marker.** [Bare shape cancellation](bare-shape-cancellation.md) zero signed full fixed-A degree at every k in upper half-plane: nonzero b gives uniform PM floor, huge k impossible. Odd n=q in one adjacent exterior pocket forces odd q mismatch OR odd same n=q in opposite pocket; third pockets even by global co-collapse and recut. Dropping q from odd restricted entry without full fiber parity invalid (earlier side-marker attempt). For narrow-right q mismatch, nonzero signed wide-associated marker degree except interior q=n+e_P; no fixed new marker cell assumed. [Opposite-pocket diagonal](opposite-pocket-diagonal-state.md) narrow-right matching compensation in D_X: virtual w_M=q_Z+1,w_Z=−q_M at R; full state (b+1,b) parity excludes mouth even b=−1, both actual T/M orders, enlarged entry justified. Bilateral t>0 box Z=it,T=u(1+it) gives both proper actual rectangle aspect faces u=1,t≠1. No common face component or strictly decreasing label. Lead/Gauss and independent auditor passed.

**Exact shallow-angle early terminal record model.** [69-vertex varying polygon](local-terminal-record-shallow-angle.md) has unique actual early terminal radial record, fixed positive side, ratios r/d=10, X_in/d=1/2, X_out/d=1.4, T/d=2, all exact paired/virtual labels, yet θ=2 arctan h→0. Four exact rational samples and [Euclid's continuum critical-polynomial audit](local-terminal-shallow-angle-audit.md) verify all edge pairs throughout the parameter range. Python regression pending. Not a fixed curve or original odd global continuation; reject uniform positive lower angle bound from local geometry only. Six scalar Lean parity, tangent and winding-label identities added; CI pending. Four-role batch: other roles not run. Next use compact positive connected S' continuation on the actual surviving fold or actual compensating label/faces on the same degree selection. C4/ROOT OPEN.

**Fixed-curve nested terminal-record obstruction.** [Exact nested early modules](nested-terminal-shallow-angle.md) use depth \(\eta=1/1000,\lambda=10^{-8}\), separated terminal rays, observer-free inner/outer half-plane substitutions and a larger supporting hull. [Late-arm relocation and alternating splice](nested-terminal-both-arms.md) preserve the exact full paired and virtual labels, put genuine unique radial records alternately in each arm of ONE fixed Jordan curve and yield angle \(2\arctan(1/(20+i))\to0\) with positive shrinking side \(1000\lambda^i\). Independent Euclid continuum critical-polynomial and winding audit passed for both templates; finite rational nested regression pending. Not square-free, not the actual connected degree carrier; rejects any uniform bound obtained solely from the local pointwise record/angle/winding constraints even on one curve at shrinking scales.

**Same-base vertical bracket through outside-strip continuation.** [Vertical bracket](outside-strip-vertical-bracket.md) inserts the complete odd lower vertical D marker J and protected C marks M on RY, N on RJ; same actual base YZ and right vertex Y, simultaneous short and long actual legs at positive size. Complete marked products and proper S' release on compact outside interval preserve both inequalities on ONE component meeting the three prior faces. Full virtual-zero refinement also gives both new triangles all-zero observer labels, with unequal rectangle predictions on PZ straddling actual P. Simple rotated role swap instead gives (a,0,b), not the favorable narrow/wide order. M and N remain distinct, so no equality or fourth contact; h=0 outside truncation still not globally clopen. Retain original selection, not arbitrary choice of a first crossing.

**Opposite-pocket recurrence, not descent.** [Exact AFTER-M rectangle return](opposite-pocket-reflected-recurrence.md) recovers original positive-order labels (BEFORE-M does not). Reflection with boundary reversal and exchange of X/Z swaps a,b, flips signed degree and inverts aspect; both leg floors persist on reflected support even when one old cell adjoins P. Favorable outer levels fail exactly at old b=1. Two reflections restore state, so no decreasing invariant. Nonmatching q can cross wide thresholds toward zero (conditional magnitude reduction) or away, and arbitrary recut does not preserve original connected carrier. Lead/Gauss and independent auditor checked. Six additional scalar Lean declarations pending CI; no geometric degree formalization. Four-role batch Lead/Euclid/Gauss/auditor; other roles not run. Next: use full original signed degree of vertical bracket or compensation recurrence to obtain overlapping actual mark components, not a loop of label swaps, and address the general starting-model and joint-degree gaps. C4/ROOT OPEN.

**Common-diagonal Thales bracket and exact local failure.** [Thales-quarter extension](outside-strip-thales-bracket.md) derives virtual prefix p(R)=b from the COMPLETE all-zero vertical M fiber (splitting at P), then inserts odd actual C marks K and Lc on opposite quarters of diameter PY with lower g protection. Both actual right triangles on SAME diagonal PY have exact positive-order n=(0,a,b), right vertex middle, opposite aspect inequalities and complementary unequal rectangle predictions straddling actual Z. Same compact positive three-face outside-strip component; no global recut, no equality. Euclid derived, Gauss and adversarial auditor passed. [73-vertex exact vertical model](exact-outside-strip-countermodel.md) realizes ALL original paired labels, h=0, Phi=-π, extra L,Q,V,U and all-zero M/N; strict selected R clearance >0.09 side; unequal rectangle predictions opposite inside/outside. [Quadratic-field Thales addendum](exact-outside-strip-thales-countermodel.md) realizes K,Lc nonzero labels on this SAME polygon, Q_K interior q=(0,0,1), Q_Lc exterior q=n=(0,-1,1). Neither prediction actual. Exact BigInt signs including adjacency audited; Python regression pending. These are pointwise examples, not square-free curves or original odd selected continuation. No local sign/label combination here forces R contact.

**Marked label descent can cancel after forgetting the bit.** [Toward-zero marked L1 descent and scalar countertable](marked-descent-cancellation.md) uses common original pair (h or 1-h), proper all-gap compact product and three-support exclusion to retain a narrow endpoint in each odd refined new triangle. IF exterior compensation moves a wide label toward zero, second complete threshold gives replacement 1-B, positive L1=2B-2 or reverse L1=2B-1, both strict. Abstract fixed-gap table B=2 has both descended bits odd but opposite signed masses in identical full new n/q, projected bare zero. No Jordan realization, no universal descent or preservation of the original component. Gauss and independent auditor passed. Six scalar Lean identities and both new exact regression tests pending CI. Four-role batch Lead/Euclid/Gauss/auditor; other roles not run. Next test proper release of rectangle aspect at an odd fixed support endpoint of the actual outside-strip family, with R-contact compactification and inherited labels; then attempt to continue the actual contact locus through unit aspect, rather than only the ambient family. Still need general starting-model and original joint geometric degree. C4/ROOT OPEN.

**Positive actual rectangle contacts and exact reduced contact degree (conditional).** [Fixed-support endpoint aspect release](fixed-support-aspect-contact.md) starts from an odd complete fixed-P outside-strip half row, releases aspect, proves both leg floors, and gives one compact connected closure of predicted-rectangle roots meeting equal aspect and actual unequal rectangle contacts on BOTH sides. Not a connected actual contact locus. More powerful [fixed-S compensated min-contact row](fixed-S-marked-contact-degree.md) starts from earlier full odd W,h=0 row (before L,Q,V,S' insertion): replace singular Phi=-π by compensated actual outside prefix + hull mouth sweep +π, genuine at fourth contact; collar virtual prefix through contact, weak Xi/Xo at R, c=min(signed DX distance, two X gaps). Compact row rotation and c→0 yield odd exact marked contact faces separately f>0 and f<0. [Complete X-fiber reduction](fixed-S-reduced-contact-degree.md): c=δ_DX on positive roots; full virtual state at R via embedded disk crosscut at any aspect and outside P, includes α; complete inner/outer ray fibers each odd without clipping. Eliminate both X factors at δ=ε, homotope reduced δ→0 with positive floors and genuine labels. [Graph-coordinate realization](actual-contact-graph-degree.md) converts signed distance to actual C parameter vector incidence with same local degree through topological homeomorphism, no derivative needed. Thus exact ODD reduced actual four-vertex rectangle degree on EACH aspect half, retaining T,W,h, compensated chord, fixed S and outside P. Not bare unmarked rectangle degree, no cross-aspect class.

**Sweep on actual contact locus.** [Actual contact support strip](actual-contact-support-strip.md) releases S' genuinely through F(S')=0 winding contrast F(T)=2πk. For each fixed unequal aspect SIGN there is one compact connected ACTUAL rectangle-contact component meeting S'=S and support endpoint faces P=A/B on both S' sides. Exact compensated-row redundancy at both supports (B-side exterior-prefix clipped-square identity) and full W scalar fiber allow conditional global proper recut with actual rectangle and two outer ray marks T,S' if odd endpoint differs across S' sides. Same endpoint signed contributions can cancel; no unconditional global recut, and no cross-aspect component. Lead, Euclid, Gauss and independent auditor checked previous contact reduction; Euclid independently passed full support-strip argument. Four-role batch (other six roles not run); four scalar Lean declarations and exact regressions pending CI.

**Common D-side support and C-order correction (conditional).** [D-side predicted transfer](actual-contact-D-side-parity.md) balances both actual contact halves against one full predicted square row at each support. Exactly one common odd support A or B for both signs. [C-side repair](actual-contact-C-side-parity.md) allows both actual chronological orders using exterior compensation; reversed virtual zero is exactly genuine complementary winding G=1, protecting global recut from support escape and remote-marker collapse. [Complete C-side ray fibers](actual-contact-C-ray-fibers.md) give predicted zero-level parities 1 at A and 0 at B using pocket-indicator times winding-state parity. Both reversed charges equal correct C-side B charge modulo two. If common D endpoint is B, differing C endpoint or odd reversed row gives proper global recut for each aspect sign separately. Marker level m=k gives odd A-fiber; if k is neither 0 nor 1 both orders have nonzero actual labels. No actual aspect crossing. Exceptional unit winding and common support A remain. Lead, Euclid, Gauss and auditor independently developed and cross-reviewed the transfers; the other six roles did not run. The [exact 103-vertex ghost approach](C-side-wrong-order-ghost.md) realizes the reversed chronology at positive unequal aspect with all virtual/genuine labels on a continuing interior prediction; no square exclusion or odd carrier. Rational regression included. Scalar Lean implications pending CI; geometric degree conditional paper only. Next attack exceptional unit winding and actual contact across unit aspect; general starting-model and original joint degree still open. C4/ROOT OPEN.

**Actual rectangle projection and support angle release (conditional).** [Complete C-contact marker removal](actual-C-marker-elimination.md) uses both chronological sectors at actual R: unit full C fiber removes S', then W/h and T complete unit support fibers. Odd bare actual rectangle row at A on each nonzero aspect sign with old labels, R C and Y/Z D; globally proper via p/r partial-collapse floors and common S whole collapse, odd directed-gap recut. Recovers [global proper rectangle aspects](global-proper-rectangle-aspects.md) via current favorable two-pocket route. [Ordered pair ghost](ordered-C-pair-ghost.md) exact 65-vertex example k=1 wrong-prefix m1, correct-tail m0. [Obtuse shape release](actual-support-obtuse-shape.md) clears theta=pi at even nonextreme supporting A: unequal opposite legs give Y a support observer with genuine nonzero p/r; equal legs collide Y=P while both complementary arcs contain remote marks. Compact shape box gives equal clopen degrees on both rectangle rays and obtuse rhombus ray; one compact connected positive actual parallelogram set at A. Earlier fixed-support nonacute fan now without unique exposure or strict separation, not actual rectangle-only passage. The [73-vertex acute escape](acute-angle-zero-escape.md) gives actual parallelograms with all exact labels and T, positive unequal legs and all four vertices distinct approaching a same-ray collinear wall; it defeats blanket acute compactness, not a global odd square-free class. Euclid, Gauss, independent auditor PASS; Lead integrates; other six roles not run. Three scalar Lean implications, exact regression pending CI. Next acute collinear label transfer and original collapse charge; unrestricted starting model and joint geometric degree open. C4/ROOT OPEN.
**Obtuse-wall geometry formalized (Lean).** [Opposite-ray trichotomy](opposite-ray-wall-trichotomy.md) machine-checks the `θ → π` case split of the conditional obtuse parallelogram release: legs `v = -t·u`, `t > 0`, give `Y` between `P` and `R` for `t < 1`, `Y = P` for `t = 1`, and `P` between `Y` and `R` for `t > 1`; a support functional nonnegative on both legs vanishes on both and on `u + v`, even at a nonextreme flat-face support. Same-ray acute wall provably has no betweenness/collapse, matching the exact acute escape regression. The genuine-label contradictions consuming each case and the degree argument remain paper-level; no cross-aspect connection or square forced. C4/ROOT OPEN.

**Support label obstruction formalized (Lean).** [Support winding label](support-winding-label.md) machine-checks the winding-label side of the short-leg trichotomy case: a loop avoiding an observer `Y` inside a closed half-plane whose boundary line passes through `Y` has argument change `0` about `Y` (`arg` is the continuous lift within the half-plane), and at the opposite-ray wall support on both legs puts `Y = P + u + v` on the supporting line, so the `t < 1` case cannot carry a genuine nonzero label `r` on any such loop. Sharpness: the full circle loop has change `2π`, so the half-plane hypothesis is essential. The label itself, its construction/nonvanishing, the arc-plus-chord loop hypotheses for an actual family, the `t > 1` label-`p` case (same obstruction, not yet packaged), the equal-leg collision case, and the degree argument remain paper-level. C4/ROOT OPEN.

**Obtuse wall exclusion packaged (Lean).** [Obtuse wall exclusion](obtuse-wall-exclusion.md) completes the `θ = π` wall packaging modulo explicit hypotheses: the long-leg `t > 1` case cannot carry a genuine nonzero label `p` about `Y` on a supporting-half-plane loop avoiding `Y` (same obstruction; it never used `t < 1`), the equal-leg `t = 1` case forces `Y = P` and is excluded by vertex distinctness or injective parametrization at distinct parameters alone, and `obtuse_wall_excluded` combines both paper routes. Sharpness: explicit `t = 2` circle loop has label `2π` without containment, and degenerate `t = 1` algebra is realizable. Label construction/nonvanishing, arc-plus-chord loop hypotheses, limiting arc-shrinking as `t → 1`, acute collinear label transfer, and the degree argument remain paper-level. C4/ROOT OPEN.

**Acute collinear label transfer formalized (Lean).** [Acute label transfer](acute-collinear-label-transfer.md) machine-checks why labels survive the acute same-ray wall instead of vanishing as at the obtuse wall: loop labels are quantized multiples of `2π` and constant along any observer path avoiding the loop (nonvanishing included), and at `v = t•u` the observer `Y = P+u+v` lies on neither leg chord and beyond both leg endpoints, so the `p`/`r` chords avoid their observer at the wall itself. Sharpness: circle label `2π` about the origin, `0` about an exterior observer — avoidance is essential, matching the 73-vertex acute escape, whose label persistence is now explained rather than excluded. Label construction/nonvanishing, actual-family avoidance in the selected odd class, degree, exceptional unit winding/common support, and general starting model remain paper-level. C4/ROOT OPEN.

**Exceptional unit winding / common support parity formalized (Lean).** [Exceptional unit winding](exceptional-unit-winding.md) machine-checks the scalar algebra of the D-side/C-side transfers: exactly one common odd D support for both aspect signs; ghost parity `g_A = g_B = e_B`, so common support A makes both ghosts even (no recut trigger) while a differing C endpoint makes both odd; wrong-order complementary winding `G = 1-k` at level `m=k` is nonzero iff `k ≠ 1`, so unit winding is genuinely exceptional and both sectors are protected exactly for `k ∉ {0,1}`; fiber levels `m=0` and `m=k` are unit for `k ≠ 0`. Sharpness/obstruction: an explicit abstract parity assignment satisfies every derived relation with common A, even ghosts, `k=1` and equal aspect-sign degrees, so parity algebra alone cannot force a global recut or actual contact across unit aspect — new geometric input is necessary. Degree balance, fiber parity, label construction, starting model remain paper. C4/ROOT OPEN.

**Pointwise obstructions to aspect joining.** [Four Thales prediction patterns](four-thales-prediction-patterns.md) modify only Y→Z in exact prior polygon, all original and Thales labels unchanged. Both inside, both matching exterior q=n in D pocket, either ordered inside/outside all exact. No forced sign pairing from pointwise geometry. [64-vertex actual wide-label family](actual-contact-disconnect.md) one connected restricted positive right triangle family, n=(0,-1,1) fixed and distinct adjacent protected cells; two isolated transverse rectangle contacts x=1200,2800 with opposite aspect; equal aspect x=2000 predicts strictly interior nonactual corner. Not full unrestricted/all-gap selected locus or square-free, but defeats inference from connected ambient family and nonzero true labels to connected contact locus. Next compare D-side actual endpoint degrees through a predicted aspect release (C-side wrong-order contact wall still needs control), and seek cross-aspect actual-contact charge from retained two outer levels k/0 and endpoint parity. No mere opposite signs or label swap. General starting-model and original joint geometric degree still open. C4/ROOT OPEN.

**Refined signed-prefix nonbinary.** [Exact 21-hit countermodel](refined-radial-prefix-countermodels.md) gives signed refined prefix -1 and reflected complement 2, full +1, signed q_P=+1 after endpoint moves, collar and twist, Q exterior. Independent auditor found, Lead recomputed exact winding table. Reject prior small-pattern binary bound. No global square-free or arbitrary-integer theorem. **Next target:** exploit genuine record-scale positive fans, exact favorable bracket and full selected degree to exclude shape winding/zero-net reconnection and force fourth contact. C4/ROOT OPEN.


**Team review and next question.** Lead and Gauss developed threshold products and actual projected bit; Erdős independently audited moving arc signs, arbitrary pair chart, local prefix factorization, complement bit and reverse incidence/compact clipping. Euclid reconciled the direct-C4 stack, retaining both research tracks, and is testing endpoint constraints. Next compare actual side/diagonal projections of the alternating quartet on ONE global carrier; exploit supporting-cut sectors or genuine marked/height bounds to exclude same-point collapse or match a positive-length pair, rather than independently select shrinking roots. Pursue nonzero projected all-gap charge for wide directed endpoints and eliminate narrow one-hot q with actual geometry beyond integer ladders. Lean scalar identities remain distinct from original geometric degree and noncollapse. ROOT OPEN.

**Equal-radius pivot.** The [two-arm continuation](pivot-passage.md) lets either free mark pass the pivot without losing separation. The signed slice has degree one over nine initial roots. A fourth contact follows from two comparisons of three radii, in particular from an incoming phase oscillation of at most 331 degrees or the separate 691 degree bound. The [actual alternating example](pivot-example.md) has a strictly interior prediction on an [entire component](pivot-detour.md). Its two opposite initial signs cancel there. Another component gives a positive square on the same curve. [Lean](../SquarePeg/PivotPassage.lean) checks the deductions from the lifted geometry and clopen degree data. Outward enclosures cover the [initial slice](../tests/test_pivot_seed.py) and [example](../tests/test_pivot_example.py). Next exclude the two angular exits under arbitrary completion. Local alternating signs alone cannot do this. The unrestricted conjecture remains open.

**Outward radial rises.** The [interior lift and winding argument](lifted-rise.md) works from a minimum of the lifted angle. Nonincrease at exactly plus and minus 90 degrees suffices, even with folds. A different test allows backward gains with a factor bound on just three ray offsets. With no backward quarter turn, only forward comparisons starting more than 315 degrees above the minimum are required. The [connected example](quarter-rise-example.md) shows that a strict gain at 90 degrees can actually occur with the prediction inside. [Lean](../SquarePeg/LiftedRise.lean) checks the scalar obstruction and the geometry after the winding hit. The [five seed roots](../tests/test_lifted_seed.py) and [moving example](../tests/test_quarter_rise.py) use separate interval tests. The degree and interior lift are paper arguments. The equal-radius pivot and its two sequences of quarter-turn comparisons are treated in the continuation above. The earlier large-gain alternative remains possible.

**Reversals on an incoming arc.** The [farthest-point argument](spiral-support-wall.md) removes pitch bounds for the prescribed 216 degree germ. On the incoming arc from a global radial maximum require nonincrease only for ordered lifted gaps of 90 to 180 degrees. Some comparisons are needed only in a specified annulus. A local degree argument extends this to the corresponding limiting untwisted phases. Moving both angular endpoints to where the third mark is exactly a quarter turn away makes this possible. A supporting point alone does not give the strict radial inequality for the inside prediction. Two alternative support comparisons and a bound on rapid decay apply separately. [Lean](../SquarePeg/SpiralSupportWall.lean) checks the radial identity, angle constraint and scalar implications. Integer tests cover the [support windows](../tests/test_spiral_support_wall.py) and [initial roots and decay threshold](../tests/test_wide_spiral.py). Degree and continuation remain paper arguments. Next exclude the forced outward rise at a face or at the farthest anchor. Unrestricted completions remain open.

**Transferring the marked height.** The [height argument](height-return.md) gives one connected family spanning 0.95 to 1.01 for the specified 216 degree spiral with the incoming arm exact to a support. A clopen selection of actual fourth contacts recovers strict nesting in the exit argument. Lifted chord order excludes the outer exit and a 405 degree comparison excludes the inner one. Weak nesting may occur on the crossing family. The [notched cap certificate](../tests/test_cap_height.py) instead keeps all three triangles strictly nested and crosses one with the middle index fixed. Reversing the order of the two inner radii is invalid. [Lean](../SquarePeg/MarkedHeight.lean) checks the abstract transfer and geometry from stated inputs. [Intervals](../tests/test_height_return.py) verify the start. The degree and winding arguments remain on paper. The entry above handles certain reversals by a separate support argument. Arbitrary completions and the unrestricted conjecture are open.

**Nested triples at one mark.** The [joint degree](nested-transport.md) rules out a square-free join without a 225 degree pair. The rise must use the shrinking radius ratio, B at the pivot, an exterior partner and a return across the open segment to that partner. A nested family supplies three actual fourth marks on parallel sides with ratios below, above and below one. [Examples](nested-examples.md) show why individual configurations are insufficient. [Lean](../SquarePeg/NestedTransport.lean) checks the abstract and geometric implications, and [integer intervals](../tests/test_nested_transport.py) verify the count. The degree arguments are on paper. The entry above on marked height resolves this under the stated restrictions on the incoming arc. The unrestricted case is open.

**Where cancellation must occur.** The [two-tip construction](spiral-cancellation.md) meets both excursion bounds and cancels every signed count. It has squares. Order still forces a square for finite mixtures of the 216, 243 and 252 degree models on regular pieces. A square-free arbitrary join would require connected transport of triangles of each partner sign, with two angular tests along an entire intervening arc. A failed test on each side before any further small-scale obstruction forces a connected crossing. The nested triple argument above narrows this obstruction. [Lean](../SquarePeg/SpiralCancellation.lean) checks the abstract transport, common interval and finite list facts. The geometry uses [interval lists](../tests/test_compensating_spiral.py), [first passage bounds](../tests/test_spiral_passage.py) and paper arguments. The arbitrary join remains open.

**Closing the 216-degree spiral.** The [three winding labels](spiral-closure.md) account for the previously missed diagonal crossings. Every finite nonempty mixture of the tested 144, 180 and 216 degree spiral tips with regular arcs and ordinary corners has a strict positive-size crossing. With a 216 degree tip the proof allows arbitrary continuous local graphs and local diameter turning constants below two elsewhere. [Signed counts](../tests/test_spiral_closure.py) and [barrier intervals](../tests/test_spiral_join.py) are computational. [Lean](../SquarePeg/SpiralClosure.lean) proves continuation from conserved counts and the geometric bounds. The degree construction and the extension to rough arcs are paper results. Section 6 gives a crossing with side above one fifth of the join clearance unless the join reaches a specified outer sector. A circular join admits the entire 85 to 100 degree angle interval. The two necessary conditions here are compatible as shown above. An arbitrary completion is still open.

**The two orientations at collapse.** The [new comparison](collapse-junction.md) detects a positive-size square by comparing clockwise and counterclockwise rhombi at a cutoff. [Interval tests](../tests/test_junction_spiral.py) exhibit both diagonal signs at matching sizes and odd local degree on square-free spiral arms, ruling out a purely local implication. A closed curve cannot account for its entire discrepancy by locally half-turn-symmetric sites. On a regular curve the proof treats finitely many asymptotically antipodal tips or finitely many 144-degree tips. For mixtures use the precise parity test in §5. The [winding calculation](../tests/test_junction_winding.py) gives different parities at 144 degrees. Reversing those tips to 216 degrees can reproduce the required discrepancy locally. [Lean](../SquarePeg/CollapseJunction.lean) checks geometric and sign identities. The global comparison, localization and the perturbed example are on paper. Next isolate the asymmetric contribution, particularly if the set of accumulation points is perfect, and test whether it can have odd total discrepancy on one Jordan boundary.

**Next test.** Force the excess h in the trapezoid formulas to vanish with base length bounded below. The two parameter values for the midpoint and perpendicularity tests are different. Find a loop of probe and label pairs with nonzero label winding that avoids the forced incidence, or exclude the alternative with the probe at X on an interval of offsets and analyze the remaining five distinct contacts. A change of probe can change all four witnesses. Investigate the equal-opposite-side boundary, where the two projected readings agree. Reaching it with one reading zero would force both. A sign change of each reading inside the strict inequality region cannot do that. At a narrow landing the outstanding case has arbitrarily small windows with both arms failing the graph test. Another option is to show that one bracket point is itself a chord start with the prescribed vector. A line segment between components of a translation intersection can miss that intersection in its interior. The [earlier polygon](opposite-arcs.md) also shows the risk of replacing exact chord matching by a coefficient average.

**Original family.** Keep the equality $|XZ|^2=2|YZ|^2$ while passing between the two strict side comparisons, or prove that the error direction admits a continuous real argument on every connected component at arbitrarily small positive fixed lengths under square exclusion. The explicit polygon in the note shows why merely covering all directions, even on a loop of noncollinear genuine contacts, does not suffice. The point used for the four-contact construction has not been identified with the earlier point for triangle pairs.

**Parallel route.** The [paired-depth results](paired-depths.md) give fixed shifts and equal-diagonal alternatives under a graph and angle-lift hypothesis. The task there is to control the remaining shift and obtain the midpoint and orthogonality conditions together. The [two index arguments](../research/2026-12-28-defect-sweep/index-transfer.md) use separate Lean declarations so the original index comparison and the construction of an inner lift can be checked independently.

## Earlier results and active branches

**Previously verified results.** Start with the [Lean proof guide](../research/c4-lean-continuation.md),
[nested sweeps and graph tips](../research/c4-nested-sweeps.md),
[height peaks and drops](../research/c4-height-peaks.md)
and [the trapezoid width test](../research/c4-trapezoid-width.md)
for passes 55–74 below. Every Jordan curve satisfying the stated local
projection, repeated-height, radial or peak conditions contains a square.
A separate square theorem uses local strips with width at most half
the diameter of each four-point set. For a
hypothetical unrestricted counterexample we have one connected
family with three shapes at every sufficiently small fixed first
side. There must also be one fixed point around which nested families
of ordered parallelograms meet simultaneous continuous size and shape
requests in every neighborhood. The remaining problem is to exclude stationary
collapse or force equal sides and right angles together at positive size.

This is the maintained dependency tree. A branch labeled blocked or refuted is retained to prevent repeated attempts at the same invalid implication.

**Goal:** Every continuous injective image of the circle in the plane contains four distinct vertices of a Euclidean square.

**New C4 results** · [Four triangles](#c4-g--four-triangles-in-one-connected-matching-december-20) · [Matched acute marks](#c4-g--opposite-signs-at-a-common-acute-endpoint-december-20) · [Reflected pairs](#c4-g--reflection-and-inversion-at-equal-legs-december-20) · [Same right vertex](#c4-g--a-common-right-vertex-and-two-segment-contacts-december-20) · [Axial contacts](#c4-g--two-orders-of-contacts-on-the-missing-diagonal-december-20) · [Farthest points](#c4-g--farthest-points-on-complementary-arcs-december-19) · [Both radial orders](#c4-g--both-radial-orders-on-one-family-december-19) · [Exact radial retreats](#c4-g--exact-radial-retreats-december-19) · [Paired contacts](#c4-g--paired-contacts-on-a-single-family-december-19) · [Shared limits](#c4-g--shared-limits-and-diagonal-marks-december-16) · [Support and access](#c4-g--direct-support-and-access-tests-december-16) · [Exact crossing sums](#c4-g--exact-crossing-sums-and-ten-ordered-contacts-december-16) · [Equal-depth returns](#c4-g--two-returns-at-one-support-depth-december-16) · [Exterior barrier](#c4-g--a-connected-exterior-barrier-december-16) · [Support winding](#c4-g--both-orders-on-one-support-gap-december-16) · [Kites and a support gap](#c4-g--kites-and-a-support-gap-december-16) · [Nested disks](#c4-g--nested-disks-and-centered-chords-december-16) · [Ordered kite](#c4-g--an-ordered-kite-on-every-jordan-curve-december-16) · [Perpendicular pairs](#c4-g--perpendicular-pairs-on-one-exact-carrier-december-16) · [Fixed chords and changing the base](#c4-g--fixed-chords-and-changing-the-base-december-16) · [Three equal sides and moving probes](#c4-g--three-equal-sides-and-moving-probes-december-16) · [Ordered contacts across the exchange length](#c4-g--ordered-contacts-across-the-exchange-length-december-16) · [Matching the sides of one triangle](#c4-g--matching-the-sides-of-one-triangle-december-16) · [Opposite tests and marked diagonals](#c4-g--opposite-tests-and-marked-diagonals-december-16) · [Long genuine contacts and the spiral test](#c4-g--long-genuine-contacts-december-16) · [First-hit length (December 16)](#c4-g--first-hit-length-december-16) · [Accumulating changes of label](#c4-g--accumulating-changes-of-label-december-15) · [Moving terminal anchors](#c4-g--moving-terminal-anchors-december-15) · [Nested acute endpoints](#c4-g--nested-acute-endpoints-december-15) · [One diagonal region across scales](#c4-g--one-diagonal-region-across-scales-december-15) · [Actual signs at matched scales](#c4-g--actual-signs-at-matched-scales-december-15) · [Four strict tests at one vertex](#c4-g--four-strict-tests-at-one-vertex-december-15) · [Local parity and protected contacts](#c4-g--local-parity-and-protected-contacts-december-15) · [Paired marks](#c4-g--connected-pairs-on-the-full-marked-level-december-15)

**Active objective (C4, fixed):** On the same hypothetical square-free Jordan curve, force common midpoint on an actual equal perpendicular pair with positive length, or a scale-sensitive contradiction to concentration. Use the global protected midpoint constraint and genuine connector/turnaround geometry. C4a/C4b/C4c and all prior branches remain available. Do not substitute unrelated conditional certificates for this missing implication.

## December 28 — finite transfers, three supporting right angles and stationary collapse

[Proof, limitations and next objective](protected-transfers.md) · [Main Lean theorem](../SquarePeg/ProtectedTransfers.lean) · [Finite moves](../SquarePeg/FiniteTransfers.lean) · [Prescribed angles](../SquarePeg/PrescribedTransfers.lean) · [Signed transfers](../SquarePeg/SignedTransfers.lean)

**Geometric result.** [Two short arcs](../SquarePeg/ThreeMarks.lean) cover every parameter missed by a connected family spanning the chosen gap band. With the external winding input, [three supporting right angles force a square](../SquarePeg/ThreeSupports.lean). The [quadrant exclusion](../SquarePeg/RightAngleSupport.lean) works at each vertex independently. This includes Jordan curves contained in a nonobtuse triangle that pass through its three vertices.

**Proved in Lean.** Under square exclusion and essential winding, localize the phase to one open component of simultaneous interior readings. For every sufficiently negative tilt a gap carries a jump of that localized phase. Two genuine third contacts bound a passage within this component. Its balanced reading can be reached from a common pair by a bounded number of single-mark moves with a common positive side and interior margin. The same component handles continuous angle requests on compact families. A separate signed-flow theorem bounds the number of directed steps in a finite network with two boundary vertices.

**On paper.** A finite incidence graph links a nonzero original gap to an essential component. In a compact cylinder homotopy, signed edge jumps give a finite path through the dual graph after cancellation. On the full cylinder a locally finite construction produces a route leaving every compact band. By varying the requested angle near the ends and using the disk barriers for short triangles, one may choose a route whose two tails each converge to a point. These points can differ. Nested compact crossings at a limiting axis yield one connected exact three-contact family covering every base parameter except possibly two, in the union of the two roles. Compact subsets away from those exceptions have a common positive side bound. The unmodified local transfer rule can revisit a gap. Arbitrary choices of transfers are not proved to terminate.

**Next objective.** Use the two exact three-contact families in the closure of the same component to force a fourth contact at positive size or exclude their remaining collapse possibilities. The number of steps and the clearance can depend on the band. The two positive readings can be equal without either vanishing. C4 and ROOT remain open.

**Review.** The lead developed component selection, finite moves and the full-cylinder argument and integrated the proofs. Three parallel reviewers examined nested gaps, local corner geometry and global winding, then reviewed the motion bounds, signed flow, component degree and limits. Two checked the nested coverage argument independently. The winding and local reviewers formalized the two-arc and right-angle lemmas respectively. The remaining team roles were combined. No separate ten-person review ran. The paper uses the external winding input and the earlier disk barrier argument.

## December 28 — selecting a support gap and transferring the jump

[Proof and exact examples](slanted-selection.md) · [Selection](../SquarePeg/UniformSelection.lean) · [Inside interval](../SquarePeg/InsideInterval.lean) · [Excursion](../SquarePeg/SlantedExcursion.lean) · [Transfer](../SquarePeg/GapTransfer.lean)

**Lean.** The original Extended hypotheses fail even on a circle. Under square exclusion and the explicit essential winding input, every sufficiently negative tilt has a selected gap with opposite third contacts bounding one interval of simultaneous interior readings. A common positive length bound holds throughout these gaps. For signed distance a second positive bound separates the two contact positions. The same interior point must violate the excursion test at both gap ends. This gives a square theorem under geometric confinement. Changing the anchor until the row loses its jump forces a new jump on a side or a square in the product.

**Exact tests and paper results.** The eleven-vertex example defeats the strategy of taking all admissible constant tilts and looking for a square on a selected gap. The transferred jump leads to a square on a different gap. The paper argument gives side at least 176 for Jordan parametrizations within two coordinate units of that polygon. The winding theorem, interpretation of the polygonal computations, and perturbation step are outside Lean.

**Paper continuation.** Finitely many gaps have the required diameter. One fixed gap works for every sufficiently negative tilt and nearby ordinary anchors. Moving along the upper hull to any available contact strictly before the right face forces either an excursion for that contact or transfer to another recessed arc. At 45 degrees a gap confined between its endpoint heights must transfer if this terminal contact exists.

**Open.** Prove an escape for the transferred intervals on arbitrary Jordan curves or rule out repeated transfers and approach to coincident anchors. Neither the choice of a terminal row without a jump nor termination follows from the selection theorem.

**Review.** The lead integrated the angular lift, geometric bounds, transfer and perturbation argument. Euclid and Gauss independently developed the tilted supports. Erdős checked the orientation and sharp-end obstruction, supplied the hexagon and formalized the circle exclusion. Euclid formalized the support escape criterion. Separate scale and geometry reviewers supplied the common scale, inside intervals and eleven-vertex obstruction. Degree, connector, turn, cusp and scale tasks were shared in batches. No separate Ramanujan assignment ran. This stage used the PR 268 source at 869838df. The general conjecture remains open.

## December 28 — joining the lower and upper motions

[Main proof, computation and next problem](joined-motions.md) · [Connected family in Lean](../SquarePeg/JoinedContacts.lean) · [Changing the shape](../research/2026-12-28-defect-sweep/rectangle-motions.md) · [Tilting the base](../research/2026-12-28-defect-sweep/tilted-expansion.md)

**Lean.** From a common winding jump and the separated paths and expansion rule in Oblique.Setup, either a square is located in the product or a single compact connected family of four genuine contacts stays uniformly separated and reaches exits on opposite sides of the starting anchor. The two diagonal midpoints can stay apart on this whole family. A separate stability lemma transfers relative corner bounds to small Lipschitz displacements.

**Reaching zero.** The [extended arc theorem](../SquarePeg/ExtendedContacts.lean) in Lean lets the mark leave the original gap. A uniform horizontal separation and two terminal height bounds force a square when the initial jump persists. The extension only needs to avoid the cut at the starting anchor to retain the old jump. The two-sided extension through both horizontal exits is a paper application of join_motions. An [exact ten-stage path](../tests/test_joined_path.py) on the nonagon passes from the lower exit through the shared anchor and upper exit, crosses the support endpoint, and reaches zero overhang with all six distances greater than 14.

**Exact obstruction.** A [nonagon](../tests/test_full_support_gap.py) has paired winding changes of 1 and 0. All squares avoid its closed recessed arc. The [minimum total overhang](../tests/test_overhang_minimum.py) is 33/85 on each motion in the enlarged fixed-coordinate search. [Midpoint bounds](../tests/test_gap_ratio.py) and [corner error bounds](../tests/test_gap_errors.py) apply at all scales even with the other three marks free on the curve. Both exits can be horizontal.

**Paper.** A local inverse matrix test forces a square of side greater than 17 on the complementary arc, even under small continuous perturbations of the three relevant portions. A separate parity argument transfers three genuine vertices to the complementary arc unless the gap satisfies three strict span inequalities. Neither implication guarantees four contacts for arbitrary complementary arcs. The rectangle and tilted families use additional degree arguments on paper.

**Objective.** Determine how to obtain extended arcs retaining the jump, horizontal separation and terminal heights, or exclude the alternatives when these requirements fail. A second direction is returning the missing corner from the exterior pocket. An argument that requires any one square vertex to stay on this gap from its local data alone is ruled out. C4 and ROOT remain open.

**Review.** The lead formalized the two-motion and stability proofs, developed the unrestricted error bounds and the complementary square calculation, and reviewed the geometric arguments. Erdős supplied the nonagon, its overhang minima and the exit-type inequalities, and checked the rectangle proof and support geometry. Euclid supplied the rectangle proof and reviewed the tilt. Gauss developed the tilt and the complementary parity transfer. Degree, Connector, Scale, Turn and Cusp duties were combined. There was no separate Ramanujan or ten-person review.

## December 28 — moving the support vertex

[Method, proof and exact examples](moving-vertex.md) · [Choosing separated arcs](../research/2026-12-28-defect-sweep/horizontal-record.md) · [Lean theorem](../SquarePeg/HorizontalBases.lean) · [Upper motion](../SquarePeg/UpperSweep.lean)

**Verified in Lean.** Given an initial change of the lifted corner phase, a motion with the remaining three edges avoiding the cut gives an actual square. For a downward motion satisfying the stated boundary conditions and positive separation, either a square occurs in the selected half of the product or both genuine triangle types persist individually to horizontal bases on compact connected sets. A separate sufficient condition gives a square for motion to a highest point with strictly shorter rightward chords. The upper continuation test only imposes boundary signs where its level is positive.

**Paper input and open step.** A support gap with one nonzero winding comes from the earlier signed side argument under square exclusion. A record near the lower endpoint protects the downward motion if the curve is lowest there. This geometric selection is on paper. The two third contacts can be in disjoint families. The upper argument still permits returns of the moving arc into the heights of the gap and long horizontal chords to the right. Exclude these alternatives together using global square exclusion, or obtain the common midpoint elsewhere. C4 and ROOT remain open.

**Four actual contacts.** The [horizontal deformation](../research/2026-12-28-defect-sweep/horizontal-expansion.md) uses three-dimensional degree on paper to reach a connected family with fixed positive separation and prescribed divisions of the overhang. Lean checks the normalized algebra and the lower bound on all six distances. Gauss checked the boundary sum and endpoint limits independently. The existence proof still needs formalization. The paper argument leaves the total overhang positive under square exclusion.

**Exact failures.** The [support polygon](../tests/test_support_escape.py) has a winding jump yet no square at its initial vertex. The [hexagon](../tests/test_horizontal_hexagon.py) satisfies the downward hypotheses and excludes every completing square in that product. Both have a square on another part of the curve.

**Review.** The lead proved the cut, level, contact and upper-motion implications in Lean, checked the examples and reviewed the endpoint geometry. Euclid developed the horizontal descent and bottom record. Gauss checked the endpoint record and explored deformation of the two remaining corners. Erdős checked the level argument, suggested the variable-level continuation and supplied the hexagon. Degree, Connector, Scale, Turn and Cusp duties were combined. No separate Ramanujan or full ten-role review ran.

## December 28 — keeping all six distances positive

[Proof and Lean scope](midpoint-margin.md) · [Support gaps](../research/2026-12-28-defect-sweep/support-gap.md) · [Common rectangle](../research/2026-12-28-defect-sweep/anchor.md) · [All-spacing example](../research/2026-12-28-defect-sweep/spacing-counterexample.md)

**Verified in Lean.** At any sufficiently small positive threshold a, a hypothetical counterexample has an optimal coefficient b>1 for the bound |K|≤a+b|F|. A maximizing configuration has all six distances at least a/2. The coefficient decreases strictly with a. Separately, for any given point there are equal positive perpendicular chords with equidistant midpoints. The scalar test permits a shared endpoint. The optimal configuration and the scalar test need not coincide.

**Paper argument.** A degree changing sign under exchange of supporting contacts would have to jump at a missing segment of the convex hull boundary. A direction-dependent correction of the level equation forces a trapezoid based on the gap's recessed arc and a fixed opposite maximum. The short base has a positive lower bound on this one gap. The proof still needs zero overhang there, or a contradiction to the degree jump. Opposite tangential signs can occur at different base points. Separate direction sweeps, even at every small spacing, can shrink on one Jordan curve.

**Team review.** The lead formalized the margin, optimization and scalar chord arguments and developed the final sheared comparison in the support note. Gauss handled the degree and support jumps. Euclid checked the connection to centered configurations. Erdős supplied the descent idea, the all-spacing example and an independent sign and shear review. The lead checked the connected-set and counterexample calculations. Scale, Turn, Cusp and Connector duties were combined for this follow-up. There was no separate ten-person review. The degree and anchor arguments are on paper. C4 and ROOT remain open.

## December 28 — connected midpoint directions and index transfer

[Geometry, proof and limitation](defect-sweep.md) · [Transfer](../research/2026-12-28-defect-sweep/index-transfer.md) · [Mixed means](../research/2026-12-28-defect-sweep/mixed-depths.md)

**New in Lean.** Under square exclusion, every sufficiently small fixed spacing has a connected family of genuine equal perpendicular diagonal pairs answering continuous requests for the midpoint direction in each fixed closed sector away from the collision cone. At sector parameter −1, the same family realizes all divisions of the two overhangs, including right angles at either end and the earlier trapezoid. The circle alternative uses just continuity and injectivity. The graph branch now transfers the normalized index to the inner chart at one third scale. The three-placement theorem needs only the outer lift and its remaining profile and smooth failure premises. The mixed secant theorem starts from opposite signs at roots of the same return map.

**Open.** Find a zero of the midpoint displacement at positive scale. One designated family can traverse every direction at a fixed nonzero distance. The mixed mountain pass and connected negative family are paper arguments. Test the reflected secant bound at a balanced point against the full index-one hypotheses, since the cone alone permits a product of eight. Deriving the initial graph inputs for a general Jordan curve remains open. Neither C4 nor ROOT is closed.

**Team review.** The lead handled integration and the Lean sector, template and secant arguments. Gauss covered Degree and proved the Lean transfer. Euclid covered Connector and developed the mixed argument. Ramanujan covered Scale, proposed the angular approach and reviewed the mixed proof. Erdős covered Turn and Cusp, checked the new arguments and gave the rotating-offset example. Roles were combined under the concurrency limit. No independent referee or separate ten-person review is claimed.

## December 29 — successive bracketing of opposite families

[Proof and review](../research/2026-12-29-successive-brackets.md) · [One step](../SquarePeg/NestedEntry.lean) · [Preserving the anchor interval](../SquarePeg/NestedDrop.lean) · [Excluding uniform collapse](../SquarePeg/NestedSmall.lean) · [Common marks and square](../SquarePeg/NestedDescent.lean)

**Lean result.** On one calibrated curve with `ChartData`, suppose compact connected families of genuine triangles alternate between complementary F and E types. In each step both families stay on one side of a cut in the first acute mark. At the cut, two second marks of the next family strictly bracket one of the current family. The wall and side may vary. An infinite chain forces the two closures of marked pairs to meet at a gap strictly between zero and one. This gives a square of positive size. A fixed range of first marks with positive width and an initial gap bound below one also give a finite stopping bound when there is no common pair. The proof needs strict missing signs in each family. The signs need not alternate.

**Next objective.** The earlier conditional transport theorem supplies one step under its hypotheses, outside the return barrier. Prove that a hypothetical counterexample permits continuation from the previous outer family, or exclude the terminal case geometrically. New unrelated pairs on smaller arcs do not suffice. The local graph example in the note demonstrates this failure. No infinite chain has been extracted from an arbitrary Jordan curve. C4 and ROOT remain open.

## December 28 — fixed shifts and equal diagonals

[Proof and review](../research/2026-12-28-paired-depths-intervals.md) · [Fixed shift](../SquarePeg/PairedDepthsForcedPassage.lean) · [Equal diagonals](../SquarePeg/PairedDepthsBalancedFamily.lean) · [Local branch comparison](../SquarePeg/PairedDepthsTipAxis.lean)

**Lean progress.** With the outer lift, cone profiles and primitives, a single fixed shift carries a passage covering all continuous share requests. A separate alternative gives either equal diagonals with negative dot product at a positive inner placement or a connected equal-diagonal family reaching the inner and outer equations separately at nonzero shift. At a balanced witness in that family one square condition still fails. The action ordering between stationary endpoints is strict. Zero action at the reference marks does not establish zero action on the passage.

**Next objective.** Control variation of the shift to force midpoint coincidence and orthogonality together at positive size. The connected family in the second alternative avoids simultaneous gap zeros. On the global side, the corrected strip, supporting-ray estimates and index-zero comparison still need to be joined into a localization proof. Neither the universal winding inputs nor a positive-index chart for an arbitrary Jordan curve are established here.

## December 28 — exact contacts with prescribed shares

[Proof and review](../research/2026-12-28-paired-depths-shares.md) · [Ordered flow](../SquarePeg/PairedDepthsFlowODE.lean) · [Two simultaneous tests](../SquarePeg/PairedDepthsOuterTrace.lean) · [Shared outer marks](../SquarePeg/PairedDepthsSharePair.lean) · [Stationary continuation](../SquarePeg/PairedDepthsStationary.lean) · [Local arm tests](../SquarePeg/PairedDepthsLocalSquare.lean)

**Lean progress.** Under the same positive outer index hypothesis, each arm violates four local tests on every neighborhood of the tip. A common positive band supports every continuous angular rule on the two outer marks and every allowed action request on the triple. For fixed action request, either one connected set of exact contacts joins the two endpoint shares or two different retreats use identical outer marks in separate classes. Each exact zero-action hit also yields a connected family with both gap equations zero across a nontrivial interval of shifts.

**Next objective.** Couple the exact contacts to the equal drops. Establish a continuation that forces opposite residual signs while preserving both equations. Local shift continuation has a single sign. A clopen split alone does not give opposite argument sheets. A continuous angular rule need not admit a continuous flow, so the proof takes a compact limit of physical placements for Lipschitz approximations. The general curve still needs a nonzero chart or another global argument. C4 and ROOT remain open.

## December 28 — forced paired cuts and exact action

[Lean checkpoint](paired-depths.md) · [Finite-grid proof and team review](../research/2026-12-28-paired-depths-grid.md) · [Index transfer](../SquarePeg/PairedDepthsTransfer.lean) · [Common cutoffs](../SquarePeg/PairedDepthsForcedCuts.lean) · [Action family](../SquarePeg/PairedDepthsExactTrace.lean) · [Same-shift consequence](../SquarePeg/PairedDepthsFixedShift.lean)

**Lean progress.** For continuous cone profiles with primitives, one outer `CornerLift` on a chart of size L now gives the inner lift, every smooth failure and `PairedCuts` through any positive T with 12T ≤ L. The proof uses a finite cubical Euler bound and cancellation on the selected top face. The independent inner and smooth-failure inputs of the preceding checkpoint have been discharged. The Jordan-to-outer-lift implication remains open in Lean.

**Same placement.** A compact connected family at positive depths reaches both the upper cutoff and exact zero action. The points may differ. The family keeps the inner equation, positive outer gap and maximum-depth contact rule. At the zero-action point, an earlier stationary placement with both gap equations has precisely the same signed shift. The two changes there are nonzero opposites.

**Next objective.** Couple the equal drops and stationary placements while keeping the actual graph marks. A connected family with both gap equations spanning opposite signs of the left change would suffice. Matching the shift, summing the two changes, or interpolating on the two negative segments does not preserve the individual zero equations. The three-stationary-point lemma needs an additional ordered pair on opposite inner angle sheets. General C4 and ROOT remain open.

## December 28 — connected equal drops and separated exits

[Lean checkpoint and hypotheses](paired-depths.md) · [Index calculation](../SquarePeg/PairedDepthsOuterIndex.lean) · [Equal drops](../SquarePeg/PairedDepthsDiagonal.lean) · [Cutoff multiplicity](../SquarePeg/PairedDepthsSwitch.lean) · [Square criterion](../SquarePeg/PairedDepthsCut.lean)

Lean now excludes every outer index except zero and one. With the outer lift the two diagonal equal-drop equations occur on one compact connected set. Under both lifts and the smooth failure hypotheses, a smaller shared cutoff has two positive exits and a negative placement. The smooth limit is formalized. At that checkpoint the global nonzero index, transfer to the inner chart and topological production of smooth failures were still pending. The continuation above establishes the latter two.

The next objective is to force a fourth contact at positive size. Independent witnesses at the same cutoff cannot justify an intermediate-value argument. Even the positive witnesses can lie in separate components of the nonnegative inner locus within a band. The grid and suspension lemmas are ingredients for the index transfer. C4 and ROOT remain open.

**Team review.** Lead integrated the Lean proofs. Connector developed the negative family and reviewed the first contact lemmas. Euclid developed the bent comparison, checked by Turn and Erdős. Turn reviewed the contact rule and band separation. Degree and Gauss examined the index argument, Scale checked compactness, and Cusp and Ramanujan explored folded arms and the general width approach. Their topological extensions remain on paper. The index transfer and finite grid continuation received additional internal review in the next pass.

## December 27 — paired depths, shared variation and Codex handoff

[Overview](paired-depths.md) · [Full research notes](../research/2026-12-27-paired-depths/README.md) · [Team handoff](codex-c4-handoff-2026-12-27-paired-depths.md)

Separate local route under supporting-ray and conical graph assumptions. The 22 new Lean modules certify the analytic/component implications, including joint low points and cumulative variation from the explicit `PairedCuts` premise. The paper derivation of this premise uses the nonzero sector degree, a lifted level count, a deformation to the larger depth and a clamped gradient index. The next checkpoint proves the local paired-cut implication with a finite-grid argument. The four earlier graph tests remain paper-level square criteria supported by the scalar Lean estimates. The already verified local projection, sector, peak/drop and width theorems on main remain independent.

- The common-cut premise yields cumulative falls greater than (√2−1)T and rises greater than ((√5−1)/2)T for both arms combined, at every small depth T, through the continuous variation budget. Lean verifies `forced_falls` and `forced_rises`.
- Paper-level: the outer, inner and mixed depth degree transfers impose restrictions on past records and future minima. Their witnesses can differ from common-cut exits.
- Failed shortcut: simultaneous low means can occur on two square-free monotone local arcs without the true placement equations. An exact zero also does not follow from independent cancelling residuals or iterating a single return.
- **Next target:** audit the paper bridge and force a single positive-size placement with both residuals zero using the actual shared geometry and the equal-drop contacts. Compare the older `ProfileSteps.Leads`, `PeakSquare` and `DropIntegral` constraints under a justified parameter correspondence. Keep the original C4 objective in force. Neither ROOT nor C4 is solved.

## December 27 — connected angular sweep and common dilation

[Overview](arc-return-angular-sweep.md) · [Research notes](../research/2026-12-27-arc-return/README.md)

New formal branch in the existing C4 research tree. The two mathematical winding inputs (positive interior winding and essential half-gap residual loop) remain explicit hypotheses in Lean. ROOT and the protected midpoint obligation remain open.

- `moving_angles` gives one compact connected family realizing a connected parameter space of prescribed turns and interior centers with fixed positive residual ratio.
- `forced_motion` requires one compact connected interior corner image to stay beyond √5 r, reach (1+√2)r and have diameter at least r/√10. `square_of_small_regions` turns its absence into an existence criterion.
- `scaled_carrier` and `common_scales` force simultaneous contacts at scales below and above 1. `scaled_swap` verifies the inverse scaling algebra.
- `square_of_slit` handles metric bounds for the thin slit-annulus example. This resolves the earlier obstruction that the boundary-ray test alone could not detect.
- Paper-level: one inward component realizes all centers, angles and ratios via ordinary degree; tangent chords are necessary off at most one line; short radial returns constrain exceptional centers.
- Failed shortcut: scale hits below and above 1 do not imply a hit at 1. The two-peak example satisfies both fixed-angle signed degree tests at a single origin but contains no square on those slices. It has a square elsewhere, and the motion criterion detects it. Keep this example separate from a conjecture counterexample.

**Next target.** Use actual interior membership and the all-center connected family to exclude disconnected contact branches while maintaining distinct base vertices, or obtain the protected midpoint contradiction on a positive scale. Do not treat the paper degree and tangency arguments as Lean-verified. See [Lean audit](../scripts/lean/ArcReturnChecks.lean) for the named certified implications.

## Active midpoint route — proof to completion (December 15, local time)

This is the current short dependency path to ROOT. The original
C4-A/B/C/G research tree below remains intact as the fallback and
source of geometric constraints.

```text
ROOT: every Jordan curve contains a positive-size square [OPEN]
  ├─ Positive exact exchange length e and carrier [Lean, PR #241 merged]
  ├─ Same-carrier equal perpendicular chords [Lean, PR #241 merged]
  ├─ Four genuine marks in strict order, offset sector sweep
  │    [Lean, ordered kite and real chord degree]
  ├─ Nested diameter disks, including a centered pair [Lean]
  │    The two lengths may differ on this family.
  ├─ One extreme vertex, one support gap and a family of strict kites
  │    [paper under square exclusion, Lean depth bounds]
  │    The right-angle contacts need not share the same diagonal.
  ├─ Square criterion: E=iD, D≠0, B+C=M+Q
  │    [Lean, PR #242 merged]
  ├─ All-carrier positive-scale mismatch bound under square exclusion
  │    [Lean, PR #242 merged]
  ├─ FIXED-CARRIER winding ⇒ zero midpoint offset [REFUTED, PR #241]
  └─ ACTIVE GLOBAL GEOMETRIC OBLIGATION [OPEN]
       ├─ Force arbitrarily small normalized midpoint mismatch
       │    on one positive-scale slice of actual orthogonal equal chords
       │    OR prove a protected centered-pair length reversal.
       ├─ Obtain exact common midpoint and positive equal diagonals.
       │    [algebra/compactness finish once actual geometry is supplied]
       └─ Contradict square exclusion → C4 closed → ROOT proved [NOT REACHED]
```

[Protected midpoint note](../research/2026-12-15-c4-protected-midpoint.md)
and [Lean module](../SquarePeg/ProtectedMidpoint.lean) record the
global necessary constraint precisely. With p=(QM,CB),
D=M−Q, E=B−C and z=(B+C−M−Q)/D, square exclusion implies:
for every δ>0 there exists η(γ,δ)>0 such that every actual ordered pair
with E=iD and |D|≥δ has |z|≥η(γ,δ). This holds across ALL carriers,
including pairs not on any selected carrier. The bound depends on
the fixed curve and the floor, and need not survive δ→0.

**Next research priority:** use genuine global Jordan contacts and
all existing constraints to contradict this protected gap, or establish
a sign reversal of the length comparison in one connected family of
centered perpendicular chord pairs with positive lengths. Neither is
proved. Do not infer a zero from winding alone, combine pairs from
different families, assume a path exists in a continuum, or allow a
sequence of increasingly small chords to substitute for a fixed
positive scale. No completion percentage is asserted.

**Centered-component dichotomy (December 23).** The centered
perpendicular configuration space `Config γ c` (ordered diagonals
`(Z, V, W)`, `W = r·iV`, `r > 0`, `‖V‖, ‖W‖ ≥ c`), its imbalance
`δ = ‖W‖ − ‖V‖`, and the quarter-turn step `τ(Z,V,W) = (Z,W,−V)` are
now formalized in [`CenteredComponent.lean`](../SquarePeg/CenteredComponent.lean)
with a research note at
[`research/2026-12-23-c4-centered-component-dichotomy.md`](../research/2026-12-23-c4-centered-component-dichotomy.md).
Lean: a connected subset of `Config γ c` containing both signs of
`δ` — in particular one containing a point and its `τ`-step, e.g. a
`τ`-invariant component — contains a square
(`square_of_sign_reversal`, `square_of_step_mem_connected`);
`Config γ c` is nonempty at some positive floor with both signs
realized unless a square exists (`square_or_both_signs`); and under
square exclusion `Config γ c` splits into the two relatively open
sign classes exchanged by `τ`, so no component is `τ`-invariant
(`sign_partition_of_no_square`). Failed shortcut recorded: component
invariance for the centered locus is exactly as strong as the square
it would produce and cannot come from `(Config, τ, δ)` topology
alone (two-point and two-circle abstract models satisfy all formal
properties with no zero; direction winding/`τ²`-invariance do not
exclude the partition). Applying `invariant_continuum`/`quarter_pairs`
to the centered locus is circular — their zero hypothesis for
`f = δ` is the desired square. Breaking the partition requires
global Jordan input (endpoint cyclic order, center/endpoint degree,
or realizing the Dec 19–20 conditional hypotheses). C4/ROOT remain
OPEN; this sharpens route (2) to: a connected `S ⊆ Config γ c`
meeting both signs, proved from Jordan geometry, not formalism.

**Endpoint order (December 23).** Endpoint cyclic order on
`Config γ c` is now formalized in
[`EndpointOrder.lean`](../SquarePeg/EndpointOrder.lean): the four
endpoints are pairwise distinct at a positive floor
(`endpoints_distinct`), their parameters under `γ` are unique, and
the orientation-determinant separation product `orderSign` is
continuous and nonzero on `Config γ c`
(`continuousOn_orderSign`, `orderSign_ne_zero`). Hence alternating
(interleaved) versus folded order is clopen in `Config γ c` and
constant on connected subsets (`isClopen_alternating`,
`alternating_iff_of_connected`), and the quarter-turn preserves
each coarse order type (`alternating_step_iff`,
`folded_step_iff`, via the separation-product identity
`orient_prod_mul_normSq`). Payoff is conditional only: an
alternating connected family with both imbalance signs contains a
square, but under square exclusion no connected subset contains a
point and its step even in the alternating locus
(`not_connected_step_of_no_square`), so order type alone does not
connect the sign classes. Both imbalance signs already occur
inside each order locus from a single configuration of that type
(`alternating_both_signs_or_square`,
`folded_both_signs_or_square`), and under square exclusion
`Config γ c` is the union of the four order-type × sign classes
with `τ` swapping sign classes inside each order locus
(`order_sign_partition_of_no_square`): the missing ingredient is
a fixed-floor connection, not the signs. Correction recorded: split endpoints on
the two diameter arcs do **not** imply alternating order (same
relative order on both arcs gives folded `ABB'A'`, and the
point-level hypotheses at `q = 0, t = 0` admit folded examples);
whether the `Sweep`-selected centered pair is alternating is open
and would need a family-level argument. Missing input unchanged:
a fixed-floor connection between the sign classes, e.g. a
degree/parity theorem in the alternating locus that excludes the
exchanged pair of components. C4/ROOT remain OPEN.

**Alternating parity/degree (December 23, third pass).** The
parity/degree candidates in the alternating locus are now sorted
in [`AlternatingParity.lean`](../SquarePeg/AlternatingParity.lean).
Lean conditionals: an odd finite branch family of disjoint
connected subsets of the alternating locus permuted by `τ`
contains a square (`square_of_odd_branch_family`, permutation
order dividing `4`), so under square exclusion branch counts are
even; and an additive clopen index on the alternating locus,
nonzero in total and vanishing on either strict sign class,
forces a square (`square_of_additive_index`, via
`LocalDegree.hits_all_closed`). Kills, also in Lean: direction
fiber parity is even unconditionally (`even_card_direction_fiber`,
`τ²` fixed-point-free on `diagDir⁴` fibers), and the abstract
two-circle countermodel is formalized (`Countermodel`), satisfying
direction degree one on each sign class, `τ⁴=id`, imbalance
negation with no zero, even branch count, and vanishing of every
additive index vanishing on the sign classes. Survey result: no
Emch/Nielsen parity theorem exists in the repo;
`QuarterSelector.invariant_continuum` applied to the alternating
locus is circular (its zero hypothesis contains `δ`),
`DegreeComponent`/`RecutPhase` indices and `AlternatingWord`'s
odd crossing count are assumed, not constructed, and
`DirectedChordDegree`'s `m=±1` alone is refuted by the
countermodel. The odd branch count and the additive index remain
open hypotheses for continuous curves (degeneration escapes
`c→0`, ratio `→0,∞`, folded/colliding boundary); the strongest
realized alternative is the offset-sector dichotomy
(`OrderedPerpendicular.center_or_sector`), whose exclusion still
needs a `CyclicMarks`⇔`Alternating` bridge and a Jordan
separation argument; the weakest surviving parity hypothesis is a
`τ`-invariant mod-2 cycle of odd direction degree in the
diameter-floored compactification allowing flat rhombi
(`H_cyc` in the research note). C4/ROOT remain OPEN.

**H_cyc conditional (December 23, fourth pass).** The weakest
surviving parity hypothesis is now formalized in
[`FlatCycle.lean`](../SquarePeg/FlatCycle.lean). The
diameter-floored compactification `FlatConfig γ d`
(`max ‖V‖ ‖W‖ ≥ d`, polynomial perpendicularity, flat rhombi
allowed) is compact and `τ`-invariant, contains `Config γ d`,
and its flat boundary is never alternating
(`not_alternating_of_flat_boundary`), so `H_cyc` is stated on
all of `FlatConfig`, with no alternating restriction. Flat
`δ=0` is a genuine square (`‖V‖=‖W‖≥d>0`,
`square_of_flat_imbalance_eq_zero`), so under square exclusion
imbalance sign is constant along loops and homotopies through
`FlatConfig`, flat boundary included; the direction
`(V−iW)/‖V−iW‖` is nonvanishing there and rotates by `i` under
`τ`. Winding parity is formalized as nonexistence of a
continuous square-root lift (`OddWinding`): homotopy invariant
(`oddWinding_homotopy`, clopen/correction argument as in
`RelativePhase.essential_homotopy`), unchanged by constant
rotation, identity loop odd (`oddWinding_id`). `HCyc γ hd`
asserts finitely many loops in `FlatConfig γ d` permuted up to
homotopy by `τ` with odd total direction winding parity, and
`square_of_hcyc` proves it implies a centered square, by
pairing odd-winding positive loops with odd-winding negative
loops. `H_cyc` is not vacuous (`hcyc_unit_circle`) and its
oddness is essential (countermodel loops are each odd,
exchanged, total even). Realizability for arbitrary continuous
`γ` is OPEN and would imply Toeplitz; it needs Jordan input
seeing the curve beyond direction/order/sign, with flat escape
allowed but point escape excluded. C4/ROOT remain OPEN.

**Offset-sector exclusion (December 23, fifth pass): FALSE.**
[`OffsetSector.lean`](../SquarePeg/OffsetSector.lean) settles the
sector alternative of `Perpendicular.center_or_sector`. Bridge:
`CyclicMarks m p` (`m = ±1`) is equivalent to the pair-level
alternating condition `pairOrderSign p < 0`
(`pairAlternating_iff_exists_cyclicMarks`), the second orient factor
records the prescribed orientation `m`
(`cyclicMarks_orient_signs`, `pairAlternating_cyclicMarks_of_sign`),
and under centeredness the centered `orderSign` equals
`pairOrderSign` exactly (`orderSign_centered_eq_pairOrderSign`), with
a centered perpendicular pair at common length `e` landing in
`Config γ (e/2)` at imbalance zero (`centered_perp_mem_config`).
Confinement: diagonal intersection in the kite frame is equivalent
to `|re w| ≤ 1 ∧ |im w| ≤ 1` (`diagonalsIntersect_iff`), but
alternating endpoints on a general Jordan curve do not imply it
(concave quadrilateral at `w = 2`, diagonals disjoint); it needs
convexity/clean-chord hypotheses.  Where it holds, confinement plus
sector plus protected gap only confines offsets to
a compact sector annulus `η ≤ ‖w‖`, `0 < re w ≤ 1`, `‖w‖² < 2` under
square exclusion (`sector_family_confined`); sector points with
intersecting diagonals and `w ≠ 0` exist
(`sector_point_not_excluded`). Decisive kill: on the exact carrier
of the smooth two-mode curve `γ(w) = w + εw²`, `0 < 2‖ε‖ < 1`, every
perpendicular pair has offset modulus exactly `2‖ε‖ > 0`
(`antipodal_offset`), so the centered alternative is impossible and
the sector sweep must occur at constant offset modulus
(`sector_realized_twoMode`, `sector_exclusion_false_twoMode`).
Sector exclusion is therefore false in general — not merely
unproved — and no argument from the dichotomy hypotheses alone
(equal length, perpendicularity, cyclic order, sweep, Jordan
confinement) can close C4 this way. Conditional payoffs recorded:
exclusion for a family would force a square
(`square_of_sector_exclusion`), under square exclusion the sector
must occur on the exact carrier (`sector_of_no_square`), and
arbitrarily small offsets at fixed scale force a square
(`square_of_sector_small_offsets`, route (1)); that smallness, or a
parity/degree input across carriers/scales, is the missing global
content. Do not retry sector exclusion. C4/ROOT remain OPEN.

**H_cyc from Nielsen/Fung rhombi (December 23, sixth pass): breaks
at selection, τ-permutation, and oddness.**
[`PrescribedDirectionCycle.lean`](../SquarePeg/PrescribedDirectionCycle.lean)
measures the distance from classical prescribed-direction theorems
to `H_cyc`; Nielsen/Fung are not formalized and appear only as
labelled hypotheses. Nielsen (Geom. Dedicata 54 (1995), 245–254):
any simple closed curve, any line, inscribed rhombus with two
sides parallel to the line, cyclic order agreeing, diameters
bounded away from zero uniformly in the line — side direction
(unoriented), alternating, uniform diameter floor, but no ratio
control, selection, or parity. Fung (arXiv:2010.05101; Geom. Dedicata 215 (2021), 421–441): rhombus of
angle `θ` (diagonals at `θ`, `θ+π/2`) for an open interval of
angles, all angles if no special corner, and angle `θ` if no
special corner of angle `θ`; no uniform floor, selection, or
parity. Fung-type existence at fixed floor is exactly `flatDir`
surjectivity on `FlatConfig γ d`
(`prescribedFlatDirection_iff_surjective`), which the two-circle
countermodel shows cannot give odd total parity. Nielsen side
direction is the wrong angle: side vectors satisfy
`(‖V‖+‖W‖)(V∓W) = dirVec p · (‖V‖∓i‖W‖)`
(`sideVecMinus_identity`, `sideVecPlus_identity`), so side
direction differs from `flatDir` by the unknown
`∓arctan(‖W‖/‖V‖)`. Exact extra inputs formalized:
`DirectionBranchFamily` (finite continuous direction-parametrized
branches, `step`-permuted up to homotopy, odd count) implies
`H_cyc` and a square (`hcyc_of_directionBranchFamily`); a single
continuous selection with fiber homotopy
`LoopHomotopic (stepLoop s) (z ↦ s (i·z))` implies `H_cyc`
(`hcyc_of_selection_fiber_homotopy`); pointwise
`step (s u) = s (i·u)` is square-strength
(`imbalance_selection_quarter_turn`). Nielsen/Fung, even as black
boxes, provide none of selection, τ-permutation, or oddness.
C4/ROOT remain OPEN.

**Nielsen mountain-climbing branch structure (December 23,
seventh pass): fiberwise connectedness only; connected family
insufficient.** [`NielsenFamily.lean`](../SquarePeg/NielsenFamily.lean)
investigates whether Nielsen's mountain-climbing proof supplies
branch structure over the line direction. It does not: for fixed
line, equal-height synchronization of the two arcs between
extreme points plus an equal-width/ratio argument gives a
path/continuum of parallelograms joining two degenerate ends
(ratio surjecting onto `(0, ∞)`), in parallelogram space, not in
`FlatConfig γ d` except at the rhombus point; over the line
direction every choice is noncanonical and polygonal
approximation destroys coherence, leaving only a compact
solution set projecting surjectively to the direction circle
(upper hemicontinuity). Even granting the strongest hope, a
connected side-surjective family `ConnectedNielsenFamily`
(labelled hypothesis), route (2) does not close: imbalance sign
is constant on connected subsets of `FlatConfig γ d` under
square exclusion (`imbalance_pos_iff_of_mem_connected`), a
connected family meeting its quarter-turn image already
contains a square (`square_of_connected_step_mem`), and the
two-circle countermodel carries a connected side-surjective
family with constant ratio decoration `r = 2` and constant
positive imbalance (`countermodel_nielsen_family`). Positive
correction: the side-angle distortion does not hurt loop
parity — normalized side direction is `flatDir` times a
correction in the closed quarter arc with explicit continuous
square root `(1+q)/‖1+q‖`, so side winding parity equals
`flatDir` winding parity (`oddWinding_sideDirLoopMinus_iff`).
Exact extra input in side form: `SideBranchFamily` (finite
continuous branches over the oriented side-direction circle,
`step`-permuted up to homotopy, odd count) implies `H_cyc` and
a square (`hcyc_of_sideBranchFamily`). Sharp positive
conditional: literal `RP¹`-periodic Nielsen selection (side
direction squaring to the parameter, branch switching allowed)
forces a square (`square_of_nielsen_rp1_selection`, half-plane
winding argument); oriented selection exists in the
countermodel, so period `π` versus `2π` is exactly the parity
obstruction. Mountain climbing supplies none of branches over
the line, finiteness, permutation, oddness, or an `RP¹`
section. Sources and verified-vs-reconstructed
distinctions are in the research note. C4/ROOT remain OPEN.

**Realizing Dec 19–20 C4-G hypotheses (December 23, eighth
pass): inventory + boundary facts; realization still open.**
[`C4Realization.lean`](../SquarePeg/C4Realization.lean) audits
the nine Dec 19–20 families (neutral two-limit, axial,
encounter/mirror, unit-pair transport/nesting): every input
bundle is supplied, never constructed from an arbitrary Jordan
curve in the repo. Charts (`Sectors`+`Calibrated`) are paper
Schoenflies and Lean-missing in general, but are now constructed
explicitly for the unit circle (`unitCircleSectors`,
`unitCircleCalibrated`, lift `1/2 + arg(1-Z/X)/(2π)`), isolating
the Jordan-separation formalization gap. The two-limit,
encounter-ends, axial-limit and interior-parent inputs are
collapse/concentration data: false on the circle, two-mode and
any `C¹` curve, unproved under square-freeness; in particular
interior parents are empty on the circle
(`parents_empty_unitCircle`, prediction always on the circle).
`NoExtra`/`Only`/`¬Separates` are selection properties with
structured failure branches; `Only` is proved not obtainable by
shrinking the family (`only_not_by_shrinking`, triple wall
crossing arc). Positive step: the short-return barrier forces a
genuine diagonal contact at scale `≤1/√2`
(`separates_diagonal_contact`), giving a quartet-or-diagonal-contact
dichotomy (`quartet_or_diagonal_contact`) linking transport to
the axial contact type; it does not exclude the barrier.
None of the Dec 19–20 hypotheses is circular/square-equivalent;
the core remains selector-state extraction (family in correct
state with both limits, or unit encounter + interior parents)
plus failure-branch case analysis. C4/ROOT remain OPEN.

**Diagonal contact upgraded to continuum + label dichotomy
(December 23, ninth pass): parity/degree blocked.**
[`DiagonalContact.lean`](../SquarePeg/DiagonalContact.lean)
re-exposes what `separates_diagonal_contact` sampled away: the
barrier `K` is already a compact connected continuum of
four-type contacts (`separates_contact_continuum`), contacts
occur at every radius in an interval `[m,M]`, `0<m`
(`separates_norm_interval`), every test path `0→i` meets a
contact (`separates_path_contact`), and segment contacts have
attained extremal parameters, so no `t→0` escape for a fixed
barrier (`separates_segment_contact_extremal`).  Segment-contact
parity is not forced by `Blocks`+compact+connected: one chord
blocks and meets the segment once, two joined chords block and
meet it exactly twice (`blocks_contact_parity_not_forced`,
abstract models, not `Return`-realized).  Under `UnitPair`
endpoint values the four closed-arc label sets are compact and
cover `K`; under `NoExtra` direct labels are disjoint and swap
labels are disjoint, since a direct--direct interface is a
quarter-turn pair `γ y' = i·γ y`.  Connectedness gives the
selector-state dichotomy (`separates_label_dichotomy`): either
`K` carries a single label, or a direct--swap interface
unwinds to a reflection relation between testing-arc points.
Parent-producing interfaces are exactly those `NoExtra` kills,
so this is a named case split of the barrier branch, not
descent, not `H_cyc`, and not a square.  Also: either the
barrier attains unit norm or it has returns in every direction
(`separates_bearing_surjective_or_unit`); no winding number is
forced.  C4/ROOT remain OPEN.

**Single-label / reflection branches exploited (December 23,
tenth pass): both consistent dead ends as stated, exact extra
inputs named.** [`LabelBranches.lean`](../SquarePeg/LabelBranches.lean)
tests the dichotomy branches against `Only`, opposite wing
signs, and `NoExtra`.  Single label: the barrier is exactly
the image of a compact parameter interval inside one open
testing arc, curve norm `≤1/√2` throughout
(`single_label_arcA_interval` and siblings) — a constant
selector state, not a family of triples.  The label attaches
one wing sign; the opposite sign lives on the other arc and
is untouched, so opposite-signs forces no interface.
`Only` gets nothing: a pivot-`d` parent with first coordinate
in a testing arc is exactly the quarter-turn pair `NoExtra`
forbids (`no_pivot_parent_left`).  Constant sub-unit barrier
norm is impossible in any single label (bearing surjectivity
+ equal norms would force that pair); radius variation is
the escape.  The payoff input would be a negative prediction
height `ρ(P·γ y₀)` on the arc, forcing prediction contacts
`P·γ y ∈ range γ` on both sides — three corners of a square
whose fourth corner `NoExtra` excludes
(`prediction_contact_left`); no sign control on `ρ(P·γ y)`
is currently available.  Reflection branch: pairs plus arc
endpoints form isosceles trapezoids with parallel sides,
cross-arc pairs are automatically distinct, same-arc pairs
distinct or axis-fixed, and `NoExtra` excludes exactly the
quarter-turn upgrade; no parent triple, descent, or square,
and pairs cannot compose (a same-arc plus cross-arc partner
would give the forbidden quarter-turn pair), so interface
pairs form a partial matching.  Correction to the ninth-pass
statement: the same-arc
reflection existentials are vacuous — each testing arc joins
a point to its reflection and crosses the reflection axis
with no barrier at all (`reflection_left_axis_exists`,
`reflection_right_axis_exists`).  The interface content is
the interface point and its norm bound `‖γ y‖≤1/√2`,
recorded in the strengthened `separates_label_dichotomy'`
(single-label branch = no direct--swap interface, with
direct/swap traces disjoint).  Swap-invariance of `K` would
make every single-label point an interface point
(`reflection_of_swap_invariant_single_label`); it is not
known.  Abstract `Blocks` label models with abstract `Only`
and opposite wing signs realize both branches
(`label_branches_consistent`, not `Return`-realized), so
excluding either branch needs genuine curve/package
structure: prediction-height sign control, swap-invariance,
radius control, or the kite-to-parent bridge.  Route (2),
C4, and ROOT remain OPEN.

**Kite-to-parent bridge (December 23, eleventh pass): vertex
bridge impossible, conditional contact bridge exact.**
[`KiteParent.lean`](../SquarePeg/KiteParent.lean) states the
ordered kite in the parent parametrization (`OrderedKiteReal`:
marks `d<x<y<z<d+1`, frame `Z-V, Z+(s-i)V, Z+V, Z+(s+i)V`,
offset `s≥0`; no repo adapter converts the `Circle → ℂ` kite
plus a `Sectors` bundle into this form).  None of the four
adjacent-vertex triples in parent parameter order is a parent
triple (`kite_not_parent_adjacent` and rotations): in each
rotation the parent equation forces `s=0`
(`kite_adjacent_equation_imp_offset_zero`), and then the
predicted fourth corner is the remaining kite vertex on the
curve, so `ρ(prediction)=0`, violating strict interiority.
At `s>0` the equation already fails (two-mode sector kite at
slope zero); at `s=0` the prediction is on the curve (unit
circle, where `Parents` is empty).  The conditional bridge is
a prediction-leg contact with interior fourth corner
(`parents_singleton_of_prediction_contact`), produced by a
prediction-height sign change along an arc given contact-order
and fourth-corner-interiority hypotheses
(`parents_singleton_of_prediction_height_sign_change`) —
neither supplied by kite/sector data, which controls offset
direction, not prediction height.  A continuous path of parent
triples is a `Parents` family (`parents_range_of_continuous`),
and `UnitPair` assembles from exactly its defining data
(`unitPair_of_parent_family`): feeding `Only`/descent/quartet
still requires two wall parents at a common pivot in unit
normalization inside one preconnected family, plus charts and
`Only`/`NoExtra`.  A singleton contact does not feed them.
Route (2), C4, and ROOT remain OPEN.

**NoExtra/Only failure as descent (December 24, twelfth pass):
conditional, naive forms killed.**
[`FailureDescent.lean`](../SquarePeg/FailureDescent.lean)
characterizes failure exactly (`noExtra_failure_iff`: extra
quarter-turn contact on a wing; `only_failure_iff`: extra
pivot-`d` triple).  The branches overlap: an extra triple with
first coordinate in `(b,A.r)` or second in `(A.c,s)` is itself
a `NoExtra` failure, and under `NoExtra` an extra triple is
forced into side gaps or straddling
(`extra_triple_location_of_noExtra`,
`extra_triple_cases_of_noExtra`: left cluster, straddling,
middle gap `A.r<x<y<A.c`, right cluster).  Repackaging it as a
wall parent strictly expands the left testing arc
(`extra_triple_interval_expands`) and `Only` fails for every
choice of two wall parents from the three in the full family
(`only_failure_loop`) — anti-descent and a loop, not a smaller
instance.  A failure contact is a parent triple only with
parameter order and interior prediction as exact extra
hypotheses (`parentTriple_of_noExtra_failure_left/right`);
prediction on the curve is a square
(`square_of_contact_prediction_mem`), so under square
exclusion prediction-height sign is the missing input.
Enlarging `T` by a new parent triple preserves `Parents`
exactly under a closure condition
(`parents_insert_of_mem_closure`,
`mem_closure_of_parents_insert`): failure does not manufacture
preconnectedness.  Clear-subinterval descent is dead: on the
unit circle `Clear` fails on every interval, both wings
(`not_clear_unitCircle_left/right`).  Leg descent is exactly
the extra hypothesis `‖γ x‖<1` (`extra_triple_leg_norms`;
wall legs are unit), and real-valued measures without a floor
do not terminate (`exists_strictAnti_pos`).  Surviving
conditional: failure contact + order + interior prediction +
closure in `T` gives an enlarged parent family with `Only`
failing at a named triple.  Route (2), C4, and ROOT remain
OPEN.

**Extremal-contact dichotomy (December 24, thirteenth pass):
conditional, uniform bound and positive height killed at
contact level.**  [`ExtremalContact.lean`](../SquarePeg/ExtremalContact.lean)
defines the closed wing contact sets (endpoints included, unit
scale) and proves compactness and attained minimal scale
(`isCompact_contactSet`, `exists_min_contactSet`).  The
dichotomy that holds (`extremal_contact_dichotomy`, comparing
both wings): either some wing has an interior contact of leg
`<1` that is leg-minimal among contacts on both wings, or
every contact on both wings has leg `≥1`.  The second branch
includes `NoExtra` itself
(`noExtra_imp_all_contacts_ge_one`), so extremality cannot
contradict it; the first branch is the leg-descent scale
hypothesis plus minimality decoration, not descent.  No
uniform gap `σ≤1-δ` and no `σ≤1/√2`: on the unit circle
every parameter is a contact of scale exactly `1`
(`contactSet_unitCircle`, `no_uniform_scale_gap`), and
prediction height there is `1-√2<0` at every contact
(`height_unitCircle_neg`), so positive height at the
extremal point is false from contact data alone (no
`UnitPair` on the circle; whether the `σ≥1` branch is
consistent with a full package plus square exclusion remains
open).  Partner parameter is unique in the open period
(`exists_unique_partner_left`), avoids the wall marks at
small leg (`partner_avoids_marks_left`), and order is correct
or reversed with partner left of `A.c` (`partner_order_left`)
-- extremality does not decide which, since a partner in a
non-wing arc is invisible to contact minimality.  Height
trichotomy at an interior contact
(`leftContact_height_trichotomy`): positive height gives a
parent triple exactly when order is correct, zero height is
a square, negative height gives flanking prediction contacts
with no scale comparison to the contact scale (prediction
contacts are not quarter-turn contacts).  Under square
exclusion height is nonzero (`height_ne_zero_of_no_square`);
its sign remains the missing input.  Route (2), C4, and ROOT
remain OPEN.

**Path/arc structure on T (December 24, fourteenth pass):
conditional, path structure alone killed.**
[`ParentPath.lean`](../SquarePeg/ParentPath.lean) defines the
parent locus and proves it is relatively open in the closed
equation set (`parentLocus_eq_open_inter_closed`: order and
prediction interiority are open, the parent equation is the
only closed condition), and that all two-coordinate
projections are injective on the locus
(`locus_eq_of_fst_pivot_eq`, `locus_eq_of_snd_pivot_eq`,
`locus_eq_of_fst_snd_eq`); in particular the wall slice is
the graph of an injective partial function in both
coordinates (`wall_eq_of_fst_eq`, `wall_eq_of_snd_eq`), so an
extra wall triple has both coordinates distinct from both
wall parents (`extra_wall_coords_ne`).  None of this excludes
a separating extra wall triple.  Path structure alone does
not yield an `Only` subfamily: the sine arc
`t ↦ (t, 0, sin πt)`, `t ∈ [0,2]`, is path-connected, indeed
an injective arc, with three-point finite wall slice
(`arcFamily_pathConnected`, `arcFamily_wall`,
`arcFamily_wall_finite`), yet every preconnected subfamily
containing both wall parents contains the extra triple, so
`Only` fails for it (`arcFamily_no_only_subfamily`).
Finiteness of the wall slice and of wall crossings therefore
do not suffice either.  What does suffice is an adjacent pair
of wall crossings: a path in `T` from the left wall parent to
the right one whose interior never returns to the wall gives
`Only` on its range and hence the common leaning half without
assuming `Only` for `T` (`only_of_clean_path`,
`common_of_clean_path`, `common_of_adjacent_crossings`).
Sharply, an `Only` subfamily exists iff the two wall parents
remain connected after deleting every other wall point
(`exists_only_iff_connectedComponent`), and one off-wall
component with both parents in its closure already suffices
(`exists_only_of_component_closure`); that connectivity, or
sign coherence of one half (strictly weaker than `Only`), is
the exact statement geometry must supply.  Whether a genuine `Parents` family
can realize the separating-arc pattern, and whether adjacent
crossings can be produced from Jordan geometry, remain open;
`γ` is only continuous, so no implicit-function path
structure is available at singular points.  Route (2), C4,
and ROOT remain OPEN.

**Wall-slice compactness (December 24, fifteenth pass):
conditional, infimum-forcing killed as a formalism.**
[`WallSlice.lean`](../SquarePeg/WallSlice.lean) proves the
closure of the wall locus at pivot `d` is compact
(`isCompact_closure_wallLocus`) inside the closed wall set
(non-strict order, parent equation, nonnegative prediction
height), and classifies every closed-wall point exactly
(`wallClosure_classification`): total collapse
`γ x = γ y = γ d` at height zero, a genuine centered square
(height zero with nonzero leg:
`square_of_wallClosure_height_eq_zero`), or a genuine parent
triple (positive height forces strict order by calibration:
`parentTriple_of_wallClosure_height_pos`).  Hence a wall
sequence with prediction height tending to zero
subsequentially converges to a square or to collapse
(`square_or_collapse_of_height_tendsto_zero`), and a leg
floor (`square_of_height_tendsto_zero_of_leg_floor`) or
parameter separation from pivot and period end
(`square_of_height_tendsto_zero_of_separation`) excludes
collapse and gives the square, bypassing descent and `Only`
*if* height infimum zero is supplied.  Height floor and leg
floor are equivalent up to square
(`exists_leg_floor_of_height_floor`,
`height_floor_or_square_of_leg_floor`): under square
exclusion, height infimum zero on the wall locus is exactly
leg collapse, and the positive-infimum branch is a protected
slice with closure inside the parent locus.  But compactness
does not force infimum zero: a finite wall locus has a
positive height floor (`exists_height_floor_of_finite`), and
`height_floor_or_square_or_collapse` leaves all three
branches open.  Forcing infimum zero for every `UnitPair`
family would refute `Only` existence itself, since an `Only`
subfamily has two-point wall slice with positive minimum
height; collapse is local at the pivot (square-corner model,
paper-level; impossible at a `C¹` regular pivot, and `γ` is
only continuous in the package).  Whether the full package
plus square exclusion forces infimum zero for a maximal
family, or collapse can coexist with both wall parents,
remains open.  Route (2), C4, and ROOT remain OPEN.

**Collapse exclusion from global UnitPair topology (December 24, sixteenth pass):
conditional; `Only` excludes collapse in `T`, not global collapse.**
[`CollapseExclusion.lean`](../SquarePeg/CollapseExclusion.lean) proves both
wall parents have unit leg, so under `Only` every wall triple of `T` has leg
exactly `1` (`only_wall_leg_eq_one`); a height-zero sequence in `T` then
gives a square (`square_of_height_tendsto_zero_of_only`) and a collapse
sequence in `T` refutes `Only` (`not_only_of_collapse_sequence`).  Collapse
in the global wall locus is different: it eventually leaves every `Only`
family (`collapse_eventually_not_mem_of_only`), so `Only` for `T` alone does
not exclude global collapse.  Collapse parameters have exactly three modes
(`collapse_parameter_modes`: left, wrap, right), the wrap mode eventually
straddles the marks (`wrap_collapse_eventually_straddling`), the region
compatible with `NoExtra`, and maximality of `T` in the parent locus
includes rather than excludes a collapse sequence in the same component
(`maximal_family_contains_collapse`: the component is a maximal `UnitPair`
family, and collapse inside it refutes `Only` for it).  Collapse forces a
quarter-turn tangent direction at the pivot (`collapse_tangent_direction`),
so a nonzero derivative at the pivot is a sufficient extra hypothesis
(`no_collapse_of_hasDerivAt`, via slope-direction limits at both period
ends); the square-corner model (paper-level, sectors bundle not
constructed) shows that hypothesis does real work.  An explicit deformed polygon (paper-level; sectors bundle not constructed)
realizes global collapse with `UnitPair + NoExtra + Only`, failing only
square exclusion, so package topology alone cannot exclude collapse.
Whether global collapse coexists with square exclusion remains open; any
exclusion argument must use square exclusion or regularity essentially.
Route (2), C4, and ROOT remain OPEN.

**Wall-deletion connectivity or sign coherence (December 24, seventeenth
pass): conditional; sign coherence is the exact input, killed as a
formalism.** [`SignCoherence.lean`](../SquarePeg/SignCoherence.lean) pins
sign coherence of one half, `SignCoherent T d` (one closed pivot half of
`T` preconnected), as exactly what `Nested.common` consumes:
`common_of_signCoherent` gives the full common leaning-half conclusion
bypassing `Only`, and `Only` implies sign coherence
(`signCoherent_of_only`), strictly — the `sin²` arc is sign-coherent with
no `Only` subfamily (`signFamilySq_signCoherent`,
`signFamilySq_no_only_subfamily`). The exact hypothesis needed is weaker
still, half-subfamily existence (`common_of_halfSubfamily`), implied by
both sign coherence and `Only`-subfamily existence
(`halfSubfamily_of_signCoherent`, `halfSubfamily_of_onlySubfamily`) and
implying neither; the two are incomparable sufficient conditions. But
sign coherence does not follow from the formalized constraints on `T`:
the sine arc `t ↦ (7/20+t/20, 11/20+t/20, sin(πt)/4)` is path-connected,
satisfies parent order throughout (`signFamily_order`), has injective
two-coordinate projections and a three-point wall slice
(`signFamily_wall`), yet both halves are disconnected
(`signFamily_not_signCoherent`) and no `Only` subfamily exists, so
wall-deletion connectivity fails too. Failure of sign coherence forces
an extra wall triple and both pivot signs
(`exists_extra_wall_of_not_signCoherent`,
`exists_pivot_signs_of_not_signCoherent`): a pivot sign change forces a
legal positive-height parent triple, not a height-zero point, so square
exclusion — which controls height-zero wall points — has no local
mechanism here, and height/leg floors do not help. A paper-level genuine
realization of the arc (explicit `γ` on the three disjoint parameter
intervals plus a pass-sixteen-style bulge; sectors bundle not
constructed) is sign-incoherent with positive height/leg floors, but
necessarily violates `NoExtra`, since the extra triple's coordinates lie
in both testing wings; a `NoExtra`-compatible extra triple forces both
coordinates to fold, and the resulting factoring constraints are the
sharp realizability obstacle. Whether `NoExtra`, or square exclusion at
full strength, forces sign coherence remains open. Route (2), C4, and
ROOT remain OPEN.

**Component-end dichotomy (December 24, eighteenth pass): conditional;
end classification exact, payoff killed as a formalism.**
[`ComponentEnds.lean`](../SquarePeg/ComponentEnds.lean) generalizes the
wall-slice limit classification to varying pivot: every closed-locus point
(non-strict order, parent equation, nonnegative height) is collapse with
endpoint parameter modes, a genuine square, or a genuine parent triple
(`closedLocus_classification`) — positive height forces strict order, so
there is no order-boundary end type. A locus component is closed in the
locus (`closure_component_inter_parentLocus`: a limit point in the locus
already lies in the component), so every end of the maximal component
`maximalComponent` is collapse or square (`end_classification`), and under
square exclusion collapse-only (`end_collapse_of_no_square`). Square
exclusion plus absence of collapse points in the closure gives a closed
component (`component_isClosed_of_no_square_no_collapse`); bounded-pivot
sequences subsequentially converge in the component or to a classified end
(`exists_subseq_tendsto_component_or_end`), and the only other escape is
pivot drift. Pivot wrapping (component reaching pivot `d+1`) produces an
extra wall triple in the locus by translation
(`exists_wall_triple_of_pivot_wrap`), but it need not lie in the maximal
component or have unit leg, and contradicts neither `Only` for a subfamily
nor `NoExtra`. A closed bounded-pivot component is compact with a positive
height floor (`exists_height_floor_of_isClosed_bounded_pivot`). None of
this buys coherence: the pass-seventeen sine arc is compact, hence has no
ends at all, yet is sign-incoherent with no `Only` subfamily
(`signFamily_compact_no_ends_not_signCoherent`). The dichotomy classifies
how the maximal component can fail to be closed; it does not imply sign
coherence, an `Only` subfamily, or the common half. Whether a genuine
maximal component under square exclusion and `NoExtra` must be
sign-coherent is the same open problem as pass 17, and wild (e.g. Cantor)
collapse end sets for genuine curves are not excluded. The maximal-component
viewpoint does sharpen the obstruction: incoherence of the maximal component
under `NoExtra` forces an outer-fold extra wall triple in one of the four
pass-twelve regions (`maximalComponent_incoherent_outer_fold`), and
translation either preserves the component — pivot then unbounded
(`pivot_unbounded_of_shift_mem`) — or moves it to a disjoint component.
Ends, maximality, and wrapping only relocate that obstruction, since
incoherence lives at positive height. Route (2), C4, and ROOT remain OPEN.

**NoExtra-compatible sign-incoherent realization / outer-fold exclusion
(December 24, nineteenth pass): conditional; fold formalism killed,
clean arc coherent, branch pairing open.**
[`OuterFold.lean`](../SquarePeg/OuterFold.lean) first gives the
regression test any exclusion must beat: an abstract folded arc, first
coordinate `7/20 → 1/4 → 9/20`, second `11/20 → 3/4 → 13/20`, pivot
`sin(πt)/4`, path-connected, parent order throughout
(`foldFamily_order`), wall slice exactly the two wall parents and the
straddling outer extra triple `(1/4, 3/4, 0)` (`foldFamily_wall`),
injective `(x, y)` projection, yet sign-incoherent with no `Only`
subfamily (`foldFamily_not_signCoherent`,
`foldFamily_no_only_subfamily`). The `NoExtra` region restriction and
the fold, as formalisms over `T`, do not exclude incoherence.
Conditionally, a clean subfamily — first coordinates in `[b, A.r]`, or
second in `[A.c, s]` — satisfies `Only` under `NoExtra`
(`only_of_fst_mem_Icc`, `only_of_snd_mem_Icc`) and is sign-coherent
(`signCoherent_of_fst_mem_Icc`); incoherence therefore requires every
route between the wall parents to fold in both coordinates, and the
exact missing input is branch pairing at the folds. Box normal form
(`parent_equation_box`): pivot arc `(1-i)(p-d)/2`, profiles
`γx = α+iφ`, `γy = ξ+ih`, parent equation exactly `φ+ξ=0` with
`p-d = α-h`; `NoExtra` is exactly `α≠h` at wing level points, a sign
condition on each wing branch that does not control pairing.
Computational profile search (paper-level): random piecewise-linear
profiles readily separate the wall parents in both halves of the level
component, but every separated design found violated the exact
`NoExtra` sign condition at a wing level point (43 separated, none
admissible; 80000 trials with more breakpoints, none admissible
separated), and random polygonal perturbations of the pass-16 curve
found no incoherent example before timeout; the pass-16 curve itself
is coherent via its `p≤d` half. Neither a genuine `UnitPair + NoExtra`
sign-incoherent realization nor an exclusion proof was obtained;
whether the separated sign `α(x)-h(y)` plus `NoExtra` forces coherent
pairing in the box is the sharp remaining question. Route (2), C4, and
ROOT remain OPEN.

**Box pairing theorem or optimized profile search
(December 24, twentieth pass): kill; box pairing false,
wing-box route conditional.**
[`BoxPairing.lean`](../SquarePeg/BoxPairing.lean) settles
the pass-19 question negatively: separated sign
`α(x) - h(y)` plus `NoExtra` does not force coherent
pairing in the box.  Explicit piecewise-linear profiles
on `[0, 9]` with marks `b = 3`, `r = 6`, `c = 4`,
`t = 7` satisfy `NoExtra` in strong form
(`boxNoExtra_counterexample`: the only level points with
`α = h` are the wall parents `(3, 4)`, `(6, 7)` and the
outer point `(2, 2)`), both profile arcs are injective
(`boxA_injective`, `boxB_injective`), and an explicit
polygonal path in the locus joins the wall parents with
sign negative on the `L`-to-`E` leg and positive on the
`E`-to-`R` leg (`boxPath_mem_locus`), yet `L` is isolated
in the nonnegative half (`boxL_isolated_nonneg`) and `R`
isolated in the nonpositive half
(`boxR_isolated_nonpos`), so neither half contains a
preconnected set joining them (`box_counterexample`).
Rectangularity creates the positive leg by cross-pairing
`A`-wing/`A`-right branches against `B`-left/`B`
branches at fixed level; access order forces the negative
leg first, and the wing-arc Jordan curve separates the
profile plane, not the configuration space.  Optimized
search (random sampling: 39 separated of 2000, none
admissible; annealing on violation depth reached one
shallow crossing; margin annealing plateaued at zero)
found no admissible separated design -- the admissible
design is rare and was constructed by hand, explaining
the pass-19 search evidence without supporting the
theorem.  Conditional salvage: a wing-box route in the
locus has constant sign by `NoExtra` and IVT
(`sign_constant_of_wingBox_path`), so `λ`-monotone wings
would suffice; that clean route is exactly what the
package does not supply.  Genuine realization remains
open: after the affine change `φ, ψ ↦ (14/25)(φ, ψ)`,
`α, h ↦ 1 - (α, h)/75` the design meets the mark
normalizations with `R = 24/25 + 7i/25` and pivot
displacement small enough for parent order (paper-level
exact checks), but the `γ` arcs `x ↦ α + iφ` and
`y ↦ -ψ + ih` cross each other, so cross-arc
disjointness fails for this design, and the
sector/prediction-interior bundle is not constructed.
Whether cross-arc disjointness plus sector geometry
forces coherence is the remaining genuine question.
Route (2), C4, and ROOT remain OPEN.

**Square from collapse end plus package (December 24,
twenty-first pass): conditional; blow-up and local-corner
routes killed as formalisms.**
[`CollapseSquare.lean`](../SquarePeg/CollapseSquare.lean)
attacks producing a square from a collapse end.  The
blow-up limit of a collapse sequence is the unit
right-isosceles configuration `0, u, i u, u + i u`
(`blowup_limit_configuration`), but the fourth corner is
the interior prediction, no limit curve is produced
(merely continuous `γ` gives no equicontinuity for
rescaled parametrizations), and the package escapes to
infinity under the same rescaling: rescaled wall-parent
leg `1 / leg → ∞` (`blowup_package_escapes`).  The limit
object is two quarter-turn rays, and two rays contain no
centered square at all (`no_square_quadrant_rays`), so
no purely local corner argument can produce the square;
the far arc is essential, matching the literature
(Emch piecewise-analytic and Stromquist locally-monotone
are global theorems that allow the collapse corner).
Height/leg ratio control is not intrinsic: rescaling
`ρ` by distance to the pivot is another valid `Sectors`
bundle (`sectorsScaleHeight`) with the same parent locus
(`parentLocus_sectorsScaleHeight`) but height/leg ratio
tending to zero along any collapse sequence
(`height_ratio_not_intrinsic`), so a ratio floor needs
an extra normalization of `ρ` the package does not
contain.  The exact conditional that does produce a
square is a height sign change along an ordered equation
family with leg never vanishing
(`square_of_height_sign_change`); a collapse end
supplies the complementary data -- height to zero from
above, leg to zero -- and negative height data is
quarantined off the equation locus by `NoExtra`.
Complementarity: the `Only` family has leg floor but no
forced height infimum zero; the maximal component has
height infimum zero only at leg zero.  Route (2), C4,
and ROOT remain OPEN.

**Partner-continuity / endpoint-component order (December 24,
twenty-second pass): conditional; selection killed as a
formalism.**
[`PartnerContinuity.lean`](../SquarePeg/PartnerContinuity.lean)
formalizes the endpoint-component subcase left open in pass
13.  The partner map on the closed left contact set
(endpoints included, partners `A.c` and `s` there) is
injective, never fixes a contact, and is continuous
(`continuous_leftPartner`): its graph is cut out of the
compact product `C × [d, d+1]` by the closed condition
`γ v = i * γ t`, the partner cannot escape to the pivot
where `γ = 0`, and projection from the compact graph is a
homeomorphism.  Order sign is therefore constant on each
connected component of `C`
(`order_sign_constant_on_component`), and both endpoint
components have correct order
(`order_pos_of_mem_endpoint_component_b`,
`order_pos_of_mem_endpoint_component_r`); a reversed
component contains neither endpoint and its partners lie
in `(d, r)`, invisible to the right testing arc.  Under
square exclusion prediction height is likewise positive on
both endpoint components
(`height_pos_of_mem_endpoint_component`), so leg `< 1` on
an endpoint component gives a parent triple outright, or
leg `≥ 1` on both endpoint components
(`endpoint_component_parent_or_leg_ge_one`;
`endpoint_component_dichotomy` without exclusion).  But
selection of the global minimizer onto an endpoint
component is false as a formalism: a three-point abstract
contact set with continuous partner/leg, endpoint partners,
unit endpoint legs, and injective partner has leg `≥ 1` on
both endpoint components and unique global minimizer
interior, reversed, leg `1/2`
(`abstract_selection_counterexample`).  A paper-level
polygonal Jordan curve realizes the same configuration
genuinely (contact set exactly three points, reversed
minimizer, interior wall predictions, negative height at
the minimizer, no right-wing interior contact), with only
the preconnected parent family `T` and chart/sector bundle
unverified.  Order and height are controlled exactly where
selection cannot be forced to land; any selection proof
must use `T`/sector data or global square exclusion
essentially.  Route (2), C4, and ROOT remain OPEN.


**Genuine realization with cross-arc disjointness
(December 24, twenty-third pass): realization at the
polygon-plus-interiority level, verified in exact
rational arithmetic; chart bundle paper-level.**
[`CrossArcRealization.lean`](../SquarePeg/CrossArcRealization.lean)
formalizes the rescaling step: with
`α, h ↦ 1 - (α, h)/K`, `φ, ψ ↦ ε (φ, ψ)`,
`K = 591/2`, `ε = 56/197`, marks normalize to
`γ b = 1`, `γ c = i`, `γ r = R`, `γ s = i R`,
`R = 195/197 + 28i/197`, `‖R‖ = 1` (`rescaled_marks`),
the box locus and strong `NoExtra` are preserved with
sign flipped and neither sign half joining the wall
parents (`rescaled_counterexample`), and the profile
arcs are strictly separated in imaginary part,
`Im γ_x ≤ 168/197 < 195/197 ≤ Im γ_y`
(`rescaled_arcs_disjoint`).  The pass-20 crossing was an
artifact of its normalization; cross-arc disjointness of
the profile arcs does not force coherence.  The explicit
30-segment polygonal completion (profile arcs truncated
at `x = 8`, `y = 7`, explicit connectors, pivot diagonal
segments at both ends) is verified computationally in
exact rational arithmetic
(`research/2026-12-24-cross-arc-realization.py`): simple
polygon, `NoExtra` with only endpoint contacts,
predictions `P`, `P * R`, and the outer prediction
interior, and exact segment-triple parent-locus
enumeration (2577 pieces, no degenerate triples,
adjacency audited complete) giving a maximal component
of 57 pieces joining the wall parents with neither pivot
half joining them -- sign-incoherent, no half-subfamily,
no `Only` subfamily.  Two obstructions were found and
circumvented: the full `B` tail endpoint lies inside the
loop formed by the `B` wing and rotated `A` wing, so any
connector from it crosses the curve or violates
`NoExtra` (hence truncation at `s`); and a pivot arc
lingering near the origin creates off-diagonal sheets
joining the positive half (hence the southeast pivot
exit).  Remaining paper-level: the
`Reading`/`Sectors`/`Calibrated` chart bundle for the
polygon, not constructed in the repo for any polygon.
Square exclusion is not part of the realization;
coherence under `NoExtra` plus square exclusion remains
open.  Route (2), C4, and ROOT remain OPEN.

**Sign-crossing bridge at positive leg (December 24,
twenty-fourth pass): conditional; quarantine proved,
bridge shown square-strength.**
[`SignCrossingBridge.lean`](../SquarePeg/SignCrossingBridge.lean)
defines the equation locus (non-strict order, parent
equation, height unrestricted); the parent locus is
exactly its positive-height part
(`parentLocus_eq_equationLocus_inter_height_pos`), and
nonzero height forces positive leg and strict order for
either sign.  A preconnected equation family with leg
never vanishing containing both height signs contains a
square (`square_of_preconnected_both_signs`, generalizing
pass 21 from paths), and with a leg floor the square point
itself has leg at least the floor.  Contrapositively,
under square exclusion height sign is constant on every
such family (`height_pos_of_preconnected_of_no_square`),
and the connected component of the nondegenerate equation
locus at the left wall parent equals the maximal parent
component (`equationComponent_eq_maximalComponent`):
enlarging the family at positive leg adds nothing, so a
bridge to the negative region is not a lemma toward a
square but a strengthening of it (`square_of_bridge`).
`NoExtra` is unused; the negative wing sign is a sign of
`t ↦ ρ (i * γ t)`, not of height on the equation locus,
and no negative-height equation point is known from the
package.  The exact remaining conditional is height
infimum zero at positive leg on the parent locus, shown
sufficient at varying pivot by integer-shift compactness
(`square_of_height_tendsto_zero_leg_floor`) -- a
non-collapse end of the maximal component, whose existence
nothing forces.  Computationally the pass-23 polygon
realizes the bridge exactly where squares exist: full
equation-locus enumeration (5100 pieces: 2577 positive,
2499 negative, 24 zero; adjacency sweep-audited,
`research/2026-12-24-sign-crossing-bridge.py`) gives an
equation component at the left wall parent of 118 pieces
(93 positive, 25 negative) joined through height-zero
square points of leg 0.58--1.02 (float), widest leg
bottleneck to the negative region 0.867 (float), while the
positive component is the 57-piece maximal component.
Dead route recorded: sign-crossing bridge as a reduction;
it is equivalent-or-stronger than producing a square in
the wall component.  Route (2), C4, and ROOT remain OPEN.

**Chart bundle for the polygon (December 24,
twenty-fifth pass): kill for this polygon, conditional in
general.**  [`ChartBundle.lean`](../SquarePeg/ChartBundle.lean)
(758 lines) first reduces the bundle to named lift data
`ChartData` (exterior set, signed test `ρ`, calibrated
phase `α`, continuous exterior/interior argument lifts
`χ`/`ψ` with one-point normalizations), deriving three
`Sectors` fields rather than assuming them: phase
injectivity (`ChartData.alpha_injOn`), gap positivity with
the exact strip formula `gap (γ u) (γ v) = v - u`
(`ChartData.gap_eq`, `ChartData.positive`), and lift
agreement on curve pairs (`ChartData.agree`) -- in each
case the defect is a continuous integer on the connected
strip, pinned by the normalization.  `Reading` is
constructed from curve data plus two cross-product winding
conditions (`reading_of_data`), the phase being a genuine
lift from the repo path-lift machinery, and
`polygon_promotion` assembles
`UnitPair + NoExtra + ¬ HalfSubfamily + ¬ SignCoherent`
conditional on polygon data, `ChartData`, and parent-family
enumeration data.  Non-vacuity: `ChartData` is inhabited
for the unit circle (`chartData_unitCircle`).  But the
`Reading.gap` field is *false* for the pass-23 polygon:
exact segmentwise minimization gives
`min Re (cross P (P * R) z) = 67 / 349281 > 0` on the curve
(`research/2026-12-24-chart-bundle.py`), and
`no_reading_of_re_pos` proves positive real part of the
cross product on the whole curve forces `φ r = φ c`,
contradicting `Reading.gap` -- the curve never crosses the
segment `P`--`P * R`, so the promotion's `hgap` hypothesis
is exactly the false one and the assembly is vacuous for
this polygon.  A repaired design must cross segment
`P`--`P * R` on the `r`--`c` arc (phase change a nonzero
integer there) while preserving `NoExtra`, prediction
interiority, and sign-incoherence, with `φ c - φ r` added
to the exact script checks; `Sectors + Calibrated` for a
CCW polygon remains Schoenflies-strength to formalize (no
Jordan/Schoenflies/winding in Mathlib), now isolated as
the `ChartData` lift hypotheses.  Route (2), C4, and ROOT
remain OPEN.

**Coherence from `NoExtra` plus square exclusion
(December 24, twenty-sixth pass): conditional, formalism
route killed.**  [`CoherenceExclusion.lean`](../SquarePeg/CoherenceExclusion.lean)
(294 lines) first promotes protection to varying pivot:
under square exclusion height has a positive floor on the
leg-floored part of the whole parent locus
(`height_floor_on_leg_floor_of_no_square`), so every
height-to-zero sequence collapses in leg and a
non-collapse end is the only height mechanism by which
incoherence could manufacture a square.  The exact
trichotomy for the maximal component under `NoExtra` is
then: sign-coherent, or a square, or protected incoherent
-- outer-fold extra wall triple, both pivot signs, height
floors on every leg-floored part, collapse-only ends
(`coherent_or_square_or_protected_incoherent`), and likewise
with `HalfSubfamily`, the exact `Nested.common` input, as
first branch
(`halfSubfamily_or_square_or_protected_incoherent`;
`not_signCoherent_of_not_halfSubfamily` -- parents
separated in both halves is the meaningful incoherence, a
dangling branch can disconnect a half while the parents
still join in it).  A non-collapse end accompanying
incoherence does produce a square
(`square_of_incoherent_of_noncollapse_end`), but nothing in
the incoherence data forces one: the pass-19 folded arc is
compact, preconnected, ordered, sign-incoherent, has its
extra wall triple in the straddling outer region `NoExtra`
permits, and carries continuous height and leg functions
with floors `1` (`abstract_protected_incoherent`), so
`T`-topology, order, region restriction, compactness, and
height/leg floors together cannot force coherence.
Incoherent-implies-square is implied by Toeplitz, does not
imply it, and modulo the coherent branch is exactly the
incoherent subcase of the conjecture.  The one identified
discriminating input is `Reading.gap` (the pass-23 polygon
fails exactly there, pass 25): either `gap + NoExtra`
forces a half-subfamily by a winding argument coupling
phase to pivot separation, square exclusion possibly
unnecessary for this step, or a repaired polygon crossing
`P--P*R` on the `r--c` arc gives a genuine incoherent
package and exclusion must enter essentially.  Route (2),
C4, and ROOT remain OPEN.

**Gap winding: segment contacts and phase-difference
coupling (December 24, twenty-seventh pass): conditional.**
[`GapWinding.lean`](../SquarePeg/GapWinding.lean) (398
lines).  Framing correction: `Reading.gap` is already part
of the package -- `UnitPair` takes `A : Reading` -- so the
pass-26 trichotomy already assumes it; the pass-23 polygon
lacks realizability of a `Reading` at all.  The gap's
geometric content is segment contact on both arcs
(`segment_contacts_of_reading`): the curve meets the open
segment `P--P*R` in `(r, c)` and in `(c, r+1)`, since
`φ r - φ c` is a nonzero integer and neither endpoint phase
is a half-integer (a half-integer phase at `c` would put
`i` on the segment, forcing `R = i`).  The trichotomy is
restated with the contacts packaged into the protected
incoherent branch
(`halfSubfamily_or_square_or_protected_incoherent_with_contacts`).
The phase function alone carries no force: the folded arc
admits a continuous phase with integer turn at the marks,
periodic on the traversal interval, while sign-incoherent
with floors (`abstract_phi_turn_incoherent`).  The phase
difference `Φ t = φ y - φ x` along parent triples satisfies
`Φ Rr = m - n - Φ L` at the wall parents
(`phaseDiff_wall_change`), `n ≠ 0` the gap turn,
`m = φ s - φ b` the other endpoint turn; with vanishing
wing turn and `|Φ L| ≤ 1/4` (pass-23 polygon: `m = 0`,
`Φ L ≈ -0.003`), `Φ` varies by at least `1/2` on the maximal
component (`phaseDiff_variation_of_gap`).  Bounding that
variation from `NoExtra` plus prediction interiority, or
showing full-turn `Φ` variation only occurs inside one
pivot half, is the exact missing coupling.  Computationally,
repaired designs crossing the segment on both arcs with both
predictions interior and `NoExtra` clean exist exactly
(`research/2026-12-24-gap-winding.py` design11: winding
`1`/`3`, one crossing per arc, phase turn `-1`) but every
such design failed simplicity, dent-wall strands crossing
each other or the corridor strand; independent analysis
found the same planar dilemma.  Neither winding proof nor
repaired realization obtained.  Route (2), C4, and ROOT
remain OPEN.

**Non-collapse end forcing (December 24, twenty-eighth
pass): conditional, forcing routes killed as formalisms.**
[`NonCollapseEnd.lean`](../SquarePeg/NonCollapseEnd.lean)
(575 lines).  A non-collapse end -- height to zero at
positive leg floor on the maximal component
(`HasNonCollapseEnd`) -- produces a square
(`square_of_noncollapse_end`) and under square exclusion
cannot exist at all (`not_noncollapse_end_of_no_square`),
so forcing one is square-strength, a strengthening rather
than a reduction.  End taxonomy is exhaustive: non-collapse
end, collapse end, or closed component
(`noncollapse_end_or_collapse_end_or_closed`); height has a
floor, escapes to zero only with leg collapsing, or a square
exists (`height_floor_or_collapse_escape_or_square`, drift
does not evade the third branch since the leg-floored
theorem normalizes by integer shifts); pivot is bounded
above or wrapping produces a wall triple in a translate
with no height control (`pivot_bounded_or_wrapping`).
Calibration makes the phase periodic
(`phi_periodic_of_calibrated`: period difference is a
continuous integer pinned to zero at `r`), so `Φ` is
shift-invariant and vanishes at collapse points
(`phaseDiff_shift`, `phaseDiff_collapse_eq_zero`) -- phase
variation excursions and returns, and the return can happen
in the interior at floored height.  Abstractly it does: the
folded arc is compact with no ends, sign-incoherent,
floored, and carries a periodic phase with gap turn `n = 1`,
wing turn `m = 0`, `Φ L = 0`, `Φ Rr = -1`
(`abstract_phase_variation_no_ends`), strengthening pass 27,
whose abstract phase had `m = n = 1` cancellation.  Degree
and parity have no loop to act on (preconnected, not known
path-connected, distinct wall parents).  Exact conditional
remaining: non-closed component with no collapse end gives
a square (`square_of_not_closed_no_collapse_end`);
regularity plus exclusion instead gives closedness, and
nothing forces non-closedness.  Missing input is any
compatibility lemma between the package's two charts
(`Reading` phase vs `Sectors` height) connecting phase at
parent coordinates to height, leg, pivot sign, or
`NoExtra`.  Route (2), C4, and ROOT remain OPEN.

**Reversed-minimizer exclusion via `T`/sector data
(December 24, twenty-ninth pass): conditional, discriminating
input identified exactly.**
[`ReversedMinimizer.lean`](../SquarePeg/ReversedMinimizer.lean).
`NoExtra` excludes every interior wing contact by definition:
under left `Clear` the contact set is exactly the two wall
endpoints of leg `1` (`contactSet_eq_pair_of_clear`,
`leg_eq_one_of_mem_contactSet_of_clear`), and any interior --
in particular reversed -- contact refutes `NoExtra`
(`not_noExtra_of_interior_contact`); the interior alternative
is precisely left-`Clear` failure
(`clear_or_interior_contact`).  That mechanism is definitional,
not a consequence of `T`, sector, or gap data:
`abstract_T_phase_reversed_minimizer` adjoins to the pass-22
abstract contact data a compact preconnected `T` joining the
wall parents with strict order and floored height/leg, and a
periodic phase with gap turn `1`, while the unique minimizer
is interior, reversed, leg `1/2`.  Polygon level, exact in
`ℚ(√3)` (`research/2026-12-24-reversed-minimizer.py`): the
pass-22 polygon has the stated contacts, interior predictions,
no segment `P--P*R` contact on either arc (so no `Reading`),
and wall parents in different prediction-interior locus
components whose closures meet only at the height-zero triple
`(2/5, 7/10 - √3/20, -3/20 + 3√3/20)`, prediction `R` on the
curve.  A split-lobe redesign gains gap turn `-1`
(numerical) with one segment crossing per arc and interior
predictions, contacts unchanged, but `T` still does not join.
A northwest bulge of the `c--s` arc in the original gains `T`
joining exactly, preserving contacts, interior predictions,
and absence of segment crossings, so `Reading` still fails.
`T` alone and gap alone are each compatible with the reversed
minimizer; both together were not obtained.  Remaining:
a design with gap + interior predictions + reversed minimizer
+ joining `T`, or a proof that `T` joining plus the
Reading/chart bundle derives left `Clear`.  Route (2), C4,
and ROOT remain OPEN.


**Phase/height chart-compatibility lemma
(December 24, thirtieth pass): conditional, with the strong
forms false or square-strength.**
[`PhaseHeightChart.lean`](../SquarePeg/PhaseHeightChart.lean)
(526 lines).  The one exact compatibility identity the
package contains is proved: since both wall predictions are
interior, the sector lift applies at `P` and `P*R`, the chart
phase cancels, and `φ t = ψ (γ t) P - ψ (γ t) (P*R) + j` for
a fixed integer `j` (`phi_eq_psi_sub_add_int`), so `Φ` is a
difference of `ψ`-differences (`phaseDiff_eq_psi`) -- an
argument-lift quantity whose integer part is the winding
freedom the `Sectors` axioms do not bound, with height
entering only through the interiority signs licensing `ψ`.
Half-integer phase is exactly segment contact
(`half_integer_iff_inside`, converse of `inside_of_half`
new), and a contact can never be a locus prediction
(`pred_ne_curve_point_of_mem_parentLocus`): contacts are
linking data, not parent coordinates.  Wall phase differences
are wing increments minus the gap turn
(`phaseDiff_wall_eq`: `Φ_L = α - n`, `Φ_Rr = β - n`), so the
forced variation is `β - α`, a difference of wing windings
around the predictions that `NoExtra` -- a statement about
which complementary component the rotated wing arcs lie in --
does not bound.  Quantitative compatibility is false:
constant rescaling `ρ ↦ cρ` (`sectorsScaleConst`) preserves
the parent locus, calibration, `UnitPair`, `φ`, `Φ`, leg,
and pivot while scaling every height
(`parentLocus_sectorsScaleConst`,
`unitPair_sectorsScaleConst`, `height_sectorsScaleConst_lt`),
so no bundle-independent height bound from phase/leg data
exists; only sign and infimum-zero forms are scale-invariant.
The useful form is conditional on the named hypothesis
`PhaseHeightCompatibility` (half-turn `Φ` crossing on the
maximal component implies a non-collapse end): the crossing
exists under vanishing wing turn and small `Φ_L`
(`exists_phase_crossing_of_gap`, intermediate value on the
preconnected component), compatibility then gives the square
(`square_of_phaseHeightCompatibility`), but under square
exclusion compatibility is false
(`not_phaseHeightCompatibility_of_no_square`) -- it is
exactly as strong as excluding the protected incoherent
branch, i.e. the incoherent subcase of route (2), not an
elementary chart lemma.  Localization of `Φ` variation to one
pivot half cannot pay off in any case: the variation is
attained at the right wall parent, which lies in both halves,
and a level-set localization would disconnect rather than
join.  Route (2), C4, and ROOT remain OPEN.

**Phase/pivot bound lemma (December 25, thirty-first
pass): conditional, with the bound killed as a formalism
and incompatible with the normalizations.**
[`PhasePivotBound.lean`](../SquarePeg/PhasePivotBound.lean)
(421 lines).  Wing algebra completed (`wing_turn_eq`):
with wing increments `α = φ r - φ b`, `β = φ s - φ c`, gap
turn `n ≠ 0`, and wing turn `m`, one has `m = α + β - n`
and the wall variation is exactly `β - α`, so bounding the
variation, `β - α`, or `m - n - 2Φ_L` are the same
statement.  The named bound `PhaseVariationBound`
(`|Φ t - Φ_L| < 1/2` on the maximal component) is *false*
under the pass-27 normalizations `m = 0`, `|Φ_L| ≤ 1/4`
(`not_phasePivotBound_of_normalizations`), since pass 30's
crossing attains `1/2`; bound plus normalizations give the
square only by contradiction
(`square_of_bound_of_normalizations`), not as a reduction,
and without the normalizations the bound excludes only a
crossing nothing forces.  Localization to one pivot half
cannot pay: the variation is attained at the right wall
parent, in both halves (`right_mem_both_halves`).
Abstractly both the bound and `|Φ_L| ≤ 1/4` fail with
everything else in place
(`abstract_unbounded_wing_variation`): the folded arc
(compact, preconnected, sign-incoherent, ordered,
height/leg floors) carries a continuous periodic phase with
gap turn `1` and vanishing wing turn while `β - α` is
arbitrarily negative and `Φ_L` arbitrarily positive -- a
fixed bump at `r` plus a large multiple of
`cos (2π (t - 1/2))`, the tentacle direction moving the
wing increments oppositely while preserving both turns.
A bounded numerical probe
(`research/2026-12-25-phase-pivot-bound.py`, floating
point) of a naive spiral wing arc around `P` completed by
outer arcs fails simplicity and left `NoExtra` for every
`k = 0..3` extra turns, with winding around `P` not `1`;
search evidence only.  A genuine bound must use the
`φ`-`γ` linkage: wing-arc winding around the predictions
constrained by Jordan separation, `NoExtra`, and
`T`-joining, where the tentacle design question remains
open.  Independent analysis (paper-level): `NoExtra` makes
`γ[b,r] ∪ (-i γ[c,s])` an embedded Jordan loop, so `α`
minus the opposite wing's rotated-prediction increment is
a winding difference in `{-1,0,1}` -- coupling, not a
bound; a tentacle in one wing forces a matching tentacle
in the other (double spiral), and locus sheets indexed by
spiral turn are where `T`-joining can break.  The
normalizations are an asymmetric winding sector
(`normalizations_asymmetric_sector`: left increment within
`1/4` of the gap turn, right within `1/4` of `0`), violated
by the principal-wing split-lobe sector; full variation is
attained in each pivot half (`variation_mem_both_halves`).
Route (2), C4, and ROOT remain OPEN.

**Wing-arc winding bound from Jordan separation
(December 25, thirty-second pass): conditional, with the
sector bound killed even granting the coupling.**
[`WingWinding.lean`](../SquarePeg/WingWinding.lean)
(559 lines).  The wing loop `γ[b,r] ∪ (-i γ[c,s])` is
embedded: wing arcs injective, meeting the rotated
opposite arc only at shared endpoints
(`wing_loop_meet`, `wing_loop_meet'`), using either
`Clear` half of `NoExtra` alone; each rotated wing arc
meets the whole curve only at its endpoints
(`wing_rotated_mem_range`).  Cross-rotation identities
(`cross_neg_I_mul`, `cross_I_mul`) identify the
rotated-prediction increments `β⁽ⁱ⁾`, `α⁽⁺ⁱ⁾` with phase
increments along the rotated arcs.  Integer coupling is
proved (`alpha_sub_rotIncRight_int`,
`beta_sub_rotIncLeft_int`): `α - β⁽ⁱ⁾` and
`β - α⁽⁺ⁱ⁾` are integers by endpoint bearing comparison,
provided the curve avoids the rotated predictions
`iP, i(P*R)` resp. `-iP, -i(P*R)` on the wings -- an
avoidance the package does not supply
(`avoid_iff_rho_ne_zero`: exactly the missing sector
signs `ρ (iP) ≠ 0` etc.; the rotated arc can a priori
pass through `P`, where winding is undefined, and the
`ψ` chart cannot even state the coupling when `iP` is
exterior).  The `{-1,0,1}` bound is Jordan winding for
the embedded loop, isolated as named hypothesis
`JordanLoopBound` (no Jordan/winding API in Mathlib or
the repo); its exact consequence is tentacle matching
`|α - β⁽ⁱ⁾| ≤ 1`
(`abs_alpha_sub_rotIncRight_le_one`) -- the rotated
increment tracks `α`, not `β`.  Even exact coupling does
not bound the sector (`abstract_coupling_no_bound`):
gap turn `1`, wing turn `0`, exact coupling, floors, and
`β - α` below any bound on the folded arc; the tentacle
sector `(k,0)`, and algebraically also `u = v = k`, are
consistent with coupling.  Independent analysis concurs:
split-lobe coupling difference is `0` with
`wind_J(P) = wind_J(PR) = 0` (numerical), and
`α - β = -1/2` refutes any `α - β` reading.  A sector
bound must come from `T`-joining breaking on spiral
locus sheets or a linking invariant for the prediction
path, not from wing-loop Jordan separation alone.
Route (2), C4, and ROOT remain OPEN.

**Double-spiral design / T-joining sheet separation
(December 25, thirty-third pass): conditional, with the
sheet-separation mechanism formalized.** 
[`SheetSeparation.lean`](../SquarePeg/SheetSeparation.lean)
(357 lines).  The prediction map `q(t) = γ x + γ y - γ p`
sends any preconnected joining family to a preconnected set
containing `q(L) = P` and `q(Rr) = P * R`
(`predPoint_left`, `predPoint_right`).  If the right wing
loop `J_R = γ[b,r] ∪ (-i γ[c,s])` separates the predictions
(`SeparatesPredictions`) and the right wing sign is
exterior, every joining family contains a triple of height
`≤ 0` (`exists_height_nonpos_of_separates_right`): meeting
`γ[b,r]` is height `0`, meeting `-i γ[c,s]` is exterior
sign or an endpoint `1, R`.  Mirror for `J_L`.  Hence no
joining family inside the parent locus
(`not_joining_parent_of_separates_right/left`).  Separation
from nonzero coupling is winding, isolated as named
hypothesis `WingLoopWinding` (no winding API in Mathlib or
the repo).  Conditional on it, `T`-joining forces the
exterior coupling to vanish exactly
(`exterior_coupling_eq_zero`, sign case from
`UnitPair.opposite`): tentacle matching on the exterior
side is a consequence of joining, and a tight double spiral
with both couplings nonzero cannot carry the package
(`not_unitPair_of_couplings_ne_zero`); the fat evasion
`β⁽ⁱ⁾ = α` resp. `α⁽⁺ⁱ⁾ = β` is necessary.  Avoidance of
rotated predictions is automatic on the exterior wing
(`avoid_right_of_exterior`, `avoid_left_of_exterior`),
supplying the pass-32 caveat exactly where separation
applies.  Computationally
(`research/2026-12-25-double-spiral.py`, float exploration
validated against exact pass-29 enumeration): split-lobe
with wing vertex moved to remove the reversed contact
(gap, `NoExtra` contacts endpoint-only, predictions
interior, `T` not joined), then a 72-point `c--s` bulge
grid; all 15 admissible candidates kept wall parents in
different locus components.  No realization obtained; fat
design remains the only route, failure point simplicity /
`NoExtra` for the rotated fat arc.  Route (2), C4, and ROOT
remain OPEN.

**Fat right-wing polygon (December 25, thirty-fourth
pass): conditional, with interior connectedness isolated
as the missing Jordan input.** 
[`FatRightWing.lean`](../SquarePeg/FatRightWing.lean)
(220 lines).  Fat equality itself is not the hard part:
the split-lobe design already satisfies
`α = β⁽ⁱ⁾ = -1/4` and `β = α⁽⁺ⁱ⁾ = 1/4` with gap
crossings, interior predictions, and endpoint-only
contacts, yet `T`-joining fails there; coupling zero is
necessary, not sufficient.  Formally, if the interior
`{z | 0 < ρ z}` (`interiorSet`) is preconnected, it
contains both predictions and is disjoint from the
exterior wing loop, so the loop does not separate
(`not_separates_right_of_interior_preconnected`, mirror
left) with no joining family used.  Conditional on
`WingLoopWinding`, exterior coupling vanishes
(`exterior_coupling_eq_zero_of_interior_preconnected`):
fat equality is a Jordan-connectedness consequence, not
a joining consequence, and interior preconnectedness is
exactly what the `Sectors` axioms do not state.
Contrapositively a separating exterior loop forces the
interior disconnected
(`not_interior_preconnected_of_separates_right/left`).
Computationally (`research/2026-12-25-fat-right-wing.py`,
float): dumbbell double-fat arc `α = β⁽ⁱ⁾ = 3/4`,
`β = 5/4` exists in isolation but full-polygon assembly
fails nesting (simplicity, rotated contacts, `P * R`
exterior); bottleneck-guided hill-climbing over
admissible candidates (129 + 167 + 161 + 229 + 173
admissible) drove the joining bottleneck from `0.0107`
to `0.00013` without attaining joining, the direct
route's prediction segment grazing a far-arc strand.
No realization, no impossibility proof; threaded spiral
corridor / nesting lemma is the exact remaining step.
Route (2), C4, and ROOT remain OPEN.

**Fat impossible via nesting / gap-arc crossing lemma
(December 25, thirty-fifth pass): conditional, with the
crossing lemma killed as stated in the package.**
[`NestingCrossing.lean`](../SquarePeg/NestingCrossing.lean)
(430 lines).  The gap arc `γ[r,c]` cannot cross the
right wing except at the shared endpoint `γ c`
(`gap_arc_meet_right_wing`, injectivity) and cannot
cross either rotated wing interior
(`gap_arc_avoid_rotated_left/right`, the two `Clear`
halves of `NoExtra`); it meets each wing loop only at
one endpoint (`gap_arc_meet_wingLoopRight/Left`:
`G ∩ J_R = {R}`, `G ∩ J_L = {i}`), and the gap contact
lies on neither loop
(`gap_contact_not_mem_wingLoopRight/Left`).  A forced
crossing is therefore equivalent to impossibility of
the configuration, with no intermediate conclusion;
fat equality alone does not force it (split-lobe), and
double gain `m = +1` plus joining plus incoherence
remains open and square-strength in that sector.
Computationally (`research/2026-12-25-nesting-crossing.py`,
float): the dumbbell assembly's four simplicity
crossings classify as two gap-arc/right-wing, one
left/right-wing, one right-wing/far-arc, plus gap-arc
crossings of both rotated wings -- exactly the
forbidden crossings -- while admissible split-lobe has
none.  The segment form of nesting is proved instead:
a separating wing loop meets the prediction segment
(`segment_meets_wingLoopRight/Left`), never at the gap
contact, and on the exterior side the meeting point
has `ρ ≤ 0`
(`exists_segment_nonpos_of_separates_right/left`), so
separation forces two distinct segment exits
(`exists_two_segment_nonpos_of_separates_exterior`).
Segment interiority cannot substitute for interior
preconnectedness: it is vacuous, the gap contact being
a curve point on the open segment
(`not_segmentInterior_of_gap_contact`).  Sector
summary: `m = -1` fat realized except joining,
`m = 0` tight killed conditional on winding, `m = +1`
double gain open.  Route (2), C4, and ROOT remain OPEN.

**Common-winding pocket / contact-order lemma
(December 25, thirty-sixth pass): conditional, with
pocket and contact order killed as closers.**
[`PocketContactOrder.lean`](../SquarePeg/PocketContactOrder.lean)
(488 lines).  Common winding is not separation:
separation of the predictions is the winding
difference (the coupling), a sphere surrounding both
predictions does not separate them
(`not_separates_sphere`), and joining already excludes
separation of the exterior loop unconditionally, the
prediction image lying in the interior and avoiding
the loop (`predImage_avoid_wingLoopRight/Left`,
`not_separates_right/left_of_joining`).  Both
predictions in a pocket `w != 0` is compatible with a
joining prediction path travelling inside the pocket;
excluding the pocket needs the Jordan fact that the
wing loop's bounded face misses the interior, which
the `Sectors` axioms do not state, and the common
winding value cannot even be stated without a winding
API.  Contact order is strict but unforced: gap and
far contacts have distinct segment parameters
(`contact_params_ne`, `contact_order_dichotomy`), the
segment sign pattern has the exact dichotomy
nonnegative everywhere or two zeros bracketing a
negative point (`segment_rho_dichotomy`), and either
order with the interior/exterior/interior pattern is
compatible with sign-incoherence
(`abstract_contact_order_incoherent`).  Rotation
exchanges the loops (`rotate_wingLoopRight`), and
separation forces a third segment exit distinct from
both contacts when the far contact is off the loop
(`exists_three_segment_nonpos_of_separates_right`).
Float (`research/2026-12-25-pocket-contact-order.py`):
admissible split-lobe and best candidate have exactly
two contacts, far before gap, signs `[1,0,1]`, common
wing-loop winding `0` on both loops, yet do not join;
pocket and order are independent of interior
preconnectedness and separation exclusion, and no
plane-topology hypothesis sees the liftability of the
prediction path to parent triples with pivot control.
Route (2), C4, and ROOT remain OPEN.

**Threaded spiral-corridor design (December 25,
thirty-seventh pass): conditional, with the bay/pinch
mechanism formalized and no realization obtained.**
[`SpiralCorridor.lean`](../SquarePeg/SpiralCorridor.lean).
A bay is any set with `ρ ≤ 0` on it (`IsBay`); pinch
strands `γ[a,b] ∪ γ[c,d]` are a bay (`isBay_pinchBay`).
If a bay separates the predictions, every preconnected
joining family contains a triple of height `≤ 0`
(`exists_height_nonpos_of_bay_separates`), so no joining
family inside the parent locus exists
(`not_joining_parent_of_bay_separates`,
`not_joining_parent_of_pinch_separates`), generalizing
sheet separation from the wing loops to an arbitrary
bay.  Both hypotheses are sharp: `{P}` separates but is
not a bay, `∅` is a bay but does not separate
(`separates_singleton_left`, `not_bay_singleton_left`,
`bay_empty`, `not_separates_empty`).  Conversely a
joining family threads a plane corridor for free, its
prediction image preconnected in the interior avoiding
every bay (`predImage_corridor`): corridor existence in
the plane is never the obstruction, liftability to
parent triples is.  Compact joining families have
positive height clearance (`exists_height_clearance`),
and disjoint compact pinch strands have positive
separation (`exists_strand_separation`), so the pinch
limit is strands touching, outside the simple-polygon
design space.  Float
(`research/2026-12-25-spiral-corridor.py`): the best
candidate's optimal route is the direct two-piece route
squeezing through the exterior slit between the
gap-arc initial strand and far-arc return strand at
depth `0.00013` -- the exterior bay closing to a
height-zero square limit, not an interior corridor
opening; the threaded contact-order-reversed redesign
clips against the rotated-wing barriers (simplicity
crossing, interior right contact, predictions exterior
winding `0/0`, crossings `1/1`), a 108-variant corridor
grid has 0 admissible, far-arc corridor insertions
leave the bottleneck unchanged, and east/north far-arc
replacements lose the predictions or simplicity.
Recorded search: 600 threaded perturbations 0
admissible, 600 best-candidate perturbations 86
admissible 0 joined, single-vertex scan 112 admissible
none joined.  Protected incoherence remains
unrealized; separation of the pinch bay is the Jordan
input the package does not supply.  Route (2), C4, and
ROOT remain OPEN.

**Pinch-bay separation / barrier-clip lemma (December
25, thirty-eighth pass): conditional, with pinch
separation killed as a package statement.**
[`PinchBay.lean`](../SquarePeg/PinchBay.lean).  Joining
is already a `UnitPair` hypothesis, and its prediction
image is an interior corridor avoiding every bay, so no
bay separates the predictions in the package
(`not_separates_bay_of_joining`,
`not_separates_pinchBay_of_joining`), whatever the
contact order or `NoExtra` barriers; pinch separation
in the designs is exactly their joining failure
restated.  Maximal-bay separation is exactly corridor
absence (`separates_maximalBay_iff_not_corridor`,
`InteriorCorridor`, `corridor_of_joining`,
`corridor_of_interior_preconnected`), and sub-bay
separation is strictly stronger
(`separates_mono`,
`separates_maximalBay_not_empty_of_not_corridor`).
Exterior rotated wings are bays
(`isBay_rotatedWingRight_of_exterior`, mirror left).
Every candidate route clips the pinch bay, clips the
maximal bay elsewhere, or is a corridor
(`route_clip_trichotomy`); the segment route always
clips at the contacts
(`segment_route_meets_maximalBay`,
`segment_between_contacts_dichotomy`,
`segment_clip_dichotomy`).  Pinch strands in the design
range are disjoint arcs (`pinch_strands_disjoint`) --
two disjoint arcs do not separate the plane (Alexander
duality, paper-level), and interior preconnectedness
refutes separation by every bay
(`not_separates_bay_of_interior_preconnected`): Jordan
input points the wrong way.  Closing the strands with
the between-segment gives a pinch loop whose separation
is the genuine linking content (`pinchLoop`,
`isBay_pinchLoop_of_segment_nonpos`,
`not_separates_pinchLoop_of_joining`); a winding
difference would supply it, no winding API exists in
Mathlib or the repo, and for a simple arc the difference
is zero.  Float (`research/2026-12-25-pinch-bay.py`):
best candidate and split-lobe far contact before gap
contact, segment winding signs `[1,0,1]`, pinch strand
distance `0.0002` positive, bottleneck `0.000133`
unjoined; threaded redesign predictions exterior
winding `0/0`.  Route (2), C4, and ROOT remain OPEN.


**Linking invariant for the prediction path (December
25, thirty-ninth pass): conditional, with plane-linking
candidates killed as package invariants.**
[`LinkingInvariant.lean`](../SquarePeg/LinkingInvariant.lean).
The natural closing arc is the segment `P--P*R` itself,
and it passes through the contacts it would link
(`closing_loop_meets_contact`): winding of
`q(T) ∪ segment` around a segment contact is undefined,
and push-offs differ by the contact contribution.  The
sector lift `ψ` has no values along `q`: its axioms
constrain only pairs with first point on the curve, and
modifying `ψ` off the curve by an arbitrary constant
preserves `Sectors`, calibration, `UnitPair`, the parent
locus, and the maximal component while shifting
`ψ (q t) Z` by that constant (`sectorsPsiOffCurve`,
`unitPair_sectorsPsiOffCurve`,
`psi_predPoint_sectorsPsiOffCurve`).  Corridor data alone
does not determine linking: upper and lower semicircle
corridors with the same endpoints avoiding the same
contact bay link it from opposite sides
(`abstract_corridor_linking_independent`), and the
component invariant that exists -- both predictions in
one interior component -- is supplied by joining itself
(`same_interior_component_of_joining`).  The blindness
package (`predImage_maximalComponent_blindness`,
`predImage_disjoint_bay`) certifies every invariant
factoring through the plane image is branch-independent,
and `Φ` is pivot-blind (`phaseDiff_eq_of_fst_snd_eq`).
What survives is `Φ` itself: canonical on the maximal
component, wall variation `β - α`, invariant under
joining-family choice
(`phaseDiff_image_maximalComponent`,
`phaseDiff_image_subset_maximalComponent`).  Its coupling
to height is exactly `PhaseHeightCompatibility`,
square-strength in the incoherent subcase
(`linkingCoupling_iff_phaseHeightCompatibility`,
`square_of_linkingCoupling`,
`not_linkingCoupling_of_no_square`); the labelled
`PinchLoopWinding` hypothesis likewise only forces its
own winding difference to vanish under joining
(`pinchLoop_winding_eq_zero_of_joining`).  Exact symbolic
script (`research/2026-12-25-linking-invariant.py`):
upper/lower argument lifts differ by one full turn,
segment passes through the contact at `τ = 1/2`.  An
independent read-only analysis concurred: q-image
invariants are undefined-or-trivial, and the next genuine
attack must live in triple space.  Route (2), C4, and
ROOT remain OPEN.



**Triple-space separation of halves (December
25, fortieth pass): conditional, with separation killed
as a closer.**
[`TripleSeparation.lean`](../SquarePeg/TripleSeparation.lean).
The closed pivot halves of a parent family are relatively
closed, and their closures meet inside the family exactly
in the wall slice (`closure_halves_inter_inter`); pivot
sign is constant on preconnected subsets of the off-wall
part (`sign_constant_offWall`).  Half-subfamily existence
is exactly the wall parents lying in one connected
component of one closed half
(`halfSubfamily_iff_connectedComponent`), so "the halves
separate the wall parents"
(`not_halfSubfamily_separates`) restates the protected
branch rather than excluding it.  Failure forces an extra
wall triple and both pivot signs
(`exists_extra_wall_of_not_halfSubfamily`), and every
joining family meets both open halves and contains an
extra wall triple (`joining_meets_both_open_halves`).  On
the maximal component the halves' closures meet only in
the wall slice, at a collapse point, or at a square
(`closure_halves_inter_maximalComponent`); under square
exclusion the halves are separated modulo collapse ends
(`closure_halves_inter_maximalComponent_of_no_square`).
None of this joins a half: the sine arc is compact, its
halves are closed with closures meeting exactly in the
three-point wall slice (`wallSlice_signFamily`), and no
preconnected subfamily containing both wall parents lies
in either half (`signFamily_no_half_subfamily`,
`signFamily_separation_no_halfSubfamily`).  The
conditional inputs that do pay are `Only` itself
(`halfSubfamily_of_only`) and one off-wall component
whose closure meets both wall parents
(`halfSubfamily_of_offWall_component_closure`), both
already isolated.  An independent read-only analysis
concurred: separation statements are tautological,
equivalent to `HalfSubfamily`, or `Only`-strength.  Route
(2), C4, and ROOT remain OPEN.


**Chart bundle for a polygon (December 25, forty-first
pass): conditional, with the Jordan content of `ChartData`
proved necessary and the remaining input isolated
exactly.** [`PolygonChart.lean`](../SquarePeg/PolygonChart.lean).
No `ChartData` is constructed for an explicit polygon: that
is a Jordan-plus-covering-lift formalization (signed `ρ`,
calibrated phase extension `α`, argument lifts `χ`/`ψ` on
two-dimensional domains) that neither Mathlib (no Jordan
curve theorem, no winding API, covering lifts only for
simply connected domains) nor the repo (path-family lifts
only) supplies.  What is proved: winding dichotomy
(`chartData_winding_interior`, `chartData_winding_ext`) --
argument change of `γ - Z` over one period is `2π` at
every `ρ Z > 0` point and `0` at every exterior point off
the curve, so `ext` is forced (`chartData_ext_eq`), the
sign of `ρ` is the winding sign, and `ρ > 0` is nonempty
(`chartData_exists_rho_pos`); the phase is continuous on
the exterior (`chartData_alpha_continuousOn_ext`), derived
from the `χ` lift.  Equivalence
(`chartData_iff_jordanLiftData`): `ChartData` is exactly a
signed test vanishing on the curve with winding signs, a
calibrated phase continuous on `{ρ ≤ 0}`, and the two
argument lifts with normalizations -- those are the
irreducible remaining input for any polygon.  `Reading`
winding algebra: `change_mul`, `change_cross`,
`reading_of_windings` (full-period condition is exactly
equality of windings around `P` and `P * R`),
`gap_change_int`, and a single-crossing criterion
(`change_eq_neg_two_pi_of_crossing`) giving gap change
`-2π` from third-quadrant start, positive-axis avoidance
up to a negative-real contact, negative-axis avoidance
afterwards, and upper-half-plane exit (exit condition
necessary: backtracking countermodel otherwise).
Split-lobe polygon checks
(`research/2026-12-25-polygon-chart.py`): exact in
`Q(√3)` -- marks, avoidance, winding `+1` around both
predictions, one segment crossing per arc, cross agreement
in third quadrant, crossing-criterion sign conditions
(contact parameter approx `0.527032`, exit vertex at
`53/100`); numerical change `-2π`/`+2π`/`0`.  So
split-lobe `Reading` exists modulo polygon curve data
(continuity, periodicity, period injectivity, marks,
avoidance) not formalized in Lean for the 21-segment
polygon; its `NoExtra` and `T`-joining fail regardless
(pass 29), so no promotion is claimed.  An independent
read-only analysis concurred: no field alone is
Jordan-strength, the coupling is; `ρ`/`α` are constructible
given `γ` plus one winding-`1` point (sign-by-winding
distance, Tietze extension), leaving lift existence plus
`gap_norm` as the named remainder.  Route (2), C4, and
ROOT remain OPEN.

**Lift/pivot coupling for the prediction path (December
25, forty-second pass): conditional, with pivot-sign,
height-floor, and leg-floor coupling killed as
formalisms.** [`LiftPivotCoupling.lean`](../SquarePeg/LiftPivotCoupling.lean).
The phase difference `Φ t = φ y - φ x` is pivot-blind
(`phaseDiff_eq_of_pivot_eq`): the crossing condition
itself cannot see pivot sign, so any coupling must come
from which triples the locus contains.  Genuinely, a
crossing triple in the maximal component has positive
height (`phase_crossing_height_pos`), exact pivot
trichotomy (`phase_crossing_pivot_trichotomy`), and under
the crossing normalizations `|Φ| ≥ 1/4` there while `Φ`
vanishes at collapse points, so it is never a collapse
point and has positive leg
(`phase_crossing_not_collapse`) -- crossing triples stay
away from collapse ends pointwise; they do not produce an
end.  Abstract kill
(`abstract_crossing_both_pivot_signs`): the folded arc
carrying the bump phase (`bumpPhase`, values `0, 1, 0, 0`
at marks `b, r, c, s`, periodic, gap turn `1`, wing turn
`0`, left phase difference `0`;
`bumpPhase_foldArc_values`: phase difference `0` at the
left wall parent, more than `1/2` at the extra triple,
`-1` at the right wall parent) is compact, preconnected,
sign-incoherent, ordered, with height and leg floors `1`,
and the half-turn crossing is attained in *both* open
pivot halves.  No argument from triple-space topology,
order, floors, periodicity, gap turn, and wing turn
forces the crossing into one half, onto the wall, or to
small height or leg; crossing location is determined by
where along the arcs `φ` accumulates, pivot sign by branch
pairing, and `α, β` see only net wing increments.  A
paying coupling (crossing implies a non-collapse end) is
exactly `PhaseHeightCompatibility`, square-strength in
the incoherent subcase (pass 30).  An independent
read-only analysis concurred, including the pointwise
protection direction and profile-shape countermodels with
crossing only in one half.  Route (2), C4, and ROOT remain
OPEN.

**ρ/α construction from γ plus a winding-1 point
(December 25, forty-third pass): conditional -- ρ needs
the winding dichotomy, α is constructed exactly from a
winding-1 point.**
[`RhoAlphaConstruction.lean`](../SquarePeg/RhoAlphaConstruction.lean).
Sign-by-winding distance `windingRho` is continuous and
vanishes exactly on the curve for any continuous periodic
`γ`, and `ρ > 0` forces winding `1` definitionally; but
`ρ < 0` forcing winding `0` is equivalent to
`WindingDichotomy` (winding `0` or `1` off the curve),
which is exactly necessary for the chart bundle
(`windingDichotomy_of_chartData`) and is the Jordan
content: the double cover has winding `2` at `0`
(`winding_doubleCover`) and the reversed circle, strip
injective, has winding `-1` (`winding_reversedCircle`).
Given the dichotomy, `windingRho` is the signed test with
exact winding signs (`continuous_windingRho`,
`windingRho_eq_zero_iff`,
`winding_eq_zero_of_windingRho_neg`).  The phase `α`, by
contrast, is not Schoenflies-strength: Tietze alone
extends only the `ℂ`-valued phase, with nonvanishing on
`{ρ ≤ 0}` the exact obstruction for that route
(`alphaExtension_iff_exists_nonvanishing_extension`), but
the bearing correction around a winding-1 point `Z₀`
supplies the degree-1 factor: the ratio of the calibrated
phase to `bearing (· - Z₀)` lifts to a real phase on the
curve, Tietze extends it, and calibration is exact
pointwise (`alphaExtension_of_winding_one`).  Conversely,
no calibrated phase exists on the whole plane
(`not_exists_alpha_univ`), and with no winding-1 point
`{ρ ≤ 0}` is everything, so
`alphaExtension_iff_exists_winding_one` holds with no
dichotomy.  Given curve hypotheses and the dichotomy,
`ChartData` is exactly `RemainingLiftData` -- `α` paired
with the `χ`/`ψ` lifts and `gap_norm`/`agree_norm`, `ρ`
constructed (`chartData_iff_remainingLiftData`); a
constructed `α` alone does not a priori give `χ` for that
fixed `α`, and `χ` carries the dichotomy inside it.  An
independent read-only analysis concurred and supplied the
bearing correction.  Route (2), C4, and ROOT remain OPEN.

**χ/ψ lift existence / gap-agree redundancy
(December 25, forty-fourth pass): redundancy closes with a
correction in each direction; lift existence isolated as
monodromy.**
[`LiftRedundancy.lean`](../SquarePeg/LiftRedundancy.lean).
`gap_norm` is derivable for a *given* `χ` with no
normalization: the gap defect is a constant integer `n` on
the strip (`gap_defect_int`), and the swapped pair
`(1/2, 1)` against `(0, 1/2)` evaluates it to `-n` by
periodicity, so `n = 0` and the exact gap formula holds for
every exterior lift (`gap_eq`, `gapNorm_of_twoLifts`) --
`χ` is self-normalizing because a constant integer shift
cancels in the antisymmetric difference.  `agree_norm` is
not derivable for a given `ψ`: `ψ + 1` on the unit-circle
bundle satisfies the same continuity and lift fields and
violates agreement everywhere
(`agreeNorm_not_of_psi_add_one`); but the agree defect is a
constant integer on the strip (`agree_defect_const`), so
shifting `ψ` by that constant makes agreement exact, and
`RemainingLiftData` is exactly `TwoLifts` -- `α` paired
with the two lifts, no normalizations
(`nonempty_remainingLiftData_iff_twoLifts`).  Two pass-43
hypotheses are removable: `windingRho` is continuous and
vanishes exactly on the curve under the curve hypotheses
alone (`continuous_windingRho`, `windingRho_eq_zero_iff`;
off the curve the winding is a locally constant integer),
and the dichotomy is a consequence of the lifts, not an
input -- a `χ` lift at `X` off the curve forces
`winding γ X = 0` by the `s`-loop (`winding_eq_zero_of_chi_at`),
so where the winding is not `1` it is `0`
(`windingDichotomy_of_twoLifts`); dually a `ψ` lift at `Z`
forces `winding γ Z = 1` (`winding_eq_one_of_psi_at`), so
both sign domains are maximal.  Given only the curve
hypotheses, `ChartData` is exactly `TwoLifts`
(`chartData_iff_twoLifts`).  Lift existence itself remains
open and is now exact monodromy: the circle-valued maps
must have degree zero on every loop in their domains;
dichotomy settles the fixed-point loops, but the chord-loop
degree `deg bearing (γ (u + δ) - γ u) = 1`, exterior
`X`-loop winding around a boundary point equalling winding
around an interior point, and interior `Z`-loop winding
around a boundary point vanishing are filling
(Jordan/Schoenflies) statements, and sufficiency needs
covering-lift theory on domains whose local
path-connectedness dichotomy does not supply.  An
independent read-only analysis concurred and supplied the
degree-identity decomposition.  Route (2), C4, and ROOT
remain OPEN.

**Pinch-loop linking from phase/pivot data
(December 25, forty-fifth pass): conditional, with the
winding difference defined exactly and forced to zero for
the canonical contacts.**
[`PinchLoopLinking.lean`](../SquarePeg/PinchLoopLinking.lean).
The pinch-loop winding difference around `P` versus
`P * R` -- pass 39's named `PinchLoopWinding` input -- is
now a definition (`pinchWind`, `pinchWindDiff`: argument
change along the arc between contacts plus the straight
segment return, in turns) with an exact formula
`pinchWindDiff A u v τu τv = φ v - φ u`
(`pinchWindDiff_eq`).  The segment return contributes
nothing around either prediction, being a positive real
multiple of a fixed vector from each
(`segReturn_change_P`, `segReturn_change_PR`); the arc
contributes the phase excursion, `φ` being the argument
lift of the Möbius ratio (`arc_change_diff`).  Contact
order along the segment does not appear.  At contacts the
difference is the difference of half-integer levels
(`pinchWindDiff_contacts`), and a same-level pair -- gap
contact and far contact at the same level -- always exists
(`exists_same_level_contacts`, the pair the pass-27 proof
already constructs), so some pinch loop through genuine
contacts has winding difference exactly zero
(`exists_pinchWindDiff_eq_zero`).  Nonzero difference
requires different-level contacts, i.e. `φ` overshoot on
one arc; the `Φ` wall variation `β - α` (wing increments,
disjoint from the contact arcs), contact order, and pivot
data do not force it.  Individual pinch windings at
genuine contacts are integers (`pinchWind_int`), the
complementary loop negates the difference under
calibration (`pinchWindDiff_complementary`), and granting
the named separation hypothesis, joining plus a bay
between-segment forces contact levels to agree
(`phi_eq_of_joining_of_bay_segment`) -- different-level
contacts then require the between-segment to re-enter the
interior.  The pass-39 hypothesis as stated is vacuous:
it quantifies over the empty loop, so it forces its
integer to zero by itself (`pinchLoopWinding_eq_zero`).
Float check (`research/2026-12-25-pinch-loop-linking.py`):
split-lobe and the best candidate have unique same-level
contacts, pinch winding `1` around both predictions, `0`
around the slit midpoint, complementary winding `0` --
the loop separates the slit from the predictions, not the
predictions from each other.  The surviving invariant is
the common winding, whose coupling to pivot/height is
already square-strength.  An independent read-only
analysis concurred and supplied the vacuity observation.
Route (2), C4, and ROOT remain OPEN.

**Chord-loop degree / filling degree identities
(December 25, forty-sixth pass): conditional, with the
identities formalized and proved necessary, the chord
degree shown to be a sign, and the sign itself not forced
by the curve hypotheses.**
[`ChordDegree.lean`](../SquarePeg/ChordDegree.lean).
The chord degree `chordDeg γ δ` (argument change of
`u ↦ γ (u + δ) - γ u` over one period, in turns) is an
integer for `δ ∈ (0, 1)` (`chordDeg_int`), continuous in
`δ` (`continuousOn_chordDeg`), hence constant
(`chordDeg_const`), periodic in `δ` with period `1`
(`chordDeg_add_one`); the symmetry `δ ↦ 1 - δ` and
reversal `δ ↦ -δ` identities are corollaries of constancy
plus periodicity, not independent oddness
(`chordDeg_one_sub`, `chordDeg_neg`).  Transporting the
repo's directed chord degree
(`ChordAngle.directed_degree`: strip lift with signed
half-turn swap increment) along `Γ (exp θ) = γ (θ / (2π))`,
the chord loop lift changes by two swap increments, so
chord degree is constantly `m ∈ {1, -1}` under continuity,
periodicity, and strip injectivity alone
(`exists_chordDeg_eq_pm_one`).  The sign is not forced by
those hypotheses: unit circle degree `1`
(`chordDeg_circle`), reversed circle -- satisfying all
three -- degree `-1` (`chordDeg_reversedCircle`,
`reversedCircle_curve_hypotheses`), and the reversed
circle fails the dichotomy, winding `-1` at `0`
(`not_windingDichotomy_reversedCircle`).  Whether dichotomy
or a winding-`1` point forces `m = 1` elementarily is the
remaining filling content (rotation index of a Jordan
parametrization); no proof from the formalism isolated so
far identifies the sign from the winding.  The three
filling identities are named predicates
(`ChordDegreeOne`, `ExteriorFilling`, `InteriorFilling`,
via `loopWind` and `alphaDeg`) and `TwoLifts` implies all
three: chord loop in the `χ` domain gives degree `1`
(`chordDeg_eq_one_of_twoLifts`,
`chordDegreeOne_of_twoLifts`; degree `-1` excludes the
bundle, `not_nonempty_twoLifts_of_chordDeg_neg_one`);
exterior loop winding around a boundary point equals the
phase degree (`exteriorFilling_of_twoLifts`, with
`alphaDeg_curve = 1`); interior loop winding around a
boundary point vanishes (`interiorFilling_of_twoLifts`).
Sufficiency is not proved: degree vanishing on the three
loop families does not construct lifts without
covering-lift theory and local path-connectedness of the
lift domains, which dichotomy does not supply.  An
independent read-only analysis concurred and located the
directed-degree machinery.  Route (2), C4, and ROOT remain
OPEN.

**Common-winding pocket coupling (December 25,
forty-seventh pass): conditional, with coupling killed as a
formalism and the common winding given an exact formula.**
[`CommonWinding.lean`](../SquarePeg/CommonWinding.lean).
Pass 45 killed the pinch-loop winding difference (zero at
same-level contacts); the surviving common value `w` is `1`
in both designs.  Under `UnitPair` it has the exact formula
`pinchWind A x y τx τy P = (ψ (γ y) P - ψ (γ x) P) + (y - x)`
(`pinchWind_eq_psi_add_P`, likewise at `P * R`), because
calibration makes `t ↦ ψ (γ t) Z + t + 1/2` an argument lift
of `γ t - Z` (`arc_change_eq_psi`) and the segment return
contributes nothing at either prediction.  Contact positions
and contact order do not enter (`pinchWind_tau_indep_P`).
The complementary sum `w + w' = 1` holds with no contact
hypothesis (`pinchWind_add_complementary_P`); at the
canonical same-level contacts `w` is an integer, equal at
both predictions (`exists_commonWind_int`).  But `w` is
exactly the `ψ`-excursion over the contact arc up to the
known term `y - x` (`pinchWind_P_eq_one_iff`,
`pinchWind_P_eq_zero_iff`), which the package constrains
only modulo `1` at the endpoints and in total over a period
-- the pass-30 integer freedom.  Height coupling is killed
concretely by `ρ`-rescaling: wall height below any
prescribed `ε` in a genuine package, same locus, same `w`
formula (`commonWind_height_blind`).  The abstract folded
arc, sign-incoherent with height/leg floors `1`, carries
assigned loop winding `0` and winding `1` around `P`
(`abstract_commonWind_incoherent`).  The bound `w ∈ {0, 1}`
needs Jordan-loop input, named `PinchJordanBound` (with
`PinchLoopEmbedded`); both loops embedded then gives the
dichotomy `(w, w') = (1, 0)` or `(0, 1)`
(`commonWind_dichotomy_of_jordanBound`), and which
alternative holds is pocket position of the arc, plane data
of the `Reading` blind to the joining family as `Φ` was
pivot-blind.  Float check
(`research/2026-12-25-common-winding.py`): designs `w = 1`;
toy Jordan bay polygons with the same contact order and
total winding `1` realize `w = 1` and `w = 0`; a non-simple
spiral realizes `w = 2`, `w' = -1`, so the bound is not a
consequence of the complementary sum.  Coupling `w` to
pivot sign or `HalfSubfamily` would require linking
`T`-liftability to `ψ`-excursion on the contact arc, the
same square-strength gap as `PhaseHeightCompatibility`.
An independent read-only analysis concurred.  Route (2),
C4, and ROOT remain OPEN.

**Sign identification m = 1 from a winding-1 point
(December 25, forty-eighth pass): conditional, with the
reduction to a local winding statement proved and the local
statement isolated as the Jordan content.**
[`SignIdentification.lean`](../SquarePeg/SignIdentification.lean).
Pass 46 left the chord degree a sign `m ∈ {1, -1}` with the
sign unidentified.  Winding is constant along any segment
avoiding the curve (`winding_eq_on_segment`: continuous and
integer-valued), vanishes strictly east of the curve
(`winding_eq_zero_of_re_gt`, via the lift
`arg (-(γ s - Z)) + π`; `exists_winding_eq_zero_east`), and
a point of nonzero winding has points of the same winding
arbitrarily close to the curve
(`exists_winding_near_range`, first crossing of the segment
to a far eastern point; `exists_winding_one_near_range`).
Hence the named local hypothesis `LocalWindingSign` -- near
every curve point, winding off the curve is `0` or the chord
degree -- implies the sign identification
(`chordDegreeOne_of_localWindingSign`,
`winding_ne_one_of_chordDeg_neg_one`), globalizes to every
winding value being `0` or the chord degree
(`winding_eq_zero_or_chordDeg_of_localWindingSign`), and at
chord degree `1` is exactly the winding dichotomy
(`localWindingSign_iff_dichotomy_of_chordDeg_eq_one`).  It
is not vacuous: `TwoLifts` implies it
(`localWindingSign_of_twoLifts`).  What is not proved is
`LocalWindingSign` from the curve hypotheses: it is the
Jordan-arc separation content (near a curve point the
winding takes only the values `0` and `m`), and the
support-point first/last-crossing computation does not
supply it -- it pins the outer arc's argument change at an
intermediate level, while the middle arc's change, where a
winding-`1` point east of the level registers, is the
uncontrolled term.  Route (2), C4, and ROOT remain OPEN.

**PL polygon curve data for split-lobe
(December 25, forty-ninth pass): close for the stated
target -- the split-lobe `Reading` is now unconditional
in Lean.**  [`SplitLobe.lean`](../SquarePeg/SplitLobe.lean).
The 21-segment split-lobe polygon is formalized as a
piecewise-affine curve `γ`: continuity
(`continuous_γ`, finite pieces glued at junctions),
period `1` (`γ_periodic`, via `AddCircle.liftIco`),
strip injectivity (`γ_inj`), marks `γ (1/2) = Rsl`,
`γ (3/5) = i` (`γ_half`, `γ_three_fifths`), and
prediction avoidance `γ t ≠ P, P * Rsl` (`γ_avoid`).
All segment combinatorics are exact `ℤ[√3]` `decide`
certificates on scaled-by-20 integer vertices:
supporting-line separation of every nonadjacent segment
pair, adjacent and wrap determinant nonvanishing, and
predictions off every segment supporting line; no
`native_decide`.  The cross-product argument change is
computed arc by arc with the pass-41 single-crossing
criterion: gap arc `-2π` (`gap_change`; segment-4
contact at negative real part, segment-6 imaginary zero
at positive real part), far arc `+2π` (`far_change`;
reversed segment-16 contact, segment-14 zero at
positive real part), where the sign of the real part at
each imaginary zero is a `ℤ[√3]` resultant sign
certificate.  New change split and reversal lemmas
(`change_split`, `change_reverse`) give full-period
change `0` (`cross_change_full`), and `reading_of_data`
then yields an unconditional `Reading` with `r = 1/2`,
`c = 3/5`, `R = Rsl` (`splitLobe_reading`).  Scope is
chart data only: the polygon still fails `NoExtra`
(reversed contact) and `T`-joining, so no `UnitPair`
promotion follows, and `ChartData` for an explicit
polygon remains unconstructed.  Exact certificate mirror:
`research/2026-12-25-split-lobe-pl.py`.  Route (2), C4,
and ROOT remain OPEN.

**Tentacle φ-excursion realization / exclusion
(December 25, fiftieth pass): conditional, with the
exterior fat equality now unconditional; no sector bound
and no realization.**  [`TentacleWinding.lean`](../SquarePeg/TentacleWinding.lean).
Separation from a nonzero winding *difference* is not
Jordan content: the wing-loop winding numbers
`wingWindRight`/`wingWindLeft` are integers off the loops
(`wingWindRight_int`, endpoint bearing comparison), their
difference at the predictions is exactly the coupling
`α - β⁽ⁱ⁾` resp. `β - α⁽⁺ⁱ⁾`
(`wingWindRight_sub_eq_coupling`), and winding is constant
on any preconnected set avoiding the loop
(`wingWindRight_eq_of_preconnected_avoid`, continuity of
argument change in the point plus integer constancy).
The prediction corridor avoids the exterior loop, so
`exterior_coupling_eq_zero_unconditional` deletes
`WingLoopWinding` from pass 33's chain and the tight
double spiral is killed with no named hypotheses
(`not_unitPair_of_couplings_ne_zero_unconditional`).  The
rotation identity `wingWindLeft Z = -wingWindRight (-iZ)`
makes the interior coupling a rotated-prediction winding
difference of the exterior loop
(`interior_coupling_eq_rotated_winding`); both couplings
vanish if `-iP, -i(P*R)` lie in one preconnected set
avoiding the right loop
(`both_couplings_eq_zero_of_rotated_avoid`) -- rotated
pocket position is the exact obstruction, genuinely
nonzero in the dumbbell assembly (interior coupling `1`).
Under the named `WingLoopJordanBound`, tentacle matching
holds at each prediction separately
(`abs_wingWindRight_le_one`), distribution between the
predictions included.  Every half-integer level between
arc endpoint phases is a segment contact
(`exists_contact_of_level_between`).  The abstract
coupling model of pass 32 still leaves the sector
unbounded, consistent with all of the above.  Float
designs (`research/2026-12-25-tentacle-winding.py`): a
right-wing finger loop around `i(P*R)` realizes
`β⁽ⁱ⁾ = 3/4` admissibly (simple, `NoExtra` contacts
endpoint-only, predictions interior, crossings `1/1`) but
unjoined, halves unjoined; the matching left-wing finger
around `P*R` realizes `α = 3/4` simply but makes `P*R`
exterior with extra contacts on both wings; the
compensated pair is simple with fat equality
`α = β⁽ⁱ⁾ = 3/4`, yet `P*R` exterior and contacts extra.
Excursion on one side is cheap; excursion with
interiority, `NoExtra`, and joining simultaneously was
not obtained, and exclusion needs the rotated-pocket
position or liftability input.  Route (2), C4, and ROOT
remain OPEN.

**Chart-bundle lift existence for split-lobe
(December 25, fifty-first pass): conditional; winding-`1`
predictions and the `α` extension constructed, `χ`/`ψ`
lifts remain the Jordan content.**
[`SplitLobeChart.lean`](../SquarePeg/SplitLobeChart.lean).
New quadrant-tracking infrastructure: on an affine segment
avoiding the origin the argument change has the determinant
sign and magnitude `< π`
(`change_affine_mem_Ioo_of_det_pos/neg`, sine of the lift
difference plus IVT); quadrant intervals for `arg` from
coordinate signs (`arg_mem_Icc_of_quad_signs`, strictness
on the `q = -2`/`q = 1` sides essential since
`arg (-1) = π`); and a piecewise-affine tracking theorem
(`change_eq_of_quadrant_tracking`) reading the total change
off quadrant, determinant-sign, and propagation tables.
Applied to the 21 split-lobe segments with exact sign
tables (`quadP`/`detP`, `quadPR`/`detPR`), the curve winds
once around both predictions (`winding_P`,
`winding_P_mul_Rsl`).  Hence the calibrated phase extension
exists (`alphaExtension_splitLobe`, pass 43's construction
at the winding-`1` point `P`) and both predictions are
strictly interior for the constructed signed test
(`windingRho_P_pos`, `windingRho_P_mul_Rsl_pos`).  The
exact remainder is named, not constructed:
`chartData_splitLobe_iff_twoLifts` (pass 44's equivalence
instantiated) and the conditional assembly
`sectors_calibrated_of_twoLifts`.  The `χ`/`ψ` lifts need
PL Jordan input -- an interior contraction (shelling) for
`ψ`, an exterior collar parametrization for `χ` paired
with its own `α` (the `α` above is not automatically
paired); a winding dichotomy for the polygon via explicit
triangulation is the gate.  Exact script
`research/2026-12-25-split-lobe-chart.py` mirrors the
tables, ray-casting windings `1`/`1`, and chord
half-period tracking giving chord degree `1` exactly
(not formalized in Lean).  Split-lobe still fails
`NoExtra` and `T`-joining.  Route (2), C4, and ROOT
remain OPEN.

**Triangle winding lemma + split-lobe dichotomy
(December 25, fifty-second pass): close for the dichotomy;
`WindingDichotomy` for the split-lobe curve unconditional,
`χ`/`ψ` lifts still open.**
[`TriangleWinding.lean`](../SquarePeg/TriangleWinding.lean).
Segment argument change `segChange` with sign, magnitude
`< π`, antisymmetry, and the determinant-zero case
(`segChange_pos_iff`, `segChange_abs_lt_pi`,
`segChange_antisymm`, `segChange_eq_zero_of_det_eq_zero`).
Oriented CCW triangle boundary change is `2π` strictly
inside and `0` outside (`triangle_segChange_sum`; points
on boundary segments excluded by `SegClear`).  The
ear-clipping triangulation `tri` (19 CCW triangles,
`tri_ccw` by `ℤ[√3]` `decide` certificate) has pairwise
separating-edge certificates for all 171 pairs
(`sepTriCheck`), so interiors are disjoint
(`not_triInside_both`, via barycentric coordinates) and
the indicator sum `indSum` lies in `{0, 1}`
(`indSum_eq_zero_or_one`) -- disjointness alone suffices,
no union or area identification needed.  Polygon winding
decomposes into the 21 segment changes
(`winding_eq_sum_segChange`); the triangle sum equals the
polygon sum by reversed diagonal pair cancellation
(`sum_tri_segChange`); off the curve and off every
diagonal, winding equals the indicator sum
(`winding_eq_indSum_of_clear`).  Perturbation along
`(10, 1)`, transverse to all 18 diagonals
(`diagDetCheck`), moves any off-curve point off the
diagonals without changing winding
(`exists_perturb_off_diagonals`).  Hence
`windingDichotomy_splitLobe` unconditional, `ρ > 0` iff
winding `1` and `ρ < 0` iff winding `0` off the curve
(`windingRho_pos_iff`, `windingRho_neg_iff`), and
interior/exterior characterizations by triangle
containment (`winding_eq_one_iff_exists_triInside`,
`winding_eq_zero_iff_forall_not_triInside`).  The
dichotomy gate for `ChartData` is removed; `TwoLifts`
(`χ`/`ψ` lift existence) is still not constructed.
Exact script `research/2026-12-25-triangle-winding.py`
verifies the triangulation, edge pairing, area sum,
separating certificates, and indicators.  Split-lobe
still fails `NoExtra` and `T`-joining.  Route (2), C4,
and ROOT remain OPEN.

**Pass 53 • Two anchors and obligatory short crosscuts (paper).**
[Proof and review](../research/c4-two-anchors-and-crosscuts.md) ·
[exact polygon check](../research/split-lobe-crosscut.py).
From a winding-one point, two reference arguments per side and
transport along clear parameter arcs supply both lifts of pass 44,
including on boundary pairs. This gives split-lobe ChartData on
paper. It adds no Lean certificate, NoExtra or parent joining.
For an actual UnitPair the gap n forces at least |n| interior
crosscuts with disjoint interiors, each of length at most one,
each meeting the prediction image of every joining family.
At such a hit a wall pivot implies leg < 1/√2, while leg ≥ 1
implies pivot displacement > √2−1. For split-lobe the minimum
threshold length is (√3−1)/2 by exact projection checks.
A clearance upper bound is insufficient for a noncollapse end.
Next study the preimages of a shortest cut, especially whether
a sequence approaching an end can retain positive leg. Route (2),
C4 and ROOT remain OPEN.

**Pass 54 • [Endpoint flatness and ordered collapse](../research/c4-cut-endpoint-flatness.md) (paper).**
On a fixed shortest chord of length δ, genuine predictions approaching
an endpoint with a tangent line force a square. Otherwise collapse
requires limsup β ≥ δ/(4(1+δ)), improved to 1/6 off the disk rim.
An explicit rough Jordan arm permits ordered collapse on a shortest
cut without the full joining hypotheses. A connected family crosses
each thin band in the compactified graph, but its limiting crossing
can be a singleton. Still needed is reach to a controlled endpoint
from the parent equations. No new Lean certification. C4 and ROOT open.

**Pass 55 • [Two anchored lifts and Jordan separation](../research/c4-lean-continuation.md) (Lean).**
[AnchorTransport](../SquarePeg/AnchorTransport.lean) and
[WindingClassification](../SquarePeg/WindingClassification.lean)
exclude both a common divisor greater than one and two distinct
nonzero winding values. The unique nonzero winding is the chord
degree, a sign. [JordanChart](../SquarePeg/JordanChart.lean)
proves the local winding sign, full complement separation and
existence of a calibrated chart on the exact range of any circle
embedding, reversing orientation if needed.
[SplitLobeAnchors](../SquarePeg/SplitLobeAnchors.lean) completes
the lift obligation of passes 51–53. The polygon still fails
NoExtra and joining. The older entries describe the state at
those passes.

**Pass 56 • [Genuine pinches and shortest cuts](../research/c4-lean-continuation.md) (Lean).**
For a UnitPair, [ExteriorBridge](../SquarePeg/ExteriorBridge.lean)
gives opposite-arc contacts on the open prediction segment, with
an exterior gap and equal phases. The complementary common windings
are exactly 1 and 0. The simple-loop proof needs the actual closing
contacts and correct order. It does not validate the broader
abstract pinch predicate. [CutFamily](../SquarePeg/CutFamily.lean)
and [CutApplication](../SquarePeg/CutApplication.lean) prove the
threshold family and actual prediction hits of pass 53 and the
conditional endpoint test of pass 54, adding the two-cone criterion
off the rim. Endpoint access is still needed.

**Pass 57 • Compact parent obstructions (paper with exact checks).**
[Euclid’s polygon](../research/c4-compact-component.md) defeats
phase-height compatibility with a maximal circle of genuine parents,
NoExtra, Only and positive floors. [Gauss’s variant](../research/c4-incoherent-component.md)
also defeats both half-subfamilies. It has extra pivot crossings.
Erdős independently checked the first component and Euclid the
second. [Rational regression tests](../tests/test_compact_parent_certificates.py)
run both certificates. Each polygon has a separate square. The
protected square-free branch still needs a global argument.

**Pass 58 • [Prescribed means and continuation](../research/c4-lean-continuation.md) (Lean).**
[DiagonalMeans](../SquarePeg/DiagonalMeans.lean) forces a genuine
cyclically ordered midpoint match at every pair of admissible
diagonal parameter means. [BalancedContinuum](../SquarePeg/BalancedContinuum.lean)
gives a compact connected rotation-invariant family with a positive
floor on all six distances. The discrete index of
[TurnCycle](../SquarePeg/TurnCycle.lean) and [GapCycle](../SquarePeg/GapCycle.lean)
is 2 modulo 4 under the alternating nonvanishing test hypotheses.
[GapContinuation](../SquarePeg/GapContinuation.lean) gives connected
crossings for moving ray targets. [LevelCrossing](../SquarePeg/LevelCrossing.lean)
gives an exact physical level by allowing the target to depend
continuously on the configuration. No selection of a path of roots
is used.

**Pass 59 • [Three shapes at one fixed side](../SquarePeg/PrincipalSweep.lean) (Lean).**
With squares excluded, every sufficiently small positive first
side admits one compact connected set of ordered midpoint matches
containing a strict acute rhombus, a strict obtuse rhombus and a
long-first rectangle. [BandLocalization](../SquarePeg/BandLocalization.lean)
fixes both integer offsets to zero. Two omitted values of the
[shape coordinate](../SquarePeg/CornerShape.lean) and a deformation
in parameter order enforce the required real corner turns. A
connecting configuration can still be a collinear parallelogram.
Two separately vanishing tests on this set give no joint zero.

**Pass 60 • [Local projection and graph tip square theorems](../research/c4-lean-continuation.md) (Lean).**
[ShortRectangleFamily](../SquarePeg/ShortRectangleFamily.lean)
turns square exclusion into a connected family on arbitrarily
short arcs spanning from a fixed positive size to below any
specified smaller size. [Weakly projected neighborhoods](../SquarePeg/LocalProjectionSquare.lean)
rule this out even with flat stretches. [RecordTip](../SquarePeg/RecordTip.lean)
and [RoughTipSquare](../SquarePeg/RoughTipSquare.lean) allow
exceptional points with two separately projected arms, a strict
separating height and a restriction on repeated pairs of heights.
Gauss checked Euclid’s record argument, including the case of three
vertices on one arm. Nondecreasing width alone does not imply the
formal repeated-height condition. The next task is to localize the
required connected collapse at a single point and then rule it
out without the local hypotheses. C4 and ROOT remain open.

**Pass 61 • [A single site of rectangle collapse](../SquarePeg/RectangleLocation.lean) (Lean).**
Ramanujan’s interior-disk idea gives a dense set of forbidden second
vertices for sufficiently short rectangles whose four lifted turns
equal 1/4. [InteriorTurn](../SquarePeg/InteriorTurn.lean) and
[InteriorContacts](../SquarePeg/InteriorContacts.lean) prove the
angle bound and density. A finite cover by intervals between these
contacts and connected projection localize the family of pass 60.
Under square exclusion some fixed parameter t has a connected size
crossing in every neighborhood, at all sufficiently small prescribed
sizes there. No regularity of the curve is assumed. The threshold
can depend on the neighborhood and the family can depend on the
lower target. This excludes travel as the sole mechanism. The
point need not be a vertex. The next question is what forbids
stationary collapse on an arbitrary embedded arc. ROOT remains open.

**Pass 62 • [Simultaneous shape and size](../research/c4-nested-sweeps.md) (Lean).**
[SweepForcing](../SquarePeg/SweepForcing.lean) keeps the shape
direction in the left semicircle. The second side stays bounded by
the first. Relabeling twice where needed puts the four vertices on
a short arc. The relabeling extends continuously on the relevant
compact set, so the requests may depend on the relabeled quadruple.
[ForceComponent](../SquarePeg/ForceComponent.lean) extracts one
compact connected set answering every pair of continuous angle and
size requests. [DemandLevels](../SquarePeg/DemandLevels.lean) then
cuts by arbitrary continuous separators. [SweepExits](../SquarePeg/SweepExits.lean)
gives two equal-side witnesses and a principal rectangle. Rotating the
target towards a missing point can reintroduce an unwanted hit near a
flat. A nonprincipal endpoint instead forces a genuine intervening flat.

**Pass 63 • [One site and nested components](../SquarePeg/NestedSweep.lean) (Lean).**
[SkippedTurn](../SquarePeg/SkippedTurn.lean) gives a fixed sign at
the second vertex for the turn that skips the third. Interior and
[exterior contacts](../SquarePeg/ExteriorTurn.lean) then trap even
the nonrectangular members. [LocalizedSweep](../SquarePeg/LocalizedSweep.lean)
forces one parameter with the full conclusion of pass 62 in every
neighborhood. [PatchCompact](../SquarePeg/PatchCompact.lean)
supplies compact positive bands and [CompactAnchor](../SquarePeg/CompactAnchor.lean)
finds one common upper rectangle. Its components are nested as
the lower bound decreases to zero. [RadiusSweep](../SquarePeg/RadiusSweep.lean)
permits a prescribed maximum radius if strict local projections
hold off the point. The [double spiral](../research/c4-double-spiral.md)
is a paper counterexample to using the rectangle-only test on an
open-ended arc. Erdős supplied the construction. Scale checked the
lifts and excluded its lower exit, with an independent check by
Erdős. The arc is not a Jordan counterexample.

**Pass 64 • [Wall cuts and shifted chords](../SquarePeg/SweepWalls.lean) (Lean).**
[LocalRepeats](../SquarePeg/LocalRepeats.lean) localizes horizontal
rectangles between chosen height records on separately projected
arms. If all ordered parallelograms straddle the tip, each first or
last vertex close enough to the tip can be prescribed separately
throughout a connected direction sweep. A mixed sign test gives a
sweep confined to one mixed window. For common graph coordinates
with opposite strict height signs, [ProjectedAngles](../SquarePeg/ProjectedAngles.lean)
controls a full turn interval through clockwise configurations.
[SectorTip](../SquarePeg/SectorTip.lean) forces a match at each
prescribed outer vertex where the horizontal shift equals the
height lost on the first edge and the remaining drop is strictly
less than the horizontal run.

**Pass 65 • [Radial height square theorem](../SquarePeg/SectorSquare.lean) (Lean).**
The [new proof guide](../research/c4-nested-sweeps.md) gives the
precise options. Euclid proposed coupled inequalities on the two
radial ratios, independently reviewed by Gauss. The formal proof
uses [whole neighborhoods](../SquarePeg/SectorLimit.lean) to avoid
assigning the inner vertices to particular arms. [The algebra](../SquarePeg/SectorAlgebra.lean)
and [two-sided test](../SquarePeg/SectorTests.lean) exclude a
uniform lower height ratio above 2/11 on either arm or above
(5√5−11)/2 on both. A single sufficiently narrow positive ratio
interval also suffices. The conclusions do not require injectivity
of the pair of heights. The team checked the angle signs, compact
selections and algebra separately before integration. The next
objective is to control vanishing ratios and general stationary
arcs. The radial bounds alone allow both ratios to vanish.
The unrestricted joint zero and ROOT remain open.

**Pass 66 • [Connected shifts](../SquarePeg/ShiftCrossing.lean) (Lean).**
A second application of compact component selection puts the shifted
matches in a single family spanning the band. Opposite signs from two
first attainments place the inner vertices on separate open arms.
[The resulting step](../SquarePeg/ProfileSteps.lean) works at every
sufficiently small positive abscissa on either arm.

**Pass 67 • [Discrete peak bounds](../SquarePeg/ProfilePeaks.lean) (Lean).**
For peak heights P,Q through X at such a site, iteration gives
P²+PQ < 2XQ and the opposite bound. The [proof and examples](../research/c4-height-peaks.md)
explain what this adds when both height ratios vanish.

**Pass 68 • [Cost of drops](../SquarePeg/DropCost.lean) (Lean).**
An inward step from a record saves a quadratic term for the overlap
with the next interval. This proves a cumulative bound without a
variation hypothesis. [PeakSquare](../SquarePeg/PeakSquare.lean)
allows violations of any of the tests at arbitrarily small scales.
Euclid's sparse tent example and Gauss's check of the estimate are
paper work. Comparable peaks by themselves need not violate a test.

**Pass 69 • [Negative action](../SquarePeg/NegativeAction.lean) (Lean implication).**
Erdos's common-interval argument gives an area bound at all smaller
endpoints. A separate witness at each endpoint suffices. The negative
axis triples need not have been selected from the same component.
An outstanding task for the signed crossing approach is to supply
those samples. Another is to test deformations of the midpoint
equations while retaining control of the boundary. Neither approach
has closed C4 or ROOT.

**Pass 70 • [Integral of drops](../SquarePeg/DropIntegral.lean) (Lean).**
The positive difference of the past maximum and future minimum is
integrable. Its integral satisfies the cost condition of pass 68 on
every compact height set. The sparse tent estimates remain on paper.

**Pass 71 • [Moving both equations](../SquarePeg/MovingDefect.lean) (Lean).**
At each prescribed gap sum in (0,1) on a square-free chart, a
[connected set](../SquarePeg/RayEscape.lean) joins an exact midpoint
to full displacement, a consecutive coincidence or perpendicular
diagonals. [Short relabeling](../SquarePeg/RayPatch.lean) lets the
field depend on the short order at small spacing.

**Pass 72 • [Transverse saddle](../SquarePeg/SaddleSign.lean) (Lean implication).**
Euclid's strict secant argument gives a unique continuous critical
pair in the two transverse variables. The axial difference is positive
if it never vanishes on the specified open interval. Gauss's
[diagonal calculation](../SquarePeg/RayAlgebra.lean) identifies one
way to get the transverse equations. Establishing its hypotheses
along a general crossing is still open.

**Pass 73 • [An unequal-base trapezoid](../SquarePeg/Trapezoid.lean) (Lean).**
Choose minus the sum of the diagonals as the displacement field.
Full displacement collapses the outer base, impossible on a short
arc with positive gap sum. The remaining exit has perpendicular
diagonals and height equal to the mean of its base lengths. Its
nonzero displacement prevents concluding it is a square. Scale
independently checked the geometry. The proof needs connectedness
without any choice of paths.

**Pass 74 • [Four-point width](../SquarePeg/WidthSquare.lean) (Lean).**
[The proof guide](../research/c4-trapezoid-width.md) follows the
argument through the [strict projection estimate](../SquarePeg/TrapezoidWidth.lean).
Scale suggested the strip criterion. The distance bound is strict
at unequal bases, so a strip of width at most half the four-point
diameter suffices locally. An unrestricted counterexample requires
a fixed point with wider trapezoids in every neighborhood. This point
need not be the one from pass 62. The next question is whether one
can control displacement and size simultaneously. C4 and ROOT remain open.

## Proof tree

**Earlier C4 research, 2026-12-15** · [Critical returns K113–K115](../research/2026-12-15-c4-critical-returns.md) · [Paired angular transfer K105–K112](../research/2026-12-15-c4-paired-angular-transfer.md) · [Marked kite constraints K97–K104](#c4-g--marked-kite-constraints-and-essential-descent-december-15) · [Marked diagonal contacts](#c4-g--marked-diagonal-contacts-december-15) and [exact exchange length](#c4-g--one-exchange-length-and-ordered-four-contact-families-december-15)

```text
ROOT  Arbitrary planar Jordan curve
├── R1  Direct approximation / smooth parity
│   ├── Smooth and polygonal existence; compactness transfer [established]
│   ├── Fixed-size square on a subsequence → ROOT solved [established]
│   └── Universal noncollapse [OPEN; blocked by total collision]
├── R2  Regularity and spectral routes
│   ├── Rectifiable / finite p-variation p<2 / Liouville regular
│   │   └── Square existence for these classes [literature]
│   ├── Spectral action and shear identities [conditional / Lean algebra]
│   └── Energy alone excludes shrinkout [FAILED as standalone inference]
├── R3  Global topology / exact rectangle propagation
│   ├── Diagonal parity; endpoint exchange; rectangle extensiveness
│   ├── Finite completion rank [conditional geometry]
│   └── Abstract extensiveness implies iterated reach [FAILED in abstract model]
└── C   Active contradiction route
    ├── C1  Assume no nondegenerate square
    │   ├── Boundary area zero [elementary]
    │   └── Not Liouville regular [literature implication]
    ├── C2  Persistent signed-area / winding concentration
    │   └── Genuine opposite winding strands and nested crosscuts
    │       [paper-level reductions; hypotheses must be checked]
    ├── C3  Geometry of the actual strands and connectors
    │   ├── C3a  Ordered four-ray contacts / phase compactness
    │   ├── C3b  Weighted full-turn vs radial-variation budget
    │   │         [PR 189 recovery included here; conditional paper-level]
    │   ├── Narrow corridor alone forces square [FAILED]
    │   ├── Radial graph extraction from winding alone [FAILED]
    │   └── Fixed completion spiral blocks every connector [FAILED]
    ├── C4  ACTIVE: force protected exact contact geometry [OPEN]
    │   ├── C4a  Sliding reference interval + moving-disk contact degree
    │   │   ├── Closed two-ended channel in a proper subarc [IMPOSSIBLE]
    │   │   ├── Local signed passage degree n²; no seam choice [conditional]
    │   │   ├── Lifted angular gates isolate selected turn [conditional]
    │   │   ├── Low oscillation: extract radial control + opposite witnesses [OPEN]
    │   │   ├── Large oscillation alone forces thin strip [FAILED: corrugated coils]
    │   │   ├── Exact translated graph IVT + robust opposite-monotone degree [conditional]
    │   │   ├── Extract correlated profiles / stable degree box [OPEN]
    │   │   ├── Common-cone gap rigidity and parallel profile compactness [conditional]
    │   │   ├── Dense parallel stack alone forces square [FAILED: perturbed line stacks]
    │   │   ├── Three-corridor connector confinement / signed transfer [conditional]
    │   │   ├── Connectivity alone forces macroscopic return [FAILED]
    │   │   ├── Chord excursion banks and endpoint/area packing [conditional on C2]
    │   │   ├── Relative narrow strips OR exponential chord-layer concentration [conditional]
    │   │   ├── Adaptive three-chord selection bypasses layer obstruction [paper-level]
    │   │   ├── Bounded-aspect banks; opposite passage and common continuum [paper-level]
    │   │   ├── Nested shear propagation and quantitative witnesses [paper-level]
    │   │   ├── Independent genuine reference passages [EXTRACTION OPEN]
    │   │   ├── Protected periodic four-contact via Valerio theorem [conditional]
    │   │   ├── Quantitative area discrepancy vs fixed-size completion clearance [conditional]
    │   │   ├── Two-band logarithmic outward transfer; broad inner reference [conditional]
    │   │   ├── Mixed radial/angular contact boxes; padded fast rebound exclusion [conditional]
    │   │   ├── Concentric winding from fixed hollow concentration [FAILED]
    │   │   ├── Oblique turnaround, including arbitrarily thin affine bands [conditional]
    │   │   ├── Connected paired return alone forces contact [FAILED: two affine arms]
    │   │   ├── Thin-strip support witnesses; repeated-label periodic seam [conditional]
    │   │   ├── Ordered crosscut Hausdorff clustering and protected degree transfer [paper-level conditional]
    │   │   ├── Same-side cusp + separated wound references + slow outer ray alone [FAILED: local obstruction]
    │   │   └── ACTIVE: genuine global connectors force protected contact or winding budget [OPEN]
    │   ├── C4-G  Exact carrier + marked kite [ACTIVE alternative]
    │   │   ├── Positive exchange length, connected sweep crossing [Lean]
    │   │   ├── Marked inward/outward contact degree [paper-level]
    │   │   ├── K97–K99 Protected kite + strict short-side sweep gap [paper / Lean source]
    │   │   ├── K100–K101 Midpoint recut transfers only a spanning family [paper / Lean source]
    │   │   ├── K102–K103 Reverse lift and restricted inball-axis test [paper-level]
    │   │   ├── Isolated collinear point implies essential descent [FAILED inference]
    │   │   ├── K104 Minimum scale lower bound [paper]
    │   │   ├── K105–K107 Relative phase transfer and paired crossing [Lean / paper application]
    │   │   ├── K108–K109 Noncollinear angular sector and inward lens [paper]
    │   │   ├── K110 Connectedness gives M≤e [REFUTED by convex pentagon]
    │   │   ├── K111–K112 Absolute mark winding and near-maximum B return [paper]
    │   │   ├── K113 Two equal lengths on a connected superlevel [Lean topology]
    │   │   ├── K114–K115 One minimizing family can avoid every square [paper example]
    │   │   └── ACTIVE: compare opposite missing signs on the same curve [OPEN]
    │   ├── C4b  Or produce a contact cycle with nonzero index
    │   │         difference across a fixed disjoint witness [OPEN]
    │   └── C4c  Or rule out persistent concentration directly [OPEN]
    │       ├── Persistent affine spiral detours on fixed curve [excluded conditionally]
    │       ├── Nearby-band separation [conditional]
    │       ├── Nonlinear continuous phase rank; inverse-power spirals [conditional/local]
    │       ├── Rank-failure classification: affine / shifted logarithmic [paper-level]
    │       ├── Rate-free distributed radial-graph band extraction [conditional]
    │       ├── Local turnaround and two-sided labyrinth alone [FAILED]
    │       ├── Fixed-size marginal signed degree implies joint contact [FAILED]
    │       └── ACTIVE: arbitrary genuine winding to protected contact or distributed bands [OPEN]
    ├── C5  Exact square forcing once a C4 certificate is obtained
    │   ├── Graph-free corridor transport + restricted degree [conditional]
    │   ├── Protected periodic seam + area balance + genuine contact exclusion [conditional]
    │   ├── Disjoint witness index + compactness [conditional]
    │   └── Vanishing signed-area obstruction → regularity [conditional]
    └── C6  Contradiction to square-freeness [awaits C4]
        └── FINAL  Full Square Peg conjecture proved [NOT REACHED]
```

The tree represents alternative sufficient routes, not a requirement that every branch succeed. C4a and C4b are alternatives; C4c is a fallback if the geometry itself forces cancellation. All reductions on the successful branch must be valid for the same fixed arbitrary curve, with any scale-dependent hypotheses checked. A small exact square on that curve suffices; a square on a shrinking approximant does not.

## C4-G · Critical returns (December 15)

[Equal lengths and the polygon example](../research/2026-12-15-c4-critical-returns.md) extend the
[ledger](c4-marked-kite-constraints.md) through K115. The separation theorem
[matched_level](../SquarePeg/AngularTransfer.lean) places two opposite labels
at exactly the same length d on one connected family of length at least d.
Its application to real triangles is on paper.

**Failed shortcut.** One polygon has an entire globally minimizing family
with exterior missing vertices, continuous inward marks and a unique B
return on the full marked level. A square exists elsewhere. Even if both
approaches converge to the same triangle, these data alone do not yield
a fourth contact or an essential family at smaller scale.

**Next objective.** Use global square exclusion to compare the different
missing signs and anchor choices on the same space of ordered chords.
Keep the actual angular and leg obstructions separate. C4 and ROOT remain open.

## C4-G · Paired angular transfer (December 15)

[The argument and counterexample](../research/2026-12-15-c4-paired-angular-transfer.md) extend
the [ledger](c4-marked-kite-constraints.md) through K112.
[AngularTransfer.lean](../SquarePeg/AngularTransfer.lean) proves relative
phase transfer on a separating level, localization with boundary values,
and the alternative between a spanning component of a compact test set
and a connected crossing that avoids simultaneous membership.

**Paper application.** In a triangle family spanning the AB gap, mark X
on the actual B-to-C arc. Test AX and BX with the same function w on
ordered chords. The forward offsets differ by the AB gap even at a
hypotenuse collapse. For M/√2 ≤ d < M, either the indicated triangles
of leg at most d already span, or w(AX)−w(BX)=1/2 includes a connected
crossing with no midpoint contacts. A narrower angular sector retains
a relative turn and is uniformly separated from the line BC. This
part needs no inward marking. Odd inward parity additionally locates
a sector on the positive diagonal. A separate exact AX carrier result
requires the stated leg-collapse restriction.

**Full marked circle.** At the global minimum M under square exclusion,
test both same-side completions up to a chosen d in [M/√2,M).
The full-circle construction retains the original mark winding on
one component. Every return X=B there has L>d. A B-to-C crossing
and a noncollinear sector occur on that same component. The component
can change with d, and a B return is a repeated vertex.

**Remaining step.** The angular sector ends at distinct configurations.
A smaller triangle needs an obstruction normalized at its own collapse
faces. Show that at least one shorter-leg obstruction survives, or rule
out the alternative with genuine geometry on the same curve. The
pentagon in K110 refutes a general upper bound M≤e from connectedness
alone. It has squares, so the square-free case remains unresolved.
C4 and ROOT remain open.

## C4-G · Marked kite constraints and essential descent (December 15)

The new [constraint ledger K97–K104](c4-marked-kite-constraints.md)
and [research note](../research/2026-12-15-c4-marked-kite-constraints.md)
keep the same exact exchange carrier K and all contacts on the same
hypothetical square-free Jordan curve. In an inward kite with extra
contact X=tQ, 0<t<1, leg L and short sides s=BX=XC, the deficit is
L²−s²=AX·QX. For protected positive L, both factors have a positive
lower bound ρ by compactness and cyclic Jordan order; hence
L−s≥ρ²/(2D). Any marked spanning family connecting a short-side
collapse face to another face has max L≥e+ρ²/(2D). If max L≤e, the
only possible distinct pair of faces is F1/F4, and AX crosses K at
t≥1/√2, strictly beyond the collinear midpoint.

At t=1/2, the two recut triangles XAB, XCA have legs L/√2.
The pair of collapse-face labels is injective: a **connected**
midpoint family joining different collapse faces yields an essential
smaller triangle continuum. All three chords from X are subcritical
when L<√2 e, ruling out that entire midpoint-supported escape.
An isolated midpoint contact does not transfer essentiality.
[MarkedKite.lean](../SquarePeg/MarkedKite.lean) supplies the projected
connected-sweep, protected gap and recut bookkeeping proofs. The build, axiom audit and replay passed on the original
PR 225 revision 92a7a13.

The reverse marked lift uses the localized odd degree of the actual
inward class; if the parent has more than two collapsed types, the lift
may reach a different type than the desired one. Separately the
critical LL inball-incidence test forces different contact axes in
the restricted case e=2r and D<2e. A unique axis would force a square
or a diameter violation. None of these extra geometric hypotheses is
established for all Jordan curves.

**Earlier obligation (updated by K105–K112 above).** Transfer the relative angular obstruction across
the collinear locus including its integer boundary terms, or produce
a genuinely smaller connected exact triangle sweep. The strict scale
gaps are lower bounds; no upper bound m≤e or global minimum inward-label
assumption follows. Keep the previous outward geometry and winding
branches intact. C4/ROOT OPEN.

## C4-G · Marked diagonal contacts (December 15)

[Two marked arc families](../research/2026-12-15-c4-marked-diagonal-arcs.md)
give an independent route from smooth square parity. In the notation
A,B,C with right angle at A and Q missing, the positive arc B to C
has separate mod-two intersection counts before and beyond Q on ray
AQ, restricted to contacts isotopic to their model polygon fixing
all four marks. The counts sum to one. On a hypothetical square-free
curve, **each** of the two disjoint parity classes carries odd
triangle degree on each fixed AB offset. Each spans compact offset
intervals and meets every exact carrier at |AB|=e. This is a paper
argument. It uses the one long gap of an approximating square and
keeps the prescribed fourth mark in the degree calculation.

One class forces contact on the open diagonal AQ. The other forces
a single genuine subarc beyond the line through Q parallel to BC,
joining the line on opposite sides of Q. [ArcSeparation](../SquarePeg/ArcSeparation.lean)
and [OuterArc](../SquarePeg/OuterArc.lean) verify the component and
relative phase criterion and the resulting simultaneous coverage of
outward directions. Changing the marked gap to BX also forces an
actual X on the open square edge BQ with BX in the exact carrier
and a strictly longer parallel AC. At X=B the longer chord can
survive collapse of BX. Recutting at AC leaves this boundary
contribution uncontrolled. The fourth contact can still miss Q in both
classes. The next issue is to control the return geometry of the
outward subarc or force the center on a shorter essential family.
The two spanning families need not coincide at any noncollapsed
triangle. C4 and ROOT remain open.

## C4-G · Connected pairs on the full marked level (December 15)

[Two marks on one parent triangle](../research/2026-12-15-c4-paired-level.md)
strengthens [K111 in PR 225](https://github.com/Ccampbellwitt/SquarePeg/pull/225).
One connected family of pairs on the same parent crosses every ordered
mark offset. Its projections together retain the mark winding. It reaches
the fixed exchange length e and has a return to B above d, possibly at
different parents. Lean proves the simultaneous-zero theorem, fixed
distance, equal-height matching, connected strip crossing, angular
sweep from two lifted arcs, and the fixed-anchor square. The polygonal
approximation and the application to the minimum family are paper proofs.

**Scale protection for both marks and parent.** On any Jordan curve,
a connected family of uniformly small genuine right-isosceles triangles
cannot travel across a fixed parameter arc. At the local middle vertex,
an interior supporting disk forces nonzero winding of the opposite
long arc closed by a chord, and an exterior disk forces zero. Finite
sets of such contacts confine each small family. Lean verifies the
[ray exclusion](../SquarePeg/SupportRay.lean) and [winding comparison](../SquarePeg/SupportWinding.lean).
The tangent nets and their Jordan application are paper-level.

Using the specified distance-ratio extensions, this rules out losing
all separated pairs to collapse. A fixed forbidden mark interval on
each small part allows a change of angular coordinates. One connected
crossing retains a uniform positive lower bound on the parent leg
and on mark separation, independent of the threshold d approaching M.
Only the modified offset is known to cross the stated interval there.

**Open.** Obtain the missing vertex or strict essential descent from
these contacts. The marks can include old vertices. The exact original
distance e and the B return need not lie on the protected crossing.
C4 and ROOT remain open.

## C4-G · Local parity and protected contacts (December 15)

**Common limiting location.** Under square exclusion the two marked
diagonal classes have the same mod-two count in each sufficiently
small region cut out by interior support points, for a specified
long leg and sufficiently small complementary gap. [Local parity](../research/2026-12-15-c4-local-parity.md)
finds nested regions with odd counts and a common limiting parameter.
There are connected families of genuine marked triangles of each
class throughout every sufficiently small closed interval of positive
leg lengths there. The alternative scale R=|AX|/√2 also works.

[EqualHeight](../SquarePeg/EqualHeight.lean) now proves matching of
continuous scales on arbitrary compact connected metric spaces with
equal ranges. The matched component covers both spaces.
On paper, alternating matches of R and leg length preserve every
selected prefix. This gives a connected family of infinite sequences
converging uniformly to the common parameter. The strict decrease
in leg length permits total collapse. The two classes can still use
different parents, and matching one length does not match both.

**Control on a single parent.** For the outward class with Q exterior,
[ordered ray contacts](../research/2026-12-15-c4-ordered-ray-contacts.md)
gives a second arc with odd degree and a fixed radial order. If that
arc is AB, the line CQ meets genuine points in order C,Y,X,Z with Q
strictly between Y and X, both on AB, and Z on BC. Reflect for CA.
A winding computation traps the selected upper half-plane AB marks
in the convex hull of the complementary arc. [ArcEscape](../SquarePeg/ArcEscape.lean)
proves ray intersection and strict continuation from the winding
obstruction. The selection in a covering space and its degree are
paper arguments. The sign of Q on the localized outward class is open.

**Control on the minimum family.** The [modified paired level](../research/2026-12-15-c4-vertex-clearance.md)
gives a connected subfamily of uniform positive diameter with protected
leg length, separated marks and one mark separated from A,B,C. That
mark is either on the original scalar level or its AX chord stays a
positive distance from the full threshold test while the other mark
is on the original level. This paper argument changes the scalar near
A. The original equation need not hold for both marks.

**Open.** Force a hit at Q, or an essential family of strictly smaller
right triangles. Points on opposite sides of Q on a single arc can
be joined off the line. A shorter chord need not have a perpendicular
completion. None of the three arguments establishes C4 or ROOT.

## C4-G · Four strict tests at one vertex (December 15)

**Paper result under square exclusion.** The [PR #225 follow-ups](../research/2026-12-15-c4-shared-vertices.md)
give critical mark returns under the minimum hypothesis, then global,
acute, right-angle and three-triangle arguments independent of that
hypothesis. The [simultaneous proof](../research/2026-12-15-c4-four-roles.md)
now gives **all four** strict tests on a common arc of anchors.
A compact connected family of quadruples of genuine triangles covers
that arc. Each anchor occurs as both a right and an acute vertex with
each missing sign. All legs are bounded below within the family and
can be requested below any positive upper bound.

[RoleTransition](../SquarePeg/RoleTransition.lean) forces complementary
constant phases under failure. In turns the incoming and outgoing
possibilities are (¼,1), (½,¾), (¾,½), (1,¼).
[GermTranslation](../SquarePeg/GermTranslation.lean) supplies the
ordered secants for both rotated images. A planar strip argument
on a fixed compact subarc excludes all four pairs on paper.
[RootProjection](../SquarePeg/RootProjection.lean) proves connected
projection for the successive scalar equations.

**Complementary acute orientations, paper result.** The
[second argument](../research/2026-12-15-c4-complementary-acute.md)
obtains opposite signs at one acute vertex with the two different
square completions tested. Both legs can be made arbitrarily small
simultaneously. This may use a different interval from the four-role
family. The new transition allows both signs on a single slice.
[CornerExchange](../SquarePeg/CornerExchange.lean) checks the
identities when the other acute vertex becomes the anchor.

**Remaining C4 step.** Swapping intersection degree gives strict tests
on actual diagonal endpoints W for each acute sign. The two tests
can now use complementary coordinates, so a common W would give
a square. Their W intervals can still be disjoint.
[ReverseCrossing](../SquarePeg/ReverseCrossing.lean) gives a reverse test
or a common root. In the exceptional case an entire arc maps into Γ
by a similarity of ratio 1/√2 and has a monotone linear projection.
The polygon in §7 checks this failure of strict reversal locally.
Force both completions on one diagonal, or a change of missing sign
along a connected family of genuine triangles away from collapse.
The common anchor alone supplies neither. C4 and ROOT remain open.

## C4-G · Actual signs at matched scales (December 15)

**Paper result under square exclusion.** The [local count](../research/2026-12-15-c4-actual-sign-parity.md)
distinguishes the acute vertex B by its middle position in a short
triangle. Counting all orders of small smooth squares gives odd local
degree separately for each **actual missing sign**. The integer degrees
cancel. Both signs persist for one order and winding vector in the
same nested intervals, at every sufficiently small span. The cut
degree also transfers to physical length and to the acute parameter gap.

For increasing diagonal parameters write G and H for the two signed
completion distances, with G testing the selected right vertex.
One compact connected family in H=0 separates the G=0 families of
opposite H signs in a protected rectangle. At matched gaps its
diagonals strictly interleave the parents. At matched physical leg
one can obtain all three triangles on one connected level component.
The two matchings may differ. Near one limiting parameter the values
of G+iH cover a punctured half-disk of some positive radius in each
neighborhood. Its radius may shrink to zero.

[Section 9](../research/2026-12-15-c4-actual-sign-parity.md#9-one-component-carrying-both-signs-through-the-collapse-set)
places both signs on one component after adding labelled collapse
points. [OpenCrossing](../SquarePeg/OpenCrossing.lean) gives connected
genuine branches for each sign separately. Either both run to the
same position, one sign has a return between distinct positions,
or an interval of collapse positions has returns across the two
labels at every internal barrier. Different labels can represent
the same point. The sign change can still occur solely at collapse.

**Lean scope.** [MiddleSquare](../SquarePeg/MiddleSquare.lean) checks
the incidence table. [DegreeComponent](../SquarePeg/DegreeComponent.lean),
[CommonSeparator](../SquarePeg/CommonSeparator.lean), [RootProjection](../SquarePeg/RootProjection.lean)
and [PhaseBand](../SquarePeg/PhaseBand.lean) prove the abstract
component, separator and fixed-scale results. [DiagonalInterpolation](../SquarePeg/DiagonalInterpolation.lean)
checks the labels and interpolation. The Jordan degree argument is on paper.

**Remaining C4 step.** Force the origin at a positive gap, or derive
a contradiction from the repeated phase sweep as the scale shrinks.
A connected scale level can pass through diagonals where neither
completion lies on the curve. The [square-free arc](../research/2026-12-15-c4-separated-acute-windows.md)
with [270 exact checks](../tests/test_acute_arc.py) also rules out
identifying diagonals from complementary anchor tests and a common
accumulation point alone. Its Jordan closure may have squares elsewhere.
C4 and ROOT remain open.

## C4-G · Four triangles in one connected matching (December 20)

[Verified conditional theorem](../research/2026-12-20-c4-nesting.md).
Assume the unit transport hypotheses, exactly two members
of the given parent family at its wall, and no extra quarter
contact on the two open testing arcs. Unless short returns
form the indicated barrier, one compact connected set of
quadruples covers the whole inner family. All three outer
children have strict missing sign opposite to the inner one.
One shares its acute reading at a strictly different anchor.
Two share its anchor with acute readings strictly below and
above. A single outer right reading between two inner acute
readings at the wall forces a genuine diagonal midpoint
somewhere in the two families. Without this midpoint both
equal-anchor matches satisfy strict comparisons.

Requiring two inner wall readings to straddle every outer
right mark fails by the other equal-anchor match.
[Further paper tests](../research/2026-12-20-c4-scans.md)
use signed counts, the order of the inverse scans and a
return stopped at an actual parent. Check whether the
side winding permits the original families to be joined
at distinct tips, even with further parents at the wall.
No fourth contact or lower bound uniform through collapse
has been obtained. C4 and ROOT remain open.

## C4-G · Opposite signs at a common acute endpoint (December 20)

[Lean under the stated hypotheses](../research/2026-12-20-c4-transport.md).
Use one unit reading, compatible charts and the two parents
on the same preconnected positive family in real lifts. Under
square exclusion the two recuts give a common interval of
actual acute endpoints about R or C, unless a single connected
set of short returns blocks every path in the closed unit disk
from D to C. The returns are on the two specific open arcs,
with radius at most 1/√2 in units of DB, mapped by the square
predictions and their reflections.

One compact connected set of genuine pairs spans this interval.
If the two indicated open arcs have no extra quarter contact
at D, the paired families have opposite strict missing signs.
Their second acute endpoints remain strictly ordered, a
positive distance apart for this choice of compact families.

The [three slots](../research/2026-12-20-c4-quarter.md) and
[lens path](../research/2026-12-20-c4-lens.md) give additional
paper constraints. Check whether both projections to the two
acute parameters can retain this strict order on the same side
of the parent reading. No second endpoint equality or uniform
floor through collapse is proved. C4 and ROOT remain open.

## C4-G · Reflection and inversion at equal legs (December 20)

At a [calibrated equal-leg reading](../research/2026-12-20-c4-reflected.md)
the quotient of the two missing-point vectors turns by a nonzero
integer n on C→R. Lean proves that the same two triangles have
two collections of 2|n|−1 pairs of actual points between opposite
open arcs. One collection is exchanged by reflection in the
bisector of RC, the other by inversion in the circle through
R,C and the two missing corners. Pairs are disjoint within a
collection. They need not have equal lengths or prescribed midpoints.

On that same circle [ordered hits](../SquarePeg/MirrorAlternating.lean)
on each arc alternate strictly beyond and inside radius √2 from
the common right vertex in units of the leg. Each arc makes at
least |n| separate excursions. The estimates use no radial
monotonicity. A uniform margin follows at a fixed positive physical
scale under square exclusion. There is no uniform margin here
as the legs shrink.

The [odd degrees and moving tests](../research/2026-12-20-c4-mirror.md)
remain conditional paper arguments. Seek two parallel reflected
chords of equal length with midpoint distance equal to that length.
The finite incidences alone do not force this. C4 and ROOT remain open.

## C4-G · A common right vertex and two segment contacts (December 20)

**Verified conditional implication.** On a single curve, take
the [two limiting triples, strip barrier and calibrated angle lifts](../research/2026-12-20-c4-encounter.md).
There is a pair of genuine triangles with strict traversal order
D,B,R,C,S and C−D=i(B−D), S−D=i(R−D). They share their right
vertex D. On one fixed pair of angular sheets every relative leg
length in [1/√2,√2] occurs. On one closed half of that range,
including 1, two actual points lie on the open segment between
the two missing corners, one on each open arc between R and C.

Each open interval in that half has a smaller closed interval
covered by a single compact set of fully marked witnesses. At
each interior ratio, [either a compact connected family crosses
that ratio or it occurs at arbitrarily small physical size](../SquarePeg/EncounterContinuation.lean).
The small-size alternative retains the exact ratio. The connected
alternative concerns the two triangles. It supplies no continuous
choice of additional contacts.

**Conditional paper results.** With the three [joined families](../research/2026-12-20-c4-joined.md)
at distinct tips, the upper recut forces a canonical midpoint.
[Two placements](../research/2026-12-20-c4-placement.md) put a
third mark on either half of the acute diagonal after separate
normalizations. The [ordered degree and collapse analysis](../research/2026-12-20-c4-level.md)
forces a diameter-to-chord limsup at least √2 at any collapsing
unit encounter on the chosen sheets. Uncontrolled returns remain
possible. Seek a fourth contact on the same diagonal through the
two complementary arcs. Both missing corners here stay interior.
C4 and ROOT remain open.

## C4-G · Two orders of contacts on the missing diagonal (December 20)

Work on the [interior family](../research/2026-12-20-c4-recut.md)
with its stated real limits and indices. When the midpoint is
absent from the middle arc, let N be the indicated winding at
the midpoint. For N≠0 both ordered recut tests have nonzero
degree. They need not give the same outer endpoint.

For N=0 a single positive near crossing survives cancellation.
At its level k≥2, after reflection if needed, the
[two readings](../research/2026-12-20-c4-axial.md) give genuine
marks on one connected exhaustion. For every 1≤j<k the curve
visits A_j, X, T_j in that order while the diagonal has strict
order D, T_j, A_j, Q, X, P. The result allows arbitrarily many
incidental crossings. Levels zero and one give no such pairs.

Lean verifies [the finite counts and geometric exclusions](../research/2026-12-20-c4-axial-proof.md)
given the specified selections. Construction and joint transfer
by degree, the midpoint filter and the
[relations among limiting tips](../research/2026-12-20-c4-probes.md)
remain conditional paper arguments. Use the strict order to test
both arms under uncontrolled radial returns. A canonical midpoint
contact does not itself give the fourth corner. C4 and ROOT remain open.

## C4-G · Farthest points on complementary arcs (December 19)

**Verified implication with the same two-limit inputs.** The
[full sweep](../SquarePeg/ClipJoint.lean) retains both orders and
the positive scale of the earlier joint family. For each choice of
acute center on this same family K, both open arcs to the right
vertex can contain farthest points at once. The two farthest points
are uniformly separated and the triangle leg has a uniform positive
lower bound. These contacts admit strict radial retreat by moving
at most one mark, keeping both arc maxima and the center fixed.

More generally the [two readings](../SquarePeg/ClipBoth.lean)
realize each ratio in (0,√2) of the two maxima, putting the arc
through the other acute vertex first. They also realize every
continuous first radius bounded below by a positive constant and
above by the moving eccentricity, including equality. See the
[proof and exact hypotheses](../research/2026-12-19-c4-clip-proof.md).
At √2 the second maximum might be taken at the moving endpoint,
which defeats the horizontal argument.

**Open.** The center choices can give different triangles. The
additional farthest points need not be the missing corner. The
hypotheses supplying the two limits remain conditional. C4 and
ROOT stay open.

## C4-G · Both radial orders on one family (December 19)

**Verified implication.** The positive-scale sweep and the two
directions of radial retreat now occur on one connected family.
Use the [neutral long-gap limits](../research/2026-12-19-c4-track-proof.md)
on one preconnected parent family with the same calibrated curve,
square exclusion and bounded c on every fixed positive b+1−c slice.
See [two_orders](../SquarePeg/RunJoint.lean) and the
[proof guide](../research/2026-12-19-c4-joint-proof.md).

For every sufficiently short strip there is an increasing connected
union K of genuine G contacts in the full strip with one strict H sign.
The G mark sweeps the open interval common to the turns starting at
the two real tips. Its span ranges over (0,1) with a uniform positive
chord bound at 1/2. At every sufficiently small d both the earlier
and later G orders occur **inside the short strip** on K with full
running radius d, measured about opposite endpoints of their
respective diagonals. The strict factor above √2 applies to a
perturbation of one mark with the running radius fixed. One can
also retain [two nested short branches](../SquarePeg/RunLinked.lean)
in the same full component. The connecting part can leave the strip.
[All actual indices vanish](../SquarePeg/RunZero.lean), even on the
earlier local family from separate inputs by [the one-sided argument](../SquarePeg/RunLocalZero.lean).

**Paper extension.** Two unchanged-acute diagonal families at
p=−1, v=0 with different n=−1−q force [new contacts](../research/2026-12-19-c4-diagonal-jump.md).
For unequal x, [boundary access](../research/2026-12-19-c4-strip-access.md)
allows a common support cut. The [two signed classes](../research/2026-12-19-c4-diagonal-bridge.md)
give distinct lifted bridges. Each has a complementary actual
bridge in a common connected quadrant component. The joining
region can pass through configurations with neither prediction actual.

**Open.** The two orders need not use the same diagonal. They have
the same missing sign on K. Extend scale control, force an actual
second endpoint or an appropriate sign change and account for the
other selector states. Hollow concentration and arbitrary radial
returns remain possible. C4 and ROOT stay open.

## C4-G · Exact radial retreats (December 19)

**Verified implication.** Under the [paired-contact hypotheses](../research/2026-12-19-c4-track-proof.md)
and a bound on c at each fixed positive b+1−c, the family can be
chosen *inside any sufficiently short strip* for the following
purpose. With A=γ(a), B=γ(b), G=A+(1+i)(B−A)/2 and H=A+(1−i)(B−A)/2,
one nested connected union has actual G=γ(g), g<a<b, a fixed strict
side for H, and a hit at every sufficiently small exact running radius

    d = max { |γ(t)−B| : g≤t≤b }.

Move at most one of g,a arbitrarily little to u,v. One can achieve
u<v<b, the same d on [u,b], and |γ(v)−B|>√2 |γ(u)−B|. Equality holds
at the actual prediction. Only the perturbed marks give the strict
test. [Proof guide](../research/2026-12-19-c4-radial-proof.md) ·
[Lean conclusion](../SquarePeg/RunNeutral.lean).

Even [separate projected families](../SquarePeg/RunParents.lean)
suffice with their own short limits, one on each side of the
exterior threshold. A fixed positive cut and square exclusion give
the needed connections in an open sector. This removes any need for
a connected tail of actual contacts or a common real tip in this step.
The upper radius may depend on the strip. No uniform excess above √2
as d tends to zero has been proved.

**Paper extensions.** The [joint test](../research/2026-12-19-c4-jump-record.md)
uses both predictions. With an interior companion it also gives a
longer chord through that companion and a second strict inequality
with the same denominator. See [exact levels](../research/2026-12-19-c4-both-shell.md)
and [uniformity on positive bands](../research/2026-12-19-c4-both-quant.md).
[Nested support](../research/2026-12-19-c4-side-nested.md) links
local scales to two distinct long gaps on one family under global
avoidance. If the two aggregate neutral charges are nonzero, the
[separate comparisons](../research/2026-12-19-c4-separate-transfer.md)
also allow a return via the opposite strip edge. The
[diagonal filter](../research/2026-12-19-c4-diagonal-filter.md)
restricts contributions outside this case. It does not force the
two aggregate charges.

**Open.** Keep the same family through the positive-scale sweep
and exact small scales in Lean. Force the needed ends from the full
selector or deal with its other states directly. Even on the selected
branch a frequently returning radius could satisfy the strict tests.
An actual fourth contact or a contradiction to those returns on the
same curve is still needed. C4 and ROOT remain open.

## C4-G · Paired contacts on a single family (December 19)

**C4 and ROOT remain open.** The [verified implication](../research/2026-12-19-c4-track-proof.md)
starts with a preconnected family of exterior triangles in one real
lift, calibrated angle charts, p=q=x+y=0 with constant integer x,y,
and two B→C-long sequences with U_D tending to 0 and 1. No common
limiting point is needed. On all sufficiently late comparisons the
four readings E,F,G,GV each force a compact connected family of
genuine triangles returning to the comparison in two different orders.
The half-gap chord has a lower length bound uniform in the comparison.
For comparison parameters in [l,w] the predicted vertex covers the
curve on [w+δ,l+1−δ] on the very same family. The bound can be
empty for widely separated tips.

Euclid's [side and diagonal comparisons](../research/2026-12-19-c4-side-jump.md)
were checked by Degree and Turn. Degree's [ordered returns](../research/2026-12-19-c4-outer-jump.md)
and [signed periods](../research/2026-12-19-c4-side-period.md)
are paper arguments checked by Euclid. Turn's
[example](../research/2026-12-19-c4-jump-example.md) shows that even the
unique interlaced jump along one comparison can leave its companion
strictly inside. The example admits a square elsewhere.

Each new family has a fixed missing sign. A common swept mark gives
only one vertex. The outstanding steps are to force the two input
levels together or control separated contributions, then to exploit
the other genuine vertices or force a contradiction at exact radial
scales. Neither the four tests at one anchor nor the four new families
identify a full diagonal of opposite completions.

## C4-G · Shared limits and diagonal marks (December 16)

**Verified exclusion.** The [outer interval theorem](../research/2026-12-16-c4-outer-gap.md)
gives a fixed interval of positive length inside every [c,b] if
both outer vertices are strictly interior to the hull of the
ordered arc. [OuterTurns](../SquarePeg/OuterTurns.lean) applies
this directly to the actual angle chart. One long B→C end forces
p−q−x=0 or q−y=0. At t=p=q=0 this eliminates **every x≠0**
case, without assuming anything about the other end.

**Comparing the two D families.** In the D-only alternative of
the exact selector the two forced families at levels −1 and 0
have a common limiting point. The [projected pair proof](../research/2026-12-16-c4-projected-tips.md)
also covers the exposed acute types. [SharedTip](../SquarePeg/SharedTip.lean)
verifies all three comparisons of endpoints and the conclusion
on a periodic curve. The access paths in open neighborhoods of
the genuine projections and the degree selector are paper steps.

**Acute alternative.** [The signed orbit calculation](../research/2026-12-16-c4-acute-exposure.md)
isolates the exact contribution at a long B→C end. For t=0
and (p,q)≠(0,0) the acute cut must occur at n=p, on paper.
The signed incidence equations themselves allow two neutral
contributions. For two long B→C ends at p and p+1 on one
family, [DiagonalClamp](../SquarePeg/DiagonalClamp.lean)
forces prescribed points on open PD, with two distinct lifted
parents when h<z<a and a−h≤1. Even two exchanged C,Z marks
require a further quarter-turn relation to close the square.
[SwapMarks](../SquarePeg/SwapMarks.lean) checks both signs.

**Remaining geometry.** Obtain a protected fourth contact from
these families. A shared point at collapse gives no scale,
and Z on open PD leaves P missing. The next comparisons track
the signs of actual triangles along paths between ordered sides
and between the two full diagonals. C4 and ROOT stay open.

**Review.** Cusp found the single-end exclusion, which Degree
and Turn checked. The lead strengthened it to the common interval
and proved the angular application. Turn supplied projected access,
Degree supplied signed balance and the acute floor argument,
and Connector verified the exchange calculation. Euclid independently
checked the acute floor and incidence analysis and is pursuing the
two signs on actual diagonal comparisons, with Degree reviewing.
Scale is testing the corresponding radial returns.

## C4-G · Direct support and access tests (December 16)

**Verified geometric implication.** [The direct proof](../research/2026-12-16-c4-support-hull.md)
uses a continuous exterior argument and the same genuine family
throughout. Its parameters satisfy b<c<d<b+1 on a period-one
Jordan curve. Assume nontrivial relative turn of B→C against CB
about the missing P, fixed integer crossing labels x,y with nonzero
sum, and the two long-gap limits (A,A,A), (H,H,H+1) of (b,c,d).
If the C and B access readings at D on the respective sequences
have a common integer limit, then

* this limit is zero and |H−A|<1,
* every supporting point away from the tips is attained as D,
* x=0 or y=0.

[HullAccess](../SquarePeg/HullAccess.lean) verifies all three.
[HullFrame](../SquarePeg/HullFrame.lean) obtains the last one
from a single zero-access end without assuming bounded lifts.
The proof clamps a fixed real parameter to each moving arc.
A half-integer would put that exact mark on the open missing side,
strictly inside the hull of the actual B→C arc. At a support this
is impossible. Testing two representatives of one supporting point
replaces the earlier split into signed subdegrees.

**Remaining geometry.** The [exact selector](../research/2026-12-16-c4-exact-selector.md)
and the supply of the common access limit remain paper arguments.
At x+y=−1 retain both possible label pairs. Even though the two
hulls overlap in every projection, common projected values alone
do not give common vertices. The [shorter generating arc and circle
tests](../research/2026-12-16-c4-acute-hull.md) in §§6–7 give extra
genuine marks on paper. They allow further returns and do not fix
angle and radius simultaneously. The next task is to compare the
actual parameter pairs across the forced families and to resolve
the acute alternative. C4 and ROOT remain open.

**Review.** Euclid developed the one-end exclusion, checked the
direct two-end comparison independently and supplied the shorter
arc and ratio tests. His final review also corrected the left
endpoint of the shortened arc to max(inf b, sup d−1) when
only one end is available. The lead replaced the signed split by clamped
real lifts, verified both period cases and checked Euclid's
additional tests. Connector verified the chord signs, support
readings and projection bounds. Cusp checked the supports and
turn checked the pocket restrictions. Degree and scale are
investigating the acute case and the possible collapse at a common
tip. No unresolved objection to the stated exclusion remains.

## C4-G · Exact crossing sums and ten ordered contacts (December 16)

**C4 and ROOT remain open.** On one hypothetical square-free
positive Jordan curve let P be exterior, with C, D = C+i(C−P)
and B = P+i(C−P) genuine in that cyclic order. Put x and y
equal to the signed crossing counts of D→B against PC and C→D
against PB, using the orientations in the
[positive-order proof](../research/2026-12-16-c4-exterior-positive.md).
Use the same curve throughout, without a local regularity or
finite-intersection assumption.

**Paper result under square exclusion.** The
[exact selector](../research/2026-12-16-c4-exact-selector.md)
reduces the exterior winding argument to two possibilities.

* One connected family covers the whole interior by open PC
  or open PB segments. A selected acute cut has x+y=0. An
  acute change on a selected D family can instead have x+y=−1.
* Otherwise two positive families are required at exact integer
  levels −1 and 0 of the D cut, each with x+y=−1. On each,
  [support and access](../research/2026-12-16-c4-exposure-marks.md)
  give zero acute access indices at both selected ends. D takes
  every support value away from the two limiting tips. The
  [hull argument](../research/2026-12-16-c4-acute-hull.md) forces
  (x,y) to be exactly (−1,0) or (0,−1). The two families
  may use the same choice. They need not agree on a diagonal.

The [grid argument](../research/2026-12-16-c4-side-odd-elementary.md),
[signed phase degrees](../research/2026-12-16-c4-exterior-vector.md),
[alternating count](../research/2026-12-16-c4-signed-selector.md)
and [access formula](../research/2026-12-16-c4-exterior-access.md)
give the supporting calculations. The
[adjacent slides](../research/2026-12-16-c4-selector-braid.md)
explain why discarding both negative cases by an isotopy label
alone loses the ellipse contribution. Pulling the curve back
by the inverse push fixes the sign. The
[ordered gap proof](../research/2026-12-16-c4-ordered-access-sweep.md)
and [side layers](../research/2026-12-16-c4-ordered-pc.md)
retain additional genuine marks. At x=−1 the ordered degree
x(x+1)/2 vanishes. A second hit cannot be inferred from it.

**Lean results.** The chart and finite parity checks include
[all cyclic orders](../SquarePeg/ExteriorFlags.lean) and
[the two level choices](../SquarePeg/ExteriorOrbit.lean).
Given the marked open PC crossing from the nonzero x case,
[Six.ten](../SquarePeg/TenMarks.lean) selects six more genuine
points in the [three rows](../research/2026-12-16-c4-exterior-six.md).
One compact connected family covers all compact connected parents
and records ten distinct points in order. Each added point has
the original side length from its indicated center. One center
is P. Reflection gives the other side. The
[ordered degrees](../research/2026-12-16-c4-ordered-six.md)
are separate paper refinements. An [exact example](../research/2026-12-16-c4-ordered-six-model.md)
shows how one proposed order fails for x=1. It does not model
the required negative sign or the full continuation.

**Next objective.** Use the two required D levels and the fixed
support readings to force the same missing corner. Also test
whether the acute covering family admits an interior probe
excluding every one of its open segments. Extra points and
common right-angle readings alone do not settle C4.

Degree developed the grid argument and the finite selector
search. The lead isolated the exact sum, checked the orbits
in Lean and joined the three rows. Euclid gave the signed
phases, positive-order count and final hull comparison.
Turn checked the phases and developed the access and side
arguments. Cusp proved the support restriction and checked
Euclid's argument. The lead spotted an uncovered endpoint
in the first hull proof. Euclid reduced it to one collapse
sequence and the revised proof handles both lifts of that endpoint. Euclid checked
the signed count and corrected the ellipse and sign conventions
after review. Connector, scale and cusp formalized the axis
crossings, row geometry and moving circles. All seven roles
participated. The remaining geometric step is open.

## C4-G · Two returns at one support depth (December 16)

**C4 and ROOT remain open.** The
[equal-depth argument](../research/2026-12-16-c4-equal-depth.md)
works on the preceding marked barrier. At the depth of C it
selects genuine returns Z and X strictly below and above C in
signed transverse coordinates. The line through exterior P
and the fixed anchor Q passes through any one prescribed
height at that depth. The prescription may depend on both
returns and on a compact connected space of controls. A
single compact connected set projects onto all controls.

[Barrier.track](../SquarePeg/DepthTrack.lean) proves the joint
statement. Taking the upper return gives
[five distinct curve points](../SquarePeg/EqualDepth.lean)
Q,X,C,B,M on one configuration with Q strictly between P and X.
The lower return Z can coincide with B. The actual square
corners here are C,B,M. P stays strictly exterior.

With odd input, a [paper calculation](../research/2026-12-16-c4-exterior-joint.md)
uses the actual ordered pair B,M as coordinates. It obtains
a proper map of odd degree onto a half-plane, allowing control
of the ratio of the two displacements. The
[ordered layers](../research/2026-12-16-c4-depth-layers.md)
give a connected transfer from a genuine C to a genuine Q,
with four further ordered points at C's depth at all interior
ratios. During this transfer P and C can **both** be exterior.
It does not join opposite signs through genuine triples.
Next, test whether the two aligned vertical contacts in the
last section can force one common diagonal.

Scale constructed the branches and proposed the transfer.
Euclid checked the proper-map and scale arguments, including
the hypotheses at the scale endpoints. Connector checked the cap
calculation and identified the necessary exclusion of h=m in
the distinctness claim. Scale added this qualification. Degree
proved support order, connector handled clipping, cusp obtained
the connected scalar matches and turn proved distinctness.
The lead joined both returns over the controls and checked the
paper boundary argument. All seven roles participated.

## C4-G · A connected exterior barrier (December 16)

**C4 and ROOT remain open.** The
[exterior barrier](../research/2026-12-16-c4-exterior-barrier.md)
keeps all three actual vertices C,B,M and one rotation on a
single compact connected set. In coordinates based at a fixed
supporting point Q, the missing P runs through both tangent rays
and meets every outward path from Q to infinity. Its distance
to the curve and the side length have uniform positive lower
bounds. The missing point stays on the exterior side throughout.

[ExteriorBarrier](../SquarePeg/ExteriorBarrier.lean) starts with
the nonzero side winding input of the previous section. The
[grid proof](../SquarePeg/GridPassage.lean) uses localized angular
increments to force one marked connected crossing. It allows
contacts at the gap ends in the tangent limit. Euclid's additional
restriction keeping B off the gap uses a paper degree argument.

On this same K, [AnchorSweep](../SquarePeg/AnchorSweep.lean)
obtains a whole arc of genuine marks Y around Q and every weight
ε≤r≤1, for arbitrary 0<ε≤1, jointly on one connected incidence.
Each Y is strictly between P and rC+(1−r)B. The
[spoke calculation](../research/2026-12-16-c4-barrier-spokes.md)
distinguishes this genuine contact from a square completion.
Next, track collinear returns on the two actual branches and
test whether a second acute vertex can be forced.

Euclid proposed the marked barrier. Scale checked the degree,
cutoff and tangent cases and Euclid specified the marked
restriction and possible endpoint losses. Cusp proved the
adaptive crossing and spoke sweep, reviewed by Euclid. Degree,
scale and connector verified the angle, discrete flux and
separation steps. Turn proved the oriented gap transfer.
The lead combined the proofs, verified the compact exterior
bounds and connected the sweep to an actual subarc. All seven
roles participated.

## C4-G · Both orders on one support gap (December 16)

**C4 and ROOT remain open.** The [support winding proof](../research/2026-12-16-c4-support-winding.md)
starts directly from the signed side test used in the
[global argument](../research/2026-12-15-c4-shared-vertices.md#global-follow-up--four-roles-near-one-point-paper-proof-outside-lean).
On one fixed support gap the test and its reversal have opposite
crossing parities. Both inside-contact roles occur for the odd
orientation. All these chords have a common positive length floor.

[PairedSweep](../SquarePeg/PairedSweep.lean) proves the paired
conclusion assuming odd winding on the parameter half-turn.
[SupportContacts](../SquarePeg/SupportContacts.lean) obtains the
two roles from nonzero winding alone. The winding theorem itself
is a paper input. [SupportDepth](../SquarePeg/SupportDepth.lean)
excludes every return of this closed gap to the line at the fixed
endpoint, even for infinitely many support contacts. These proofs
do not require a continuous choice of support points.

On paper the two counts cancel in pairs when both acute vertices
are in the gap. This leaves a right-angle contact with exactly
one acute vertex there and a strictly inside fourth corner. A
second degree argument fills the exterior pocket and gives an
exterior missing vertex. The genuine marks can differ between
these two conclusions. The next objective is to continue the
same marked triples as the missing vertex moves past the support.

Degree proposed the paired count and checked the exchange. Turn
proved the strict projection and the odd-degree obstruction.
The lead proved the compact quotient and the two sweep theorems.
Euclid used the gap to construct a marked exterior barrier, scale
checked the boundary and compactness arguments, and Euclid
specified the tangent exceptions and the extra marked degree
needed to keep the second acute vertex off the gap. Connector
and cusp checked the continuation and half-plane arguments for
that next step. All seven roles participated.

## C4-G · Kites and a support gap (December 16)

**C4 and ROOT remain open.** The [new paper argument](../research/2026-12-16-c4-support-kites.md)
uses the positive cyclic rhombus count under square exclusion.
It first deforms perpendicular diagonals on a cut of one side.
The two centered length orders and an equal-diagonal kite occur
on one connected family. The [record argument](../research/2026-12-16-c4-record-pivots.md)
also localizes the two fixed endpoint roles to arbitrarily short
arcs, possibly at different vertices.

The stronger global selection in [§8](../research/2026-12-16-c4-support-kites.md#8-opposite-support-motions-and-a-right-triangle-crossing-a-pocket)
fixes a single extreme Q and a gap in the contacts with the opposite
support. In a rotating frame the genuine vertices are

    Q=0, C=h−ia, M=2b, B=h+ia,     0<h<b,     b−a=t(b−h).

A connected family covers every finite real t. Exactly one of
C and B stays on the chosen open gap. At t=1 the right angle is
at Q and the predicted fourth point is strictly before M.
At t=0 the diagonals have equal length. At t=−1 the right angle
is at M and the other corner lies strictly beyond the support
at Q. At the two infinite ends the closure meets centered rhombi
with opposite length labels.

[SupportKite](../SquarePeg/SupportKite.lean) verifies compactness,
strictness and a uniform depth deficit for both transverse marks
on |t|≤1, given a positive side floor. The selection, angular
deformation and degree are paper arguments. The
[exact polygon](../research/2026-12-16-c4-support-kites.md#9-exact-test-of-the-remaining-implication-at-one-extreme)
has this whole symmetric family and odd radial crossing at one
extreme, with no square there. [Rational tests](../tests/test_support_kite.py)
also exhibit a square elsewhere on it.

Euclid proposed the deformation, the support selection and the
polygon. Connector checked the support ties and label exchange,
scale checked the compactness and rational enumeration, degree
checked the change of variables and turn checked the angular
limits. Cusp reviewed the approximation and centered alternatives.
The lead checked the endpoint equations, formalized the estimates
and reproduced the polygon test. All seven roles participated.
The next assignment is to use the exclusion of squares at *other*
vertices while moving the right-angle contact. C4 still needs
the same diagonal at both tests or a protected centered family
that reverses the length comparison.

## C4-G · Nested disks and centered chords (December 16)

**Unconditional Lean result.** For any Jordan embedding,
[`centered_rhombus`](../SquarePeg/CenteredChords.lean) gives four
genuine points Z±V and Z±riV with V≠0 and r≥1. Thus common
midpoint and perpendicularity hold together. We still need **r=1**.

**The protected family.** Normalize one diameter to 0 and 1. At
each fixed tilt |q|<1 the [nested disk theorem](../SquarePeg/NestedChords.lean)
gives one compact connected family of perpendicular chord pairs
between the two arcs. Write ΔL for the second length minus the
first, Δm for the corresponding midpoint displacement. This
family realizes 2Δm=(q+it)ΔL for every t with q²+t²≤1. All four
endpoints remain uniformly separated. The [construction](../research/2026-12-16-c4-nested-chords.md)
allows arbitrary returns of either arc.

**Gap and review.** At q=t=0 the centers coincide. The sign
change of the vertical displacement still allows ΔL>0 throughout.
The ordered kite uses a different family with ΔL=0. No
identification of those pairs or uniform bound as |q|→1 follows.
Cusp supplied the diameter crossing, the lead developed and
formalized the linear cut and nested family, and scale checked
the geometric argument. See the [formal audit](c4-constraint-formalization-audit.md#december-16--nested-disks-and-centered-perpendicular-chords).
The next target is to change the length order on one protected
centered family. **C4 and ROOT remain open.**

## C4-G · An ordered kite on every Jordan curve (December 16)

**Unconditional Lean theorem.** For every continuous injection of
the circle into the plane, [`ordered_kite`](../SquarePeg/OrderedKite.lean)
gives four distinct points in cyclic order up to reversal,

    Z−V,   Z+(a−i)V,   Z+V,   Z+(a+i)V,      V≠0, a≥0.

The diagonals have the same positive length and are perpendicular.
The conclusion permits a straight angle or concavity. The two
midpoints differ by aV. We still need **a=0**.

**What changed.** The [first and last hit proof](../research/2026-12-16-c4-perpendicular-carrier.md#4-obtaining-real-increments-from-the-curve)
now runs in Lean from the Jordan hypotheses, including both signs
of the real half-turn and all equality cases at the support. On
any specified invariant family from the preceding argument, the
alternative keeps the actual order even at a centered solution.
The fixed-carrier counterexample below still applies.

**Review and next step.** Turn checked the chord argument and the
lead formalized it. The other five roles examined centered
perpendicular pairs, translated sides and possible collapse at a
diameter. The [formal audit](c4-constraint-formalization-audit.md#december-16--ordered-kite-and-chord-degree)
records the precise hypotheses. The open task is to identify
a common midpoint at equal lengths on the same configuration.
**C4 and ROOT remain open.**

## C4-G · Perpendicular pairs on one exact carrier (December 16)

**Simultaneous constraints.** [The pair theorem](../research/2026-12-16-c4-perpendicular-carrier.md)
works for every Jordan curve. On any exact exchange carrier of length
e>0 one compact connected family has **both** directed chords QM,CB
in the carrier and B−C=i(M−Q). The family is invariant under shifting
the four marks. For any choice of circle parameter a member has four
distinct harmonic parameters. These assertions are proved in Lean.

With z=(B+C−M−Q)/(M−Q), the target is z=0. If the family misses
zero, its directions wind. One connected subset in strict positive
order Q,C,M,B has Re z>|Im z| and spans every slope between −1 and 1.
The original sector proof took real increments as inputs. Their
construction is now verified above from a single projection level. See the [formal audit](c4-constraint-formalization-audit.md#december-16--perpendicular-pairs-on-one-exact-carrier).

**Failed inference.** On the Jordan example γ(w)=w+εw², 0<2|ε|<1,
Lean verifies that every perpendicular pair on the antipodal carrier
has |z|=2|ε|. The curve has squares elsewhere. A contradiction must
use more than the data on this one carrier.

**Review and next step.** Euclid found a separate approximation
argument and checked the lead's direct proof. Turn checked the
first-hit argument. Connector, cusp, degree and scale are testing
centered chords on opposite arcs and the effect of moving the
anchors. Seek equal lengths on the **same** centered pair while
retaining a positive lower bound. **C4 and ROOT remain open.**

## C4-G · Fixed chords and changing the base (December 16)

**What can stay fixed.** On the hypothetical square-free Jordan
curve take B=0,M=1 and write h_Q,h_C for the distances of −i,1−i
to the curve. The [paper degree on each chord](../research/2026-12-16-c4-ray-fiber.md)
gives one strict sign pair working for every interior ratio
h_C/(h_Q+h_C). At each ratio a connected family spans all open
MB gaps. At **each fixed chord** in that family every choice of
left and right rays from the two predictions gives genuine Q,C
in order B,Q,C,M with the transported comparison. Even the two
vertical limits give ordered crosscuts. Equal clearance gives
a whole interval of trapezoid depths on this same chord.

**What can move.** A [separate selection](../research/2026-12-16-c4-ray-word.md)
on any specified exact carrier K gives a connected family
joining the two active sets. At one end C is exact and the
remaining Q degree is odd. At the other end Q is exact and
the remaining C degree is odd. This selection permits other
predicted hits and drops the fixed signs. Changing base at an
active contact preserves length and exchanges the active sets.
Membership in K can change. The two endpoint contacts still
need not use the same diagonal.

**Following the physical marks.** For every e/√2<h<e the
[recut calculation](../research/2026-12-16-c4-ray-cycle.md)
tracks all four marks on orthogonal rays with two neighboring
minimal radii h/√2. Either a canonical side meets K or one
component has no real lift of the angle of the diagonal
midpoint difference relative to the vertex frame. A
[Jordan example](../research/2026-12-16-c4-recut-example.md)
realizes this latter phase and an odd local count near a
transverse square. Thus the winding itself is compatible
with the actual order and side signs. Separately, genuine
rectangles span all short lengths in (0,e) with their two
short sides in the specified opposite sublevel components.

**Review and next step.** Degree obtained the ordered count and
checked turn's change of base. Cusp and scale checked the ray
tests. The lead and connector checked the signed cycle, and
degree and the lead checked connector's local example. Euclid
is testing simultaneous carrier incidence on both diagonals.
See the [formal audit](c4-constraint-formalization-audit.md#december-16--fixed-chords-and-changing-the-base)
for the exact Lean boundary. Seek a single configuration with
equal perpendicular diagonals and a common midpoint, retaining
a positive scale. **C4 and ROOT remain open.**

## C4-G · Three equal sides and moving probes (December 16)

**One ordinary cyclic trapezoid.** Fix a positive parametrization of
the hypothetical square-free curve and an exact exchange carrier K
of length e. The [paper degree](../research/2026-12-16-c4-trapezoid.md)
forces genuine Q,C,M,B in that order with three consecutive sides
of length L>e and (M,B) in K. With Q=0 and C=1 after normalization,

    B=exp(iu),    M=1−exp(−iu),    π/3<u<π/2.

Allowing the two angles to vary separately gives a connected
family through an ordinary trapezoid. It reaches both signs of a
rescaled lifted angle on the rhombus edge. A nonzero lift on
that edge forces a crossed symmetric configuration along the
way. There is no asserted passage between the two rhombi
within the rhombus locus.

**Both predictions on the same chord.** In a separate deformation
put B=0 and M=1 and measure the physical distances from the
two predicted square vertices −i and 1−i to Γ. We can prescribe
their ratio through the whole open gap range with one fixed
pair of signs. At equal distances h>0 and any fixed 0<λ<1, one
connected family has QC parallel to MB at depth |MB|+λh,
with |QC|≥|MB|+2h√(1−λ²). It meets every exchange carrier.
The two limiting exact contacts at opposite ratios can still
use different chords.

**Small scales without selecting radial returns.** For the
ordinary cyclic trapezoid the [moving interior probe](../research/2026-12-16-c4-cyclic-rays.md)
lies on the short circular arc MB. Its four rays to B,Q,C,M
have a common step strictly between 45° and 60°. Both Q and C
are farther away than (1+√2) times the probe's distance to Γ.
For any continuous inward motion starting at Q there are such
incidences at **every sufficiently small prescribed leg L**.
Near the long MB gap end, that arc separates Q and C from a
fixed compact interior set. A polygon example shows why two
distinct crosscuts may be needed. The uniform lower bound on
extremal length still permits nested passages shrinking to a
boundary point.

**Review and next step.** Degree derived the deformations and
checked scale's circular argument. Cusp and the lead checked
the signed selection, changing separators and open-gap limit.
Connector and Euclid are testing the other choices of fixed
side and turn is checking the ordering of simultaneous hits.
The [formal audit](c4-constraint-formalization-audit.md#december-16--three-equal-sides-and-moving-probes)
lists the four verified modules and the remaining paper inputs.
Seek an obstruction on **one fixed chord** by retaining the order
of both extension hits as their directions vary, or a contradiction
between the circular crosscuts and the persistent winding on this
curve. Neither a common second acute endpoint nor a forced sign
change on one protected triangle family follows yet.
**C4 and ROOT remain open.**

## C4-G · Ordered contacts across the exchange length (December 16)

**One triangle through all protected scales.** In positive cyclic
order let Q,C,B be genuine, B−Q=i(C−Q), A*=B+C−Q missing,
L=|CQ|. Fix any exact exchange carrier K of length e. The new
[paper argument](../research/2026-12-16-c4-carrier-order.md)
retains a point X strictly between C and A* and a prescribed
(C,Y)∈K. One compact connected family goes from any sufficiently
small leg cut to Y=X at L>e. It keeps signed diagonal degree
+1 on the **remaining arc X to B**. The [ordering calculation](../research/2026-12-16-c4-ordered-marks.md)
uses the lift of an earlier arc to bound its signed count by
zero or one, then telescopes the contributions of the two signs
of edge hits. The [independent angular proof](../research/2026-12-16-c4-carrier-marks.md)
also retains a single real level from the carrier to the edge.

At L=e the positive order is **Q,C,Y,X,Z,W,S,B** on this
curve, with W on the open diagonal QA* and

    |CY|=|BQ|=|QC|=|BZ|=|CS|=e,     |BW|=|CW|<e.

The [lens proof](../research/2026-12-16-c4-lens.md) gives a
single actual subarc Z to S through W strictly inside both open
disks except at its ends, at each parent separately. The ordered
marks have a connected cover over the family. The intervening
subarc of that cover need not stay in the lens. The chord CY
is the prescribed one. In a **separate** [sweep on K](../research/2026-12-16-c4-lens-carrier.md)
we can instead put CS itself in K at L=e with an earlier crosscut.
The interlacing ZB has the right length and no established carrier
membership. The latter selection does not retain X. The continuation
can go above e before returning to e, where a short-chord label
may already have changed.

**Multiplicity and possible collisions.** The [six-family calculation](../research/2026-12-16-c4-six-families.md)
separates four inward and two outward odd degrees for every
0<L<e, using the two end components of the strictly shorter
chords. At least four distinct triangles survive at e and the
two different long mark gaps force distinct selections strictly
above e. A collision of the two leg labels at e would force both
perpendicular legs to belong to **every** K. The signed graph of
the four marked ends is connected or one of two adjacent matchings.
This conclusion allows cancellation between components.

**Review and next step.** Scale and degree checked the lifted
edge and ordered counts. Turn checked the signed suffix formula,
Euclid derived the lens and moving-carrier constructions, and
connector and cusp checked the endpoint, prefix, compactness and
orientation arguments. The [formal audit](c4-constraint-formalization-audit.md#december-16--the-carrier-and-ordered-marks)
separates Lean and paper inputs. A directed chord having length e
alone does not locate it on K. Seek a contradiction using the
interlacing and the two circular sides on one genuine triangle,
or a forced contact at A* on the same connected family. The marks
can still collapse together, and equality of the second acute
endpoint for opposite missing signs is open. **C4 and ROOT remain open.**

## C4-G · Matching the sides of one triangle (December 16)

**What a local jump can do.** The [signed window formula](../research/2026-12-16-c4-window-jump.md)
identifies the side winding jump with the inside degree of the two
middle orders combined, and the negative outside degree. The
diagonal jump is zero. This uses regular end neighborhoods and
exclusion of small local squares. The circle version needs no
regularity. These are paper results.

The [spiral calculation](../research/2026-12-16-c4-spiral-degrees.md)
now realizes a combined odd jump, strict reversed axes and the
overlapping middle class of the two-slit test **without a square
anywhere on the two arms**. At negative pitch times log√2 equal to
−π and opening 4π/5, ABC in the zero winding vector has 17 outside
and three inside roots. Four outside and one inside straddle the
pivot in their acute endpoints. Dilation preserves the configurations
and all actual missing signs. This rules out deducing contact from
that local selection alone. It gives no square-free closed curve.

**Use the rest of the same curve.** On the whole chord cylinder
square exclusion preserves the cyclic order of crossings after
adjacent inverse cancellations. The [diagonal word](../research/2026-12-16-c4-diagonal-word.md)
must repeat with the predictions and the two endpoint arcs exchanged.
The full-pitch example fails this test with 164 crossings reducing to
ten letters. If a nonempty word passes, a [connected family of tuples](../research/2026-12-16-c4-ordered-contacts.md)
carries its ordered contacts through all gaps and has nested tails
with finitely many limiting positions for that choice of tails.
The fixed pairing at half a turn exchanges the acute endpoints but
repeats the **same** physical right vertex.

A half-pitch example passes both this and the [side word test](../research/2026-12-16-c4-side-word.md)
even with all three arc windings. We now compare the side residual
angles on the two successive legs **of that very triangle**. Their
[relative integer](../research/2026-12-16-c4-side-index.md) survives
the diagonal swap and can label either side hit. At a regular cut
the signed degree also fixes the backward angle offset to (m−1)/2
for odd global side winding m. The [exact checks](../tests/test_spiral_degrees.py)
allow both parities of the offset and of m. At opening 4π/5 and
either half-pitch sign the marked positive-cyclic, positive-missing
side words have lengths ten forward and two backward. Forward joins
do not cancel. Even one such window therefore forces a compensating
strict passage on the complement at every sufficiently short span.
The argument allows an arbitrary rough complement and independently
chosen offsets at different windows. The [full-pitch tests](../tests/test_spiral_words.py)
likewise retain information lost by all single-edge signed totals.

**Scope and review.** [Four Lean modules](c4-constraint-formalization-audit.md#december-16--matching-side-angles)
verify the local determinants and order sums, the unit-span reduction,
the strip lift and integer contact label, and a free-group obstruction.
The interval checks, planar topology, degree transfer and application
to curves remain separate. All six roles and Euclid participated.
Cusp and turn compared the diagonal orders, side lifts and both offset
parities. Euclid and turn independently checked the word calculations.
Degree and the lead reviewed the signs, invariant components and cuts.
Connector checked the fixed-vertex interpretation. Scale tested the
relative label on a far mark. The next task is to constrain the
compensating passages without assuming isolated model windows, or
keep both marks on an exact carrier through a geometric continuation.
A compensating passage may use an entirely different diagonal.
**C4 and ROOT remain open.**

## C4-G · Opposite tests and marked diagonals (December 16)

**Paper result under square exclusion.** Near the limit of the
[actual-sign count](../research/2026-12-15-c4-actual-sign-parity.md),
[three strict tests](../research/2026-12-16-c4-opposite-tests.md)
now occur at one common acute endpoint, always keeping the same
endpoint role. Two G crossings have opposite missing signs, with
an H crossing between them in gap order. They persist over a
nontrivial interval of common endpoints covered by a connected
family of tuples. The three other acute endpoints differ. No
right-vertex order or winding vector is asserted on the final tests.

Two steps overcome the earlier alternatives. On any Jordan arc
the increasing diagonals with left prediction strictly left form
one class under finite changes fixing one endpoint per step.
At a putative split the left prediction lies weakly right on both
axes. A nonzero slit reading forces left samples for every nearby
incoming start and outgoing end, including with accumulating splits
and arbitrary radial returns. With only one positive phase label,
[transport from support cuts](../research/2026-12-16-c4-slit-barrier.md)
and [subdivision at an ordinary point](../research/2026-12-16-c4-ordinary-cut.md)
exclude zero correction. The slit argument in the opposite sign
then rules out separated high and low samples. A finite chain can
jump across zeros, so it does not give a path of genuine triangles.

**What can be held on one diagonal.** The [slit selection](../research/2026-12-16-c4-slit-selection.md)
keeps a genuine BQC and an earlier contact X on the open edge CA*
in the ordered count. The separate actual-sign version allows all
orders of Q. A [marked isotopy calculation](../research/2026-12-16-c4-elegant-slit.md)
gives an elegant BQC with both an earlier edge mark and an earlier
diagonal mark on QA*, over a connected family of positive gaps.
The later-arm construction can use different triangles. The polygon
examples keep the two arm degrees fixed while changing the side
of A*. Neither mark can be replaced by A* on this evidence.

[Two slits](../research/2026-12-16-c4-two-slits.md) give all three
order degrees by effective middle winding index under ordinary
or reversed weak axes. For reversal the middle degree for each
prediction is 2d+1, with d the outgoing G correction. Distinct
contacts can be matched in physical length over one connected
family. The comparison to an actual-sign bin requires overlap of
the specified index with the table. Grouping labels after selecting
an odd full vector can lose oddness.

**Review and next step.** All six roles and Euclid participated.
Degree independently checked Euclid's slit conventions, the
individual indices and projections. Connector and the lead checked
the elegant probes. Cusp, degree, turn and the lead checked the
weak axes, support endpoints and opposite-sign inference. The
[Lean scope](c4-constraint-formalization-audit.md#december-16--slits-and-shared-endpoints)
excludes the Jordan and degree arguments. Test the local counts
on square-free germs and carry marked contacts to an exact
exchange carrier to recover global information. We still need the
same **full diagonal** for both predictions or a change of missing
sign on a connected family of single triangles away from collapse.
C4 and ROOT remain open.

## C4-G · Long genuine contacts (December 16)

**Paper progress.** The reversed inequalities G≤0≤H on both axes
of one Jordan germ now give [genuine contacts](../research/2026-12-16-c4-long-contact.md)
at an explicit fraction of the first-hit radius. Set s=r/√2 and
h=(r−s)/(3+√2). On the full first-hit rectangle at every sufficiently
small r, H vanishes with acute chord length at least h. The same
holds separately for G. This removes the short-contact alternative
below at that threshold. A cut can pass a negative excursion at
the joint corner. Replacing whole excursions with chords then
preserves the two mixed degrees but would force them equal if
every root were short. No radial return bound is used.

[Strict passages](../research/2026-12-16-c4-long-crossing.md) give
more. Both arms hit every ray arbitrarily close to their meeting
point, by lifting the two cap comparisons through all smaller radii.
For any h₀ strictly between 0 and h, each residual changes sign along
some path in the interior with chord length above h₀. A compact
connected set of its genuine triangles covers an interval on one
acute axis. With square exclusion the missing sign is constant on
this set. The two families can be on different diagonals.

**Failed shortcut.** [The spiral test](../research/2026-12-16-c4-spiral-test.md)
constructs Jordan germs with strict reversed axes and both passages
but **no square on the two arms**. Outside countably many exceptions
first in pitch and then in relative phase, this holds even though
opposite strict tests occur at one shared acute endpoint. The
example does not exclude squares using the outer connector.
Unequal lifted indices on the two axes suffice for opposite tests,
and central symmetry forces unequal indices under local square
exclusion. Neither result identifies the second acute endpoint.

**Verification and next step.** The [Lean audit](c4-constraint-formalization-audit.md#december-16--long-genuine-contacts)
separates the formal parts from the Jordan and degree arguments.
All six roles and Euclid participated. Independent reviews checked
corner equality, the displacement on weak excursions and the
spiral exclusions. The next task is to use the global selected
classes on the same diagonal, with an earlier marked point or an
index obstruction to a change of sign at the cut. The fixed
fraction still tends to zero with r. C4 and ROOT remain open.

## C4-G · First-hit length (December 16)

**Paper result.** [First-hit length](../research/2026-12-16-c4-first-hit-length.md)
settles the strict sample alternative below on the full first-hit
rectangle. Assume the two incident axes at one Jordan point have
G≤0≤H. At every sufficiently small radius r, write s=r/√2. Before
or at the first hits of r, each of H<0 and G>0 occurs on a chord
longer than cr for every 0<c<1−1/√2. The samples can differ.
A comparison at (r,s) and (s,r) forces the two pushed degrees to
sum to −1. Absence of long strict samples would make both equal
the degree at (s,s), by moving a target on the intervening strips.
Interior radial returns are unrestricted.

For each residual separately there is a genuine contact of chord
length at least r−s or a pair of contacts at one acute endpoint
of radius s bracketing an excursion of size at least r−s. If all
contacts for that residual have length below h≤(r−s)/4, a connected
family of such pairs covers an anchor arc of diameter at least
(r−s)/2. Over the arc, both predictions for the diagonal from the
original point to the moving anchor are within h/√2 of actual
curve points. The error and diagonal can shrink together.

[Opposite arms](../research/2026-12-16-c4-first-hit-length.md#8-the-two-approximate-corners-can-be-put-on-opposite-arms)
strengthens this conclusion. Winding puts the two points on
opposite initial arms simultaneously on a connected cover. The
new diagonal has length greater than h. Its predictions are a
point on the short connector and a perpendicular displacement
of length at most h/2 from the origin. In one arm assignment
the connector parameters must keep a strict order. Different
local indices at the actual ends of a negative excursion force
an earlier visit within h of a specified point of radius r.
[The two-disk argument](../research/2026-12-16-c4-first-hit-length.md#11-the-indices-must-agree-in-the-short-contact-regime)
excludes different endpoint indices when 2h≤r−s. For h≤(r−s)/4
one connected family of pairs retains a **common integer index**
over an anchor arc of diameter at least (r−s)/(2√2). Both pairs
of rotated hits can therefore keep the same assignment of arms.
Forcing coincidence or a change of missing sign remains open.

**Lean.** [MixedIndex](../SquarePeg/MixedIndex.lean) verifies the
degree arithmetic including the backward equality cases.
[ShiftPin](../SquarePeg/ShiftPin.lean) excludes a whole interval
of rotated contacts given the two-disk samples.
[ShellLift](../SquarePeg/ShellLift.lean) proves the moving-target
lift under the indicated approximation and clearance hypotheses.
[ExcursionPair](../SquarePeg/ExcursionPair.lean) proves simultaneous
connected projection over the indicated anchor set.
[ProjectionLimit](../SquarePeg/ProjectionLimit.lean) retains connected
coverage as errors vanish. [RotatedContacts](../SquarePeg/RotatedContacts.lean)
checks the predictions and length of the new diagonal.
[ExcursionIndex](../SquarePeg/ExcursionIndex.lean) proves the
two-disk obstruction to nonzero winding. The geometric
inputs and winding computation remain paper-level. The axes are a
local hypothesis. General winding has yet to force a common full
diagonal or a protected change of missing sign. C4 and ROOT are open.

## C4-G · Accumulating changes of label (December 15)

**Paper result.** [Two strict signs](../research/2026-12-15-c4-record-labels.md)
removes the last label case of the moving anchor argument below
when both directions of endpoint sharing are allowed. If all short
chords incident to one point satisfy G≤0≤H, arbitrarily small
straddling rectangles have G>0 somewhere and H<0 somewhere.
The witnesses can differ. Assuming one weak inequality throughout
forces an exact first-hit contact and its midpoint on the curve.
Comparing the same two backward first hits in two difference maps
then costs at least 45° per factor of √2 within a strict half-plane.
Four steps are impossible. The argument permits arbitrary returns.

[The scale refinement](../research/2026-12-15-c4-record-labels.md#8-a-physical-scale-or-exact-triangles-at-prescribed-right-vertices)
gives a genuine contact of each kind at every sufficiently small
radius r, before or at the first hits, retaining an acute endpoint
farther than r/4 from the anchor. More precisely, for 0<c<1−1/√2,
either a strict H<0 sample has chord length at least cr or every
nonzero boundary point on the initial arms up to radius r/2
occurs as the right vertex of an exact triangle with acute
endpoints on the two arms and chord length at most cr. Reflection
gives the G>0 alternative separately. The new result above excludes
the short-chord case on the full box. In the earlier argument,
[integer degree on the side cylinder](../research/2026-12-15-c4-record-labels.md#9-a-connected-family-at-prescribed-right-vertices)
gives one compact connected family over any prescribed compact
subarc of these vertices avoiding the anchor. The family is
protected but has only one missing sign. Distance from the anchor
does not bound the physical leg below across radial returns.

Under square exclusion, near the actual-sign limit, one acute
endpoint now carries **either** strict G and H tests with opposite
missing signs **or** a strict alternating triple of the same sign.
Every test in the list uses that endpoint as initial, or every test
uses it as terminal. Each list persists over an interval. Excluding
the pair alone would still allow a return across levels 0,1,0.

**Lean.** [AvoidingLift](../SquarePeg/AvoidingLift.lean) now allows
arbitrary uniformly close nonvanishing approximations.
[FirstHitAngle](../SquarePeg/FirstHitAngle.lean) proves the strict
half-turn bound for matching edge lifts. The Jordan chart, exchange
sign, backward iteration and label argument are paper steps.

**Open.** Match the second acute parameter or connect genuine
triples of opposite missing signs at positive scale. The separated
gap intervals themselves give distinct second parameters. C4 and
ROOT remain open.

## C4-G · Moving terminal anchors (December 15)

**Paper under square exclusion.** [Strict nested tests](../research/2026-12-15-c4-moving-acute-anchors.md)
strengthens the linked-class conclusion of #231. Both gap orders
now occur with terminal sharing, each on an interval of anchors
with two strict tests. They accumulate at the same linked limit
and keep the two parent classes. If every small terminal gap at
the limit gives the selected H contact, one interval carries H,G
and arbitrarily many additional outer H tests, chosen finitely in
advance. These tests are not asserted to be on the alternating
quartet of #231.

The separate actual-sign selection of #229 gives strict terminal
G tests of both signs near its limit, after orienting the order
as ABC. Unless a common terminal admits an opposite-sign G,H pair
or three alternating strict tests, both predicted corners have
reversed weak sides on an entire incoming germ, simultaneously
strict at arbitrarily small gaps. Then H+,G+ and G−,H− occur on
possibly different nearby intervals. If neither endpoint direction
admits an opposite-sign pair or alternating triple, the same
reversal holds for every short chord
incident to that limit. [First-hit caps](../research/2026-12-15-c4-straddling-diagonals.md)
exclude this reversal on **all** straddling chords, even with
uncontrolled returns. An isolated change of label is impossible.
The argument here leaves chords between points of the same
label uncontrolled at accumulating changes. The stronger local
result above addresses this case. The logarithmic spiral in
[§8](../research/2026-12-15-c4-moving-acute-anchors.md#8-limits-of-these-implications)
shows why the reversed signs alone are insufficient.

**Lean.** [MarkedWall](../SquarePeg/MarkedWall.lean) transfers a
selected strict test from the bottom to one vertical side even
with unselected zeros on top. [TerminalPinBlock](../SquarePeg/TerminalPinBlock.lean)
gives the directed secants for the two possible image arms.
[AvoidingLift](../SquarePeg/AvoidingLift.lean) obtains a single
argument on compact tests by a small avoiding translation.
The Jordan application and degree counts are on paper.

**Open.** Force a common second acute endpoint on the same
configuration, or exclude the remaining concentration. Neither
three alternating tests at one terminal nor two lists approaching
the same position supply that endpoint. No connected passage
between the two orders away from collapse has been proved.
C4 and ROOT remain open.

## C4-G · Nested acute endpoints (December 15)

**Paper under square exclusion.** [Two gap orders on one quartet](../research/2026-12-15-c4-nested-acute-endpoints.md)
uses the first [linked pair count](../research/2026-12-15-c4-linked-diagonal-classes.md)
of #230. Vary just one gap and compute the boundary degree for
equality of one acute endpoint. A transition of the other class
localizes its roots near a fixed position while the larger-gap test
retains a positive upper cut. Synchronization works even for
disjoint dense lists of cuts.

At one common small gap the four alternating triangles can now
carry two additional genuine triangles on a single connected family.
One G diagonal and one H diagonal each share an acute endpoint with
a strictly larger-gap complementary diagonal. Both coincidences use
initial endpoints or both use terminal endpoints. The smaller
diagonals are strictly ordered in both parameters, so the two
anchors are different. Each compact positive gap interval in range
has its own positive protection. Inner legs can also be matched
without the order requirement. Equal inner subarc diameter retains
weak order but allows plateaus.

**Lean.** [AcuteTests](../SquarePeg/AcuteTests.lean) combines the
two geometric endpoint tests with [cut synchronization](../SquarePeg/CutSynchronization.lean).
The proof uses an [earlier-point minimum](../SquarePeg/TerminalGerm.lean),
[incident arc overlap](../SquarePeg/PinOverlap.lean) and
[opposite spiral exclusion](../SquarePeg/SpiralPins.lean).
[Marked alternation](../SquarePeg/MarkedAlternation.lean) and
[moving subarc diameter](../SquarePeg/ArcGauge.lean) supply the
selection and limit steps. The degree constructions and the existence
of the six-contact family remain on paper. See the [audit](c4-constraint-formalization-audit.md).

**Open.** Move between the two nestings on a connected family
preserving the same endpoint equality away from collapse, or force
the second endpoint directly. The two extra contacts have larger
parameter gaps, with no corresponding strict length comparison.
Their missing signs are constant individually and may agree. The
separate actual-sign choice of #230 does not supply signs on this
family. Hollow concentration and arbitrary radial returns are still
unresolved. C4 and ROOT remain open.

## C4-G · One diagonal region across scales (December 15)

**Paper under square exclusion.** [One connected region](../research/2026-12-15-c4-connected-diagonal-region.md)
starts with the [actual sign count, §9](../research/2026-12-15-c4-actual-sign-parity.md).
Use increasing acute endpoints u,u+g and signed distances G,H of the
two predicted right vertices. Near the same limiting position one
component U of G≠0 carries degree ±1 for normalized direction and
gap all the way down to zero. Imposing a sufficiently small physical
leg or residual radius retains total degree ±1 and at least one
component of absolute degree one. At each such leg a connected
passage in U approaches both genuine G=0 signs and hits H=0.

On each small gap row the total H degree in U has absolute value one.
The full degree ignoring U vanishes separately by order, winding
vector and middle bin. This gives paired inside and outside counts
through nested bins. A separate ordered crossing argument in §7
retains a common class at each fixed stage. It gives a connected
family of four genuine triangles ordered in **both** acute parameters
at equal gap over each compact interval in range. The H contacts
share the class and the G contacts have opposite missing signs.
Cancellation can change when bins split, so no nested choice of
these ordered quartets has been proved. Section 8 restricts duplicated
collapse labels to locally finite contacts at each fixed supporting
radius on the selected side, with the specified refining lists and
in the absence of a genuine family returning to distinct positions.

**Further paper result.** [Linked diagonal classes](../research/2026-12-15-c4-linked-diagonal-classes.md)
counts G before H on a row. A simultaneous contact of orders ABC and
BQC on a smooth approximation contributes once per forward cyclic
square orbit. Odd pair degree gives nested bins for **both** classes
with fixed vectors and the same limiting position. Ordered contacts
alternate G,H,G,H or H,G,H,G at a common gap in a connected family.
In a second choice the G pair has opposite actual missing signs and
the H pair shares a class at each stage. The first choice does not
force the sign difference. The second has no fixed H vector across
refinements. [Linked order](../SquarePeg/MiddleSquare.lean) and
[alternation](../SquarePeg/AlternatingWord.lean) are verified in Lean.

**Lean.** [Plane crossing](../SquarePeg/PlaneCrossing.lean),
[component selection](../SquarePeg/BandEdges.lean),
[exact levels](../SquarePeg/LevelPassage.lean),
[boundary interpolation](../SquarePeg/BoundaryContact.lean) and
[finite matching](../SquarePeg/MatchedInterval.lean) verify the
topological and combinatorial steps listed in the [audit](c4-constraint-formalization-audit.md).
The Jordan counts, scale degrees and crossing words remain on paper.

**Remaining C4 step.** Force a common second acute endpoint or retain
genuine triples through the sign change at a protected scale. The
ordered equal-gap quartet and the fixed-leg passage are different
selections. A plateau of the auxiliary function can lie off the
genuine boundary, and the passage can traverse diagonals with neither
completion genuine. Hollow concentration and uncontrolled radial
returns are still possible. C4 and ROOT remain open.

## C4-G · One exchange length and ordered four-contact families (December 15)

**Lean.** For any continuous injection of the circle into the plane,
[exact_chord_length](../SquarePeg/ExchangeChord.lean) gives a positive
length e and a compact connected family K of ordered chords, invariant
under exchange, all of length e. Every other such invariant family
attains e somewhere. Every connected sweep between the ends of the
ordered cylinder meets K. The proof uses [intersection by a circle
phase](../SquarePeg/ExchangeIntersection.lean), [clopen separation](../SquarePeg/SwapSelector.lean)
and [an exact level argument](../SquarePeg/ExchangeLevel.lean).
No smoothness, path selection or square exclusion is required.

**Paper under square exclusion.** The [exchange transfers](../research/2026-12-15-c4-exchange-length.md)
use the exterior lift from #216 below e. Outward rays exclude uniformly
closed-interior completions on K. Shortening the exterior pair before
lifting excludes uniformly closed-exterior completions. This forces a
right-isosceles triple of diagonal e with the missing vertex on the
globally selected side. Essential leg sweeps hit K at original diagonal √2 e.

Independently, [cyclic localization](../research/2026-12-15-c4-cyclic-charges.md)
uses the odd side degree and #221 §28 to separate the actual cyclic
orders. [Lifted turns](../research/2026-12-15-c4-lifted-side-turns.md)
isolate the forward zero tuple by [verified rotation arithmetic](../SquarePeg/CyclicTurn.lean).
The degree argument gives a genuine strictly tall rectangle with
directed short side in K, and rhombi of side e on both angular ranges.
The paper dependencies are linked at pinned revisions. The geometric
degree claims remain outside Lean.

**Open.** Force a square coefficient at protected scale or make the
shorter triple family essential. Coincidence of length does not identify
the chord or coefficient. The fixed positive length locus itself admits
the forward offset lift. Prescribed offsets approaching one allow total
collapse even with all four turns controlled. The hollow concentration
and uncontrolled return branches therefore remain live. C4 and ROOT
remain open.

## C4-G · Moving contacts and separated returns (December 14–15)

**Lean.** [Moving incidence and contacts](../research/2026-12-14-c4-aligned-incidence.md)
proves relative phase transport for a configuration-dependent interior reference,
connected localization over compact connected parameter spaces, and transfer from
a relative exterior endpoint obstruction to an absolute obstruction on actual
contact chords. The [audit](c4-constraint-formalization-audit.md) identifies
the chart, sign and essentiality hypotheses. The proper degree and the existence
of the initial essential family on an arbitrary hypothetical counterexample
remain paper-level.

**Paper.** [Farthest disks](../research/2026-12-15-c4-farthest-returns.md)
force simultaneous straight and circular returns on one exterior configuration.
The two returns share a boundary arc with the same two farthest endpoints.
Using the signed strip winding of [PR 216](https://github.com/Ccampbellwitt/SquarePeg/pull/216),
[one connected family](../research/2026-12-15-c4-separated-band.md) stays
separated at positive scale across the three relevant cuts. The end cuts
have opposite missing signs. The middle has at least five distinct genuine
points. [Twisting the exterior index](../research/2026-12-14-c4-twisted-physical-degree.md)
also gives two far genuine directions when the missing vertex is nearer.

**Failed shortcut and remaining objective.** A [liftable cusp branch](../research/2026-12-14-c4-aligned-obstructions.md)
can [block every avoiding loop](../research/2026-12-14-c4-aligned-loops.md)
of nonzero boundary degree and exhibit both returns. The closing edge
supplies a square elsewhere. Between the three cuts, neither completion
need be genuine. The next step is to retain a genuine perpendicular
completion on an essential family of shortened chords, or rule out
collapse at the large center shifts on the same winding flanks. Neither
the hollow nor folded-return estimates provide that matching. C4 and ROOT
remain open.

## 2026-12-12 — Local returns and the remaining global step

[Oblique turnaround](../research/2026-12-12-oblique-turnaround.md) removes the thickness restriction in PR203 §5. A single exact arm traps shallow continuations within phase 50000/k² at pitch scale. The six-variable argument also permits small phase errors and radial backtracking. Only the [radius and tangent algebra](../SquarePeg/ObliquePhase.lean) is Lean-verified. The final counting argument gives repeated crossings when distributed extraction fails in separated proper windows. Their lift separation gives no planar clearance.

[Connected return obstruction](../research/2026-12-12-connected-return.md) shows why the phase bound cannot alone close C4. Two affine arms sharing a tip can have persistent opposite winding and vanishing strip area while their union is square-free. This paper-level counterexample leaves the exterior continuations unspecified. The active task is to use those genuine continuations on the same fixed curve to force protected contact or a winding budget contradiction. Iterating the local phase estimate lacks reference coverage and starting-face error control. C4 and ROOT remain open.

## C4 update from paired mass to signed returns (2026-12-12)

**C4 remains open.** The [endpoint grid](../research/2026-12-12-chord-grid.md) now connects the [paired winding mass estimate](../research/paired-boundary-winding.md) directly to the comparable-band analysis. For both genuine flanks at one common center, potentially at different scales, either a passage in [b, 3b/2] has angular oscillation at least K or the signed sum assigned to crossings of [b, 6b/5] has magnitude at least 3πK in the common orientation. Here b = 4R²(5/6)^j and K = c/(300 b (j+1)²). Returns through the unresolved inner disk cost only a bounded signed increment each. This uses integrated common mass c, not merely high index at one point.

The angular case feeds the adaptive grid with depth proportional to 1/((j+1)√(b log(S/b))). This gives many adaptive crossings or an exponentially thin wound passage with small fourth-contact clearance. The signed alternative retains cancellations but can include contributions from adjacent cells. The earlier question of extracting c/b oscillation without a return alternative is still open.

* [Folded returns](../research/2026-12-12-folded-return.md) extend both ends of the PR206 example by any finite number of nearly coincident affine passages while keeping the local arc square-free. Counting crossings alone cannot exclude this.
* [Phase separation](../research/2026-12-12-phase-spread.md) strengthens the polynomial estimate for exact affine arms. Before escape, one edge interval needs order (kh)^(1/4) crossings with separated lifted phase ranges. The folds above can occupy just two phase bins. This is an escape constraint, with no known contradiction for genuinely separated returns.
* [Steep angular tangents](../research/2026-12-12-steep-tangent.md) give protected squares from a strict peak or valley of a continuous rescaled limit in the dense additive family. The category argument concerns profiles only.

* [Peak and valley estimate](../research/2026-12-12-superlog-peak.md) bounds every reversal of a square-avoiding continuous additive limit on a compact interior interval by O(W log(e/W)) at width W. Balanced subdivision then gives finite p-variation for every p > 1 on that interval. This is a bound on the limiting profile only.

[ChordGrid.lean](../SquarePeg/ChordGrid.lean) verifies weighted selection from a finite budget, summability and supporting scalar bounds, including the peak correction and single-point variation estimate. The input reduction, planar topology, integration and contact arguments are paper-level. The next task is to use the signed return terms or the thin passage on the actual curve. Neither family of models is known to exhaust these cases.

## C4 update on edge excursions and rough profiles (2026-12-12)

**Still open.** Two paper-level results narrow the return alternatives.

* [Restricted degree on excursions](../research/2026-12-12-cluster-degree.md) forces at least order (kh)^(1/4) genuine crossings of one of the two edge intervals along each exact-arm continuation when kh/(1 + log(1/R))² diverges. The argument keeps earlier returns by summing signed degrees on triples of middle segments. Ignoring them would lose possible contributions after restricting by phase sign. Same-side bounces count, so this result does not replace the logarithmic bound on middle crossings.
* [Rough additive profiles](../research/2026-12-12-rough-rank.md) allow a nonconstant continuous angular modulation differentiable on any set of positive measure, or constant on a subinterval. Dense genuine approximating passages then give an exact square. A nonzero derivative uses a radial diagonal and a determinant test. Zero derivatives use a steep secant and a midpoint target. Both arguments protect the square before passage approximation.

[RoughReturn.lean](../SquarePeg/RoughReturn.lean) verifies the expanded determinant, coefficient obstruction, midpoint estimate, tuning, perturbation bound, discrete threshold change and scalar budget. The excursion decomposition, degree invariance, measure arguments and extraction remain paper-level.

**Next obligation.** Obtain the reference structure from paired winding or contradict the necessary returns. No upper bound on edge excursions follows from the lower bound, and many crossings need not give dense limiting levels. Even in the additive model the tests leave continuous profiles with no plateau and finite derivative only on a null set.

## C4 update on repeated returns and local square forcing (2026-12-12)

**C4 remains open.** The following two advances at paper level address different branches of the return problem.

* [Two-sided returns](../research/2026-12-12-phase-returns.md) sharpen the retreat conclusion below. If kh divided by (1 + log(1/R))² diverges for an exact affine arm, then before the first exit on either side its genuine external continuation must traverse the same middle band at least floor(log base 4096 of (kh/10⁷)) times. This applies separately to the two external paths in PR206 even when they dip into the core. Controlling only the last crossing would miss phase errors from earlier visits. The proof controls three overlapping radial ranges in each episode.
* [Local square forcing](../research/2026-12-12-corrugated-rank.md) rules out the sinusoidal high-return example of the adaptive grid as a square-free model. More generally, dense genuine passages approximating regular C² level arcs give protected contact when the complex second-derivative ratio varies along one level. For a closed regular annular family, failure throughout forces concentric circles. The open-chart classification uses C⁴ regularity. These are restrictions on smooth limits, with no compactness theorem yielding such limits yet.

[ReturnRank.lean](../SquarePeg/ReturnRank.lean) covers the phase numerator, quantitative box bounds, sign arithmetic, recovery of four levels, the centered determinant and mixed-derivative polynomial identities. The analytic, degree and extraction arguments are outside these checks.

**Remaining objective.** Use the original paired winding to obtain a contradiction for uncontrolled returns or protected fourth contact. The count is a lower bound, and even many crossings do not by themselves supply a dense smooth family. The signed-area to comparable-band step remains open.

## C4 continuation and clearance (2026-12-12)

**C4 remains open.** Three paper arguments sharpen the constraints on one fixed hypothetical square-free Jordan curve.

* [Outward continuation](../research/2026-12-12-outward-cascade.md) pays for the logarithmic doubling cost even for exponentially thin affine arms. Both external continuations of the shared-tip example from [PR206](https://github.com/Ccampbellwitt/SquarePeg/pull/206) must return nearly to the tip in squared radius and unwind almost all of the arm's angular advance. This leaves the possibility of further returns. The reverse passage has only a full-turn phase bound, insufficient to reuse the quadratic phase estimate.
* [Adaptive radial grid](../research/2026-12-12-adaptive-grid.md) accounts for passages that oscillate on both sides of a grid vertex by overlapping consecutive crossings. Under the high-winding hypothesis in §5, either the grid records at least H/(12π) transitions or a single exponentially thin passage retains H/10 angular oscillation. The earlier loss proportional to the return count times the local angular threshold is avoided.
* [Outward completion sweep](../research/2026-12-12-slit-sweep.md) uses two choices of missing vertex to select a connected family of completions lying radially beyond genuine contacts. The clearance bound gains a factor of order 1/H for a passage of angular oscillation H, including hollow passages with no bound on returns. Combined with the grid's thin alternative, it gives clearance at side cutoff √b/2 of order at most √b · 4^(−n)/H. No matching lower bound at shrinking side lengths is known.

[WindingSweep.lean](../SquarePeg/WindingSweep.lean) verifies nine supporting declarations covering reconstruction, root uniqueness, packing induction, clearance arithmetic, grid accounting and continuation margins. The pinned build passed and the axiom audit found only `propext`, `Classical.choice` and `Quot.sound`. The degree, topology and extraction arguments remain paper-level.

**Remaining objective.** Force a genuine fourth contact or contradict concentration from the original signed-area defect. Neither the comparable-band input nor control of the high-return alternative follows from these estimates. Repeated returns can invalidate a phase induction started at an artificial endpoint.

## C4 update (2026-12-12)

**C4 remains open.** The following paper-level results use genuine passages on the same curve. The Lean modules cover selected arithmetic and logical deductions. Brouwer degree, existence of the input passages and the full geometric implications remain outside those modules.

* **C4a.** The [single-arm argument](../research/2026-12-12-collar-trap.md) uses two positive radial increments of order h. It removes the old requirement that kh² be large for PR203's hollow cap. The [small-gap argument](../research/2026-12-12-micro-cap.md) covers every positive phase gap below 2π for the stated affine arms and shallow caps, including curved caps. General winding supplies no known h² phase accuracy. See [CollarTrap](../SquarePeg/CollarTrap.lean).
* **C4b.** A [last-hit degree argument](../research/2026-12-12-common-root.md) compares two inner continuations at the same outer point even in a hollow collar. Opposite projections force outer winding. The example output width 7e at separation 8e fails the nearby-band test. See [CommonRoot](../SquarePeg/CommonRoot.lean).
* **C4c.** [Repeated crossings](../research/2026-12-12-crossing-cost.md) quantify the radial cost of backtracking in separated windows. [Multiscale concentration](../research/2026-12-12-concentration.md) bounds discarded winding through many resolutions. With bounded returns and angular range at least c/b, a passage survives in exponentially small relative width, forcing small fourth-contact clearance on every ray. Clearance tending to zero with side length does not yield a nondegenerate limit. See [ConcentrationBudget](../SquarePeg/ConcentrationBudget.lean).

Local verification on Lean 4.20.0 with the pinned Mathlib succeeded for `lake build SquarePeg.CollarTrap SquarePeg.CommonRoot SquarePeg.ConcentrationBudget`. All twelve new declarations report only `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`.

**Overlap with [PR206](https://github.com/Ccampbellwitt/SquarePeg/pull/206).** That branch already gives the oblique two-increment construction and a repeated-crossing argument. Its [connected return](https://github.com/Ccampbellwitt/SquarePeg/blob/257751772c9847dacc6f3db96ceac8660f07be84/research/2026-12-12-connected-return.md) has a shared tip, so the positive-gap cap result here does not apply. The distinct gains here include the microscopic cap proof, the inward reach of the collar, the common last-hit test, and iteration with radial returns.

**Next obligation.** Derive protected contact or a contradiction from the actual paired winding. The estimates leave uncontrolled repeated returns and hollow thin layers. In particular the single-band input c/b still needs justification from the signed-area defect. Do not infer confined winding by telescoping first hits across radial returns.

## Connector continuation audit (2026-12-11)

[Connector continuation audit](../research/2026-12-11-connector-continuation-audit.md): ordered crosscut Hausdorff clustering and exact protected degree transfer are paper-level; the simple limiting arc and its nonzero local degree remain extraction hypotheses. A single affine wound spiral plus a narrow genuine same-side cusp and slow outer ray can be square-free as a disconnected local set; global connectors are indispensable. New connected three-contact degree theorem transfers deep inner angular oscillation H to ANY genuine outer radial crossing with W >= min(Theta-3pi,H-pi-2arcsin(tau)), using one narrow reference, arbitrary backtracking and no selected solution branch. It supplies the second outward reference when the inner passage is sufficiently deep and confined; hollow winding does not supply that passage automatically. Supporting scalar algebra is in ConnectorContinuationAudit.lean. Prior chat-only flux, phase and gate estimates with unverified hypotheses are not promoted. The fixed C4 target remains global extraction from genuine paired winding on one curve, followed by C5/C6 and the full conjecture. The next proof attempt must use global connectors or exclude hollow concentration, not assume deep access or a stable limiting square.

## Latest audited progress and fixed next obligation

[Global winding, phase rank and rate-free extraction](../research/2026-12-11-phase-rank-global-winding.md) now excludes persistent affine spiral detours on a fixed hypothetical square-free curve. Nearby bands can be separated with logarithmic angular loss. Continuous phase rank produces exact local squares on nonlinear radial arms (including inverse-power spirals); failure of rank in a strictly monotone continuous limit gives local affine or shifted-logarithmic rigidity. Partitioning two fixed radial windows removes any convergence-rate requirement: a nonconstant continuous limiting phase with K/log²(1/R) tending to infinity gives a contradiction under the radial graph and radial coverage hypotheses. These are paper-level arguments with scalar Lean certificates. Same-endpoint localized length divergence and marginal signed-degree transport are rigorously weaker than the needed global contact claim; local square-free detours and the acute-cone example explain why. Prior chat-only estimates not used here remain unaudited rather than marked proved.

**Next:** derive distributed confined passages (or a protected exact-contact configuration) from the original genuine paired winding itself, including arbitrarily rapid radial backtracking and exceptionally thin layers. Neither normalized profile convergence nor radial graph structure may be assumed. If this implication holds, the existing C5/C6 bridges yield the full conjecture. It has not been proved.

## Current certificate and next proof obligation

The new [connector transport note](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-10-connector-pocket-transport.md) gives the explicit sufficient condition. Given two genuine vertical corridor strands with separation h>2e and transverse errors at most e, define the exact square completions P,Q and L(U,V)=(U-h,V+U-b). Then |P-L(Q)|<=sqrt(5)e. For a pocket D bounded by a genuine arc and a crosscut sigma and a genuine witness K, it suffices that:

- The inverse target heights V-h and U-b+V-h stay more than 2e and 3e, respectively, inside their actual strand endpoint ranges.
- L(K) joins the inside and outside of D with endpoint clearances exceeding sqrt(5)e.
- L(K) stays farther than sqrt(5)e from sigma.

This forces an exact square of side >=h-2e, without radial monotonicity or a selected contact branch. An alternative is the [moving-disk contact degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-10-moving-disk-contact-degree.md): local single-strip isolation gives total contact degree n² (n the signed reference passage count), constant along a moving chart. Opposite genuine interior/exterior fourth-point witnesses force a square without a continuous contact selection or chart seam matching. [Angular gates and translated-graph degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-10-angular-gate-translated-graph-degree.md) replace sliding endpoints by lifted turn labels, provided local radial control holds; a derivative-free opposite-monotone contact criterion proves stable squares for translated profiles, including the corrugated winding example. An earlier task is extracting radial control plus opposite witnesses, or a stable four-contact box from actual correlated profiles, not assuming that large oscillation implies reversal or that the alternatives are exhaustive. Two genuine caps closing the same two strands would constitute the entire Jordan curve; this cannot be extracted within a proper shrinking subarc. If an endpoint escapes, track which real boundary or artificial chord it meets. A disjoint witness arc with a nonzero fourth-vertex index difference is an alternative allowing intermediate collapse. The weighted variation alternative must also be addressed, not silently discarded.

## Active signed-bank reduction (2026-12-11)

See [signed-bank narrow-strip extraction](../research/2026-12-11-signed-bank-narrow-strip-extraction.md). A chord-closed winding witness of magnitude N yields at least N genuine same-sign excursions around q, and two proper crossing banks with signed degree N and -N. In either bank the normalized sum of combined endpoint gaps and enclosed strip areas is <=3, hence at least half the consecutive pairs have cost <=6/(N-1). The original concentration gives Omega(R^-2) pairs with O(R^3) combined endpoint gaps and O(R^4) strip area, but h/R can vanish. Under a common cone k<1 square-free narrow-neck rigidity controls cumulative gap budgets and gives conditional parallel limits; a near-parallel disconnected stack may still contain no square. A genuine transverse witness is essential. Under padded thin crosscut hypotheses the new three-contact confinement gives osc q<=10e+2delta and a weighted passage transfer inequality; normalization by total count can erase signed surplus, motivating the excursion selection. The earlier non-atomic-height tangent argument lacked scale control and is not relied on. Adaptive three-chord selection now supplies relative extraction; the next step is guarded area comparison or genuine reference-passage extraction, not assuming the selected banks are graphs or that small area gives flatness. All topology and analytic compactness remain paper-level.

## Current fourth-contact bridge (2026-12-11)

[Protected periodic four-contact research](../research/2026-12-11-protected-periodic-four-contact.md) consolidates the three-chord integral bound, bounded-aspect crossing banks, opposite passages, finite-2-variation reduction, protected shear witnesses and independent reference passages. The quantitative exterior and interior clearances are established under nested-pocket hypotheses, but finding the compatible reference passages is open. The alternate route uses [Valerio, arXiv:2610.21076v2, Theorem 1.2](https://arxiv.org/abs/2610.21076), for four essential polygonal cylinder loops with zero alternating area. A guarded periodic seam gives exact genuine square contacts when the area sign is inverted. More strongly, if delta>=0, t0=delta/L<min(g,G-H), translate only the fourth arc by t0+epsilon and take a limit. Three contacts are genuine and the fourth error <=t0. Thus square-freeness forces delta>=L min(g,G-H,mu_Gamma(d)), where d is the adjacent genuine arc separation. The exact limiting side is >=d>0. No universal clearance rate is asserted; the independent equal-area and area-inversion branches are covered. This cannot be extracted from packing alone (generic near-parallel line stacks). The necessary next proof must exploit genuine paired winding or turning to force that threshold violation, or supply the genuine reference passages. If either is proved for the same fixed square-free Gamma, C5 gives an exact nondegenerate square, contradicts C1, and proves ROOT. Neither is yet established; no full Lean theorem or proof completion is claimed.

## Evidence and branch history

| Branch | Existing source / reason for status |
|---|---|
| R1: fixed-size transfer | [Lean approximation bridge](https://github.com/Ccampbellwitt/SquarePeg/blob/main/SquarePeg/Approximation.lean), [limit bridge](https://github.com/Ccampbellwitt/SquarePeg/blob/main/SquarePeg/LimitBridge.lean); uniform noncollapse remains missing. |
| R2: spectral | [Four-point spectral audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-01-spectral-four-point-noncollapse.md), [shear audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-10-spectral-shear-nondegeneration-audit.md); finite energy alone permits boundary excursions. |
| R3: propagation | [Exact completion propagation audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-09-exact-completion-propagation-audit.md); abstract no-composition countermodel is not a planar Jordan counterexample. |
| C1–C2 | [Winding concentration frontier](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/winding-concentration-frontier.md), [paired boundary winding](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/paired-boundary-winding.md), [interleaved extraction](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-05-interleaved-winding-extraction.md). |
| C3a | [Alternating sector contacts](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/alternating-winding-sector-contacts.md), [ordered crosscut phase](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/ordered-crosscut-phase-compactness.md). |
| C3b | [PR 189](https://github.com/Ccampbellwitt/SquarePeg/pull/189), all checks passed but merge was rejected due to conflicts. The unique module, note and registry entries were recovered in PR201, merged after all checks passed. PR188's distinct seven scalar declarations were repaired and its historical note retained in PR201; both older PRs are closed as superseded. Analytic hypotheses remain conditional. |
| C3 failures | [Four-strand transfer](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/four-strand-transfer.md), [Fermat spiral obstruction](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/fermat-spiral-winding-obstruction.md), [direct completion audit](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-08-direct-completion-degree-gap-audit.md), [spiral locus escape](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-09-spiral-completion-locus-winding-audit.md). These refute shortcuts, not the conjecture. |
| C4/C5 support | [Compact completion degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-05-compact-completion-degree.md), [moving contact degree](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/moving-contact-degree-index.md), [opposite vertex index](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/opposite-vertex-index-certificate.md), [annular contrast](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/annular-contrast-square-degree.md), [three-band coverage](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-06-exact-square-radius-coverage.md). |

External theorem dependencies: Asano–Ike [rectifiable rectangular peg](https://arxiv.org/abs/2412.21057) and [Liouville regularity](https://arxiv.org/abs/2609.11598); Li–Pan [finite p-variation](https://arxiv.org/abs/2609.04918); Schwartz [rectangle trichotomy](https://arxiv.org/abs/1804.00740). These are the literature dependencies recorded in the repository; consult the precise hypotheses of the relevant version before use.

## Maintenance rule

With each substantive research PR, update this same document: keep the root and final goal, state the single active next objective, link the actual new results, identify which prerequisite changed, and record blocked/refuted inferences with the precise scope of their counterexamples. Mark conditional and paper-level deductions separately from full Lean verification. Do not promote an open extraction to a proved node because its scalar supporting identities pass CI. Keep the active path readable; older branches stay as an audit trail. Before attempting every objective, consult current main, this roadmap, the result registry, linked research notes, relevant Lean declarations and failed approaches. If the repository is insufficient, check applicable academic papers and their exact hypotheses; reuse established results alongside project proofs, explicitly identifying external dependencies and testing the actual missing implication. Do not create repetitive support-only PRs unless they materially serve the active objective.

## Change log

- 2026-12-10: initial full-tree audit synthesis; selected connector-to-square-completion as the active objective. Added graph-free corridor transport, disjoint-witness collapse protection, and local graph continuation as conditional tools; C4 remains open.
- 2026-12-10: corrected the local closed two-cap extraction; added moving-disk contact localization and signed passage degree. The new sliding-strip and witness extraction remains open. Chat-only general capped-channel claims are not promoted to established results.
- 2026-12-10: PR199 merged after all three checks passed. Added conditional angular-gate isolation, translated-graph IVT and robust continuous opposite-monotonicity degree, and explicit corrugated coil / finite-difference obstructions. C4a extraction remains open.

- 2026-12-11: PR200 passed Lean, Python, website and slides and merged. Recovered PR189 unique weighted-transfer files after its merge-conflict rejection; PR188 failed Lean and remains unmerged. Added the signed-bank reduction and scalar/packing certificates. The graph-free relative extraction is the active open goal at that point.

- 2026-12-11: audited PR188 CI logs (parser failure), preserved its distinct historical pairwise weighted transfer and repaired seven scalar declarations on PR201. Height-weighted flux now gives relative endpoint/area bounds or at least half of winding mass in an exponentially thin chord layer. Neither branch forces a square; both remain active extraction obligations.

- 2026-12-11: PR201 passed Lean, all Python versions, slides and site build and merged (501d7199). PR188 and PR189 were recovered and closed as superseded. Added the adaptive chord, localization, quadratic winding, protected shear and periodic four-contact audit, with scalar certificates. Active goal is guarded area inversion/near-balance or genuine reference-passage extraction. C5-to-FINAL remains conditional on closing C4.


## Post-202 consolidation — keep C4 fixed

See [audited winding turnaround consolidation](../research/2026-12-11-winding-turnaround-consolidation.md). The conditional radial-transfer recurrence reaches a fixed radius only given initial reference bands with adequate winding and relative width O(1/log(S/a)); the mixed contact boxes require genuine padded angular/radial crossings. A fixed zero-area Jordan curve with shrinking hollow double spirals disproves concentric deep-reference extraction from paired winding and fixed-curve compactness alone, at the specified centers. It is not a square-free Jordan curve. Protected affine turnaround forcing is a model result; arbitrary reference extraction and endpoint escape remain unresolved. A full turn alone may lack padding for arbitrary rotated windows, and the original real-edge argument required large k eta² (superseded by the oblique argument above). No prior chat-only claim of general extraction is promoted.

Next proof obligation: use the actual nested paired strips and their genuine boundary continuations, under square-freeness, to obtain an opposite-side restricted-degree witness path with all three existing contacts genuine and protected, or a scale-sensitive area/winding contradiction. Track every escape and artificial cap. Existing periodic/transfer/contact lemmas are tools, not separate active goals. Only once this implication is proved for the same fixed original curve does C5 give a nondegenerate square and C6 contradict C1, completing ROOT. Lean currently covers scalar algebra, not the general C4 extraction or the full conjecture.

## 2026-12-12 — Annular completion barriers and corrugated phase audit

See [annular-corrugated audit](../research/2026-12-12-annular-corrugated-audit.md) for the recent chat deductions, corrected hypotheses and limitations, and [CorrugatedPhaseAudit.lean](../SquarePeg/CorrugatedPhaseAudit.lean) for supporting scalar identities (module built locally, full CI pending).

* C4a: Matschke Theorem 1.3 gives annular seam caps a positive square-size cutoff. A bank of nonzero winding-label seams implies the clearance budget 2D mu <= b-a. Short seams between distinct lifted labels meet the compact exact completion set; rectangle duality supplies local spanning continua. Global gluing and genuine access remain OPEN.
* C4c: in the annulus with b≤1.1a, completion-free proper radial crossings obey the paper-level detour estimate W+6V>=H-4*pi. This is not a bound on net winding or a contradiction for unrestricted Jordan curves.
* C4a/C4c: the explicit sinusoidal corrugated model has a transverse square; padded genuine passage transfer and quarter-turn residual sign reversal cover additional recurring near-circular profiles. Extraction from actual returns remains OPEN.
* C4a/C4c: the nonconstant fourfold C^2 exact additive winding model has a second-order contact obstruction; sufficiently fine pitch p=o(w^2) permits a protected lattice contact. The ultra-thin obstruction is only local to controlled near-centered configurations. Section 4a gives a separate paper proof for side Θ(w) at any pitch for fixed positive nonconstant C² periodic g, m≥8, w→0 and passage error o(w²). This side can collapse.
* C4a: a protected phase-zero start and sufficient angular reference coverage give a conditional genuine-connector phase bound |h|<=pi*p+O(p^2), via a nonsingular two-contact system and IVT. An interior phase-zero start on the exact arm cannot branch on a Jordan curve. Earlier lifted-bank and nested-cap assertions are recorded as candidates requiring independent audit, not certified facts.

* C4a/C4c: [§5a of the audit](../research/2026-12-12-annular-corrugated-audit.md#5a-continuing-from-either-actual-endpoint-by-shifting-the-three-labels) shifts three labels to cover either genuine endpoint through N turns in either direction, assuming m≥8N, 2πmp≤1 and 4ε+C(Np)²<πp. The approximate passage may backtrack. The phase bound πp+3ε+C(Np)² is a conditional paper result. Lean checks the residual algebra. Folded returns remain possible.

**Next objective (unchanged C4):** work on the actual genuine global continuation at its first exit from a protected region, or derive reference coverage from paired winding on the same fixed curve. Prove a protected contact or a fixed-curve budget contradiction; do not add another conditional model certificate in place of this missing implication. See [Codex handoff](codex-c4-handoff.md). C4 and ROOT remain OPEN.

## 2026-12-12 — Complementary passage from actual winding

[The lifted crossing argument](../research/2026-12-12-lifted-bank.md) addresses the first §2 candidate of the annular audit. At the common winding center, a trimmed genuine flank of angular range H forces a complementary passage with opposite orientation spanning H−2π−2η inside the same radial range. Trading angular width for multiplicity gives ordered close contacts on one pair over a diverging angular mesh, even with uncontrolled radial returns. [Lean](../SquarePeg/LiftedBank.lean) verifies the finite sign count. Planar extraction is paper-level. Lifted strips may overlap after projection and the nested-cap candidate remains unaudited.

C4 and ROOT remain open. The next step is to control genuine excursions **between** ordered contacts or use those excursions for a fourth-contact obstruction. Small summed gaps alone do not give protected passage coverage.

## 2026-12-12 — Fourth completions strictly between turns

[The cyclic degree argument](../research/2026-12-12-turn-barrier.md) compares consecutive labels of a missing contact. For a genuine winding passage of angular range H with 0<a≤r≤b<(1+√2)a it gives a connected lifted set of fourth completions **inside the same band**, of side at least a and angular width arbitrarily close to H−2π. No outer access or smooth reference is assumed. For H≥12π, multiple genuine contacts require displacement at least H/4 before reaching either radial edge in either direction. A separate per-ray budget bounds the sum of visible radial jumps across turns by 2(b−a). These are paper arguments. [Lean](../SquarePeg/TurnBarrier.lean) verifies the reconstruction margin, degree arithmetic and finite jump accounting.

C4 and ROOT remain open. Neither displacement before exit nor endpoint jump size bounds variation inside a return. The next target is to control changes of ray between successive large jumps, or extract a long comparable passage from the signed-return case of the chord grid.

## 2026-12-13 — Net angle at first exit on both flanks

[First exits and moving rays](../research/2026-12-13-net-exit.md) bypass the signed-return alternative **for exit control**. On each genuine flank at the common winding center, a proper radial crossing retains all but 4π of the angular range H. On an interval of width at least H/12, both first radial exits have absolute net angular advance ≥H/8, even for hollow bands with arbitrary radius ratio. Consecutive turns match entire traces in a polar grid, including moving-ray witnesses. Separately, the connected fourth-completion sweep extends to arbitrary ratios unless two genuine contacts π/4 apart in lifted angle have radius ratio >√2. These are paper arguments. [Lean](../SquarePeg/NetExit.lean) checks interval selection, grid stabilization and the exceptional jump inequalities.

C4 and ROOT remain open. The exit signs can agree and matching points need not match passages. The next target is to turn the recurring large changes over π/4 into protected genuine contacts, or force a collision with the completion sweep in the other case. Absolute radial errors still matter near the center.

## 2026-12-13 — Matching genuine passages between prescribed cells

[Passage transfer](../research/2026-12-13-passage-transfer.md) selects disjoint whole angular crossings on each flank at the common center. On a grid of B cells, at least floor(N/(13B³)) of N crossings realize the same sets of cells visited by trimmed subarcs between any two disjoint gate cells. This matches the connecting passage for the π/4 exception of the net-exit argument and transfers angular padding when an initial passage is confined. The topology is paper-level. [Lean](../SquarePeg/PassageTransfer.lean) checks finite signature transfer, the counting budget and endpoint estimates.

C4 and ROOT remain open. The same visited cells need not occur in the same order. Control the actual detour between the two gates or turn a failure of confinement into protected fourth contact. The relative scale of witnesses in the deepest core remains uncontrolled.

## 2026-12-13 — Relative precision on both flanks

[Relative matching and paired caps](../research/2026-12-13-relative-caps.md) selects the common center using an integrable endpoint weight. On each original flank one obtains Ω(W^(1/11)) matched long angular crossings or that many disjoint returns with **both radial legs matched together**. Angular and log-radius errors tend to zero throughout the selected passages, even at the lower stopping scale W⁻³. Absolute net advance to either original first radial exit remains at least πW/8. The geometric extraction is paper-level. [Lean](../SquarePeg/RelativeCaps.lean) verifies the noncrossing graph count, scale floor, separation of stops and pair budget.

C4 and ROOT remain open. In the angular case the eighth-turn jump transfers with relative precision but may lose strictness. In the radial case the two legs belong to the same genuine cap, but the intervening arc can fold. Control that arc or extract a protected contact. The construction avoids the deep core for these passages only.

## 2026-12-13 — Nested caps and paired endpoint access

[Whole nested returns](../research/2026-12-13-nested-caps.md) strengthen the radial alternative of #213. Either a long angular passage survives or nested caps enclose one original flank endpoint. With the paired conformal input the same disks contain the corresponding other endpoint and trap both exterior components until radius δ. The whole caps, including the arcs between the two legs, now have matched gate signatures and separate common first- and last-visit orders. The index and separation proof is paper-level. [Lean](../SquarePeg/NestedCap.lean) verifies the probe windows, comparison alternation and counting budgets.

C4 and ROOT remain open. The next task is to exploit the two genuine continuations trapped at the same endpoint pair. They can still escape through the small base circle. First and last visits do not determine intervening repetitions. The angular alternative still needs a forced fourth contact or a scale contradiction.


## 2026-12-13 — Preserve C4-A and pursue C4-B constraint compatibility

User-directed change of method, not a change of the conjecture or C4 obligation. Preserve the baseline at merged PR #214 (90b717a3cf9ff647175bcbc23715f9798c8444a5) and the [C4-A checkpoint](../research/2026-12-13-c4-a-checkpoint.md), including the post-214 conversational candidates and audit limitations. The [C4-B constraint ledger](../research/2026-12-13-c4-b-constraint-ledger.md) separates elementary necessities, paper-level implications, conditional exclusions, and unverified candidates. Work on one fixed hypothetical square-free curve; do not silently combine incompatible quantifiers or existential choices. New active method: seek incompatibility between global chord-space exclusion and the necessary paired winding/return constraints. In complex coordinates the square-free hypothesis makes the unordered-chord map (m,d^4) injective; this is an elementary reformulation, not a contradiction or claim of novelty. C4-A can be resumed from its checkpoint without losing the previous research. C4 and ROOT remain OPEN. Documentation only; no new Lean proof claimed.

## C4-B — Universal gate component (K28–K30)
[Universal gate component](../research/2026-12-13-c4-b-universal-gate-component.md) strengthens K22–K27. Full segment incidence of the same selected-sign gate has mod-two index 1 throughout the interior and 0 throughout the exterior. Excision over nested finite clopen chain partitions of the compact gate closure yields ONE connected component whose nondegenerate chord segments cover the interior. Its endpoint projection is all Γ, since missing an endpoint would allow continuation of its localized odd index across a boundary neighborhood into the exterior. The component either stays uniformly away from the diagonal, or contains gate chords at every length up to twice a fixed positive interior clearance. Diagonal pairs are limits only, not square configurations. A local graph of Lipschitz constant <sqrt(2)−1 excludes diagonal gate collapse there. These are paper-level relative degree and compactness arguments, not Lean-verified. Next target: combine the global component's simultaneous coverage requirements with genuine winding and exit constraints to force an incompatible separation, explicitly accounting for connections via diagonal limits. C4-A preserved; C4 and ROOT remain OPEN.

## C4-B — Weighted gates and exact triple-contact alternatives (K31–K33)
[Weighted gate argument](../research/2026-12-13-c4-b-weighted-gates.md) uses K02, K06 and K22–K27. Equivariant positive weighting of the signed completion residuals preserves the selected sign σ. For any interior point p and prescribed direction u, either a chord through p parallel to u has both completions on the closed selected side, or the compact selected-side incidence family has a connected subset containing two exact triples: the high-u-projection completion is genuine at one, and the low completion is genuine at the other. The normalized clearance ratio spans [0,1] on this continuum, but the two clearances never vanish together under square-freeness. The fourth point at each triple stays a fixed positive distance from Γ for fixed p. Next: use K10/K12/K15 to exclude the directional branch and one triple type, or separate the two triple types into different incidence components. No such exclusion is yet established. Paper-level, not Lean-verified; C4-A preserved; C4 and ROOT OPEN.

## C4-B — Universal weighted component (K34–K36)
[Universal weighted component](../research/2026-12-13-c4-b-universal-weighted-component.md) combines the global phase, localized incidence parity and weighted-gate constraints. All positive equivariant weights preserve the fixed central phase sector |h|≤π/4, bounded by the two disjoint exact triple-contact faces. There is a single compact connected component K* of its unordered closure supporting weighted gate incidence at EVERY interior point for EVERY continuous antisymmetric weight, with endpoint projection all Γ. For each fixed interior point a connected fiber continuum inside K* supports every weight. Its ordered double cover either is connected, forcing every chord direction, or splits into two sheets, forcing both exact triple-contact faces on one consistently ordered connected sheet. Proof uses local mod-two index, clopen partitions and Hausdorff compactness; no single-valued continuous chord selection claimed. Next task: exclude one direction and separate the two triple faces in the SAME interior fiber using the actual paired winding geometry. Conditional diameter and inscribed-disk tests are recorded but not assumed universally. Paper-level; no Lean verification. C4-A preserved; C4 and ROOT OPEN.

## C4-B — Extremal gate restrictions (K37–K39)
[Diameter and extremal gate argument](../research/2026-12-13-c4-b-extremal-gates.md) strengthens K36: connected ordered cover of a universal fiber implies its endpoint projection is the entire Γ. For selected interior sign, this branch is impossible at every interior p sufficiently close to either endpoint of a global diameter: a chord through p incident to the opposite diameter endpoint must approach the diameter, which has a strictly exterior perpendicular completion under square exclusion. No diameter-line visibility assumption is needed. For either sign, near a diameter endpoint B0 every chord through p has an endpoint within sqrt(2D times the support depth of p) of B0. If the universal component K* does not contain (B0,B0), compactness and K36 force a genuine remote parameter subarc of Γ whose chords incident to B0 stay in the central phase sector and span both exact triple faces. Otherwise the central-sector closure permits arbitrarily short chords near B0; this is not excluded for arbitrary rough curves. The same argument works at the opposite diameter endpoint. Next target: obstruct the extremal remote subarc or diagonal alternative, and establish a valid connection to the actual winding geometry (concentration need not occur at diameter endpoints). Paper-level; no Lean verification. C4-A preserved; C4 and ROOT OPEN.

## C4-B — Boundary-wide remote arcs (K40–K42)
[Boundary-wide gate argument](../research/2026-12-13-c4-b-boundary-wide-gates.md) removes the exposed-point restriction of K39. For every P∈Γ with {P,P}∉K*, each weighting has a genuine gate incident to P in the SAME universal component K*: otherwise localized incidence parity would pass unchanged through a small boundary neighborhood. Clopen separation of the two triple faces in the compact remote endpoint fiber would allow an equivariant positive weighting eliminating all its gates. Hence one actual remote parameter subarc with fixed endpoint P stays in K*, spans both exact triple faces, and after trimming has strict selected-side completions throughout its open interior. Its two completion images are synchronized similarity arcs in the selected complementary domain, quarter-turn related about P, with exact boundary access at opposite ends. The closed diagonal membership set D* partitions the boundary into collapse and remote-arc alternatives; on compact subsets of Γ\D* the remote chords have a uniform noncollapse and fourth-clearance bound. Next target: combine these boundary-wide alternatives with actual K10/K12/K15 winding flanks, accounting for D* and possible discontinuous reference-arc choices. No proof yet that winding excludes either alternative. Paper-level, not Lean-verified. C4-A preserved; C4 and ROOT OPEN.

## C4-B — Coherent exact triple banks along a genuine flank (K43–K45)
[Endpoint index and triple continuation](../research/2026-12-13-c4-b-endpoint-triple-continuation.md) localizes the interior/exterior incidence parity jump to an odd scalar weighted-gate index in the remote endpoint parameter at every boundary point away from D*. This uses a topological Jordan crossing and the relative degree boundary/product formulas; independent audit needed. On each sufficiently short compact genuine flank avoiding D*, continue this index and send opposite weights to infinity: two compact connected exact triple sets each project onto the entire same flank, belong to the universal component, and have uniform noncollapse and fourth-point clearance. Their remote endpoint projections are separated when the flank is sufficiently small compared to that clearance. Along flanks shrinking to a noncollapse point, the remote and genuine completion projections either shrink to points or converge to exact similarity-related genuine subarcs. No continuous selection, winding transfer, or incompatibility is yet proved; longer-flank continua need not join, and D* remains uncontrolled. Paper-level, not Lean-verified. C4-A preserved; C4 and ROOT OPEN.

## C4-B — Global triple winding and side-phase obstruction (K46–K49)
[Global triple winding](../research/2026-12-13-c4-b-global-triple-winding.md) simplifies K44: continue the localized ordered scalar endpoint index directly from h=0 to h=±π/4, all zeros remaining in the fixed central sector. This works on any compact parameter subarc avoiding D*, without infinite weights. If D*=∅, uniform truncation and odd scalar index yield approximating loops of odd cylinder degree near a single connected exact triple continuum T in K*. All three genuine vertex projections of T cover Γ and their cyclic order is constant. For exterior selected sign the missing-point image is a compact connected exterior separator enclosing all Γ and Ω at positive clearance, by the odd chord-direction winding and contraction of a genuine endpoint inside closure Ω. For either sign the two side-completion residual maps must have generator degree zero, using ordered side chords along the approximate essential triple loops. Thus a nonzero side degree would force D*≠∅. These are conditional paper-level consequences of K43, not verified Lean results; T need not contain a loop itself. No proof that the exterior separator is impossible, that side degree is nonzero, or that D* is empty. Next use actual winding K10/K12/K15 to test these global restrictions, and retain the collapse branch. C4-A preserved; C4 and ROOT OPEN.

## C4-B — Exact polygon triple area and missing-vertex winding (K50–K52)
[Exact polygon triple area](../research/2026-12-13-c4-b-exact-polygon-triple-area.md) combines K43/K46/K47 with the square area identity. In the global noncollapse branch D*=∅, isolate the exact triple face away from all collision and missing-vertex sign loss. Sufficiently close parametrized Jordan polygons preserve its odd localized scalar index; generic edge directions make the exact triple locus a finite PL graph, which contains a simple essential cycle by regular-neighborhood retraction of the approximating odd-degree loops. All three genuine vertices now lie EXACTLY on the same polygon, each with degree one, so the missing-vertex path has signed area exactly equal to the polygon interior area. For exterior selected sign the missing loop winds once around the interior and a uniform exterior collar, yet its exterior signed winding integral is zero; hence negative winding has a fixed positive mass. For interior sign the missing loop avoids the boundary collar but has the full interior signed area; hence winding in excess of one has a fixed positive mass. Simple missing-vertex sweeps are excluded in either case. No signed-area convergence assumption on the original rough Γ is used. The missing loop can self-intersect, and the excess may concentrate, so neither sign has been eliminated. Next target: exploit the exact triple relations and K10/K12/K15 to bound the adverse winding or force genuine fourth contact, not another isolated sufficient model. Conditional paper-level topology/degree; no Lean verification. Collapse branch retained; C4-A preserved; C4 and ROOT OPEN.

## C4-B — Signed rotation-intersection obstruction (K53–K55)
[Rotation-intersection degree](../research/2026-12-13-c4-b-rotation-intersection-degree.md) converts K52 adverse winding into nonzero opposite degrees in two disjoint chord-cylinder regions separated by the same essential exact triple loop L. At a generic adverse point q, the degree magnitude k=|w(q)−ind(Γ',q)| requires at least k transverse intersections in each bank of Γ' and its quarter-turn rotation about q, with opposite signed counts. The original missing-vertex map has the same nonzero degrees if q persists away from the limiting missing trace M and Γ, so the two-contact pairs transfer at fixed positive scale to the original curve. A fixed finite triangulation bounds all degrees uniformly on compact regions away from M and Γ; thus either a fixed off-trace adverse point survives or the nonzero adverse mass concentrates into every neighborhood of M. These do not force a square: q is off Γ and the other completion may be off Γ too; M need not have zero area. Next task: obstruct these separated signed intersection banks, or bound the concentration near M, using actual paired winding and square exclusion. Conditional paper-level, not Lean verified. Global collapse branch retained; C4-A preserved; C4 and ROOT OPEN.

## C4-B — Three synchronized similarity-intersection pairs (K56–K58)
[Three similarity banks](../research/2026-12-13-c4-b-three-similarity-banks.md) uses ALL three genuine ordered pairs of the same essential exact polygon triple loop. Each pair traces an embedded essential loop and its corresponding missing-vertex map has opposite degrees of magnitude k=|w−I| on the two sides. Thus at the SAME adverse q the three Jordan similarity curves Γ'−q, −J(Γ'−q), (I+J)^(-1)(Γ'−q) have ≥2k transverse intersections per pair; for almost every q the pairwise sets are disjoint (the polygon triple image is a finite union of segments), giving ≥6k distinct candidate vectors. Alternating crossing signs force ≥k cyclic runs per bank along each curve. All six nonzero degrees transfer simultaneously to the original Γ for stable adverse q away from Γ and M, though transverse multiplicity need not transfer. Adverse mass is bounded by half the minimum of the three polygon pairwise intersection counts. A uniform integrable majorant for any one count near M plus |M|=0 would exclude concentration; neither is established. Next task: use genuine winding to bound fragmentation or prove four-contact incompatibility, not assume pairwise intersections imply common contact. Conditional paper-level, not Lean verified. Global collapse branch retained; C4-A preserved; C4 and ROOT OPEN.

## C4-B — Null-boundary multiplicity localization (K59–K61)
[Null-boundary localization](../research/2026-12-13-c4-b-null-boundary-localization.md) removes the need to assume zero area of the limiting missing trace M for a robust-bank extraction. The two completion maps have equal absolute Jacobians on each polygon edge-product cell. Delete grid cells meeting the original genuine-third-contact set, including the diagonal; their discarded degree mass is bounded by integrated multiplicity near the genuine null-area Γ. Remaining cells have fixed noncontact clearance and eventually lie on fixed sides of the essential polygon triple loop after a subsequence. Their degree limits are valid off a fixed null set consisting of Γ and finitely many similarity images of genuine boundary subarcs, since each grid edge fixes one parameter. Thus either robust opposite-degree original contact banks survive (even at q in M, with third candidate off Γ), or positive intersection multiplicity concentrates near Γ or those fixed null similarity images. For all three maps jointly, uniform integrability of the three intersection counts gives a positive-area set of common q with six distinct original contact vectors and nonzero bank degrees, without assuming |M|=0. This still does not imply a square or eliminate uniform integrability itself. Next task: obstruct those robust banks or the necessary null-set concentration by actual winding and square exclusion. Conditional paper-level; no Lean verification. Global collapse branch retained, C4-A preserved; C4 and ROOT OPEN.

## C4-B — Absolute multiplicity obstruction and signed cancellation (K62–K64)
[Absolute multiplicity obstruction](../research/2026-12-13-c4-b-absolute-multiplicity-obstruction.md) changes the priority after K61. By the Asano–Ike rectifiable Jordan theorem a hypothetical square-free Γ has infinite length, so uniform parametrized polygon lengths L_n→∞. Tangent covariance and the exact completion Jacobians give ∫N_12≥L_n²/4 and ∫N_13,∫N_23≥L_n²/√2. The global uniform-integrability premise of K61 is therefore impossible on a hypothetical counterexample. Moreover, near a locally infinite-length point choose two remote arcs with independent chord displacements and partition them so one of the two diagonal completions stays off Γ on each product cell. This yields divergence of absolute multiplicity from fixed positive-length chords at positive distance from Γ, in every neighborhood of one fixed null set of remote similarity images. Absolute concentration is therefore automatic, not a contradiction. The signed integrated degree of each rectangular cell is just ±ΔA·ΔB/2, so positive and negative local contributions can diverge while their signed integral tends to zero. Neither divergence of net absolute degree nor adverse winding on that null set follows. Next target: control the signed bank imbalance after exact triple-loop separation, using genuine winding/cyclic order, rather than bounding full intersection counts. Elementary paper-level estimates and external theorem; no Lean verification. Global collapse branch retained, C4-A preserved; C4 and ROOT OPEN.

## C4-B — Signed strip/rectangle cancellation and cut-cell defect (K65–K67)
[Signed cancellation identities](../research/2026-12-13-c4-b-signed-strip-rectangle-cancellation.md) give an exact full-strip degree formula as the difference of two translated Jordan-domain indicators. The signed strip degree is bounded pointwise by one and tends to zero in L¹ on shrinking strips, uniformly in late polygon approximations, despite divergent unsigned multiplicity. Cutting a strip along the exact triple loop yields paired opposite partial degrees up to this vanishing error. For a parameter rectangle the degree is exactly the parallelogram winding plus two translation differences of the genuine endpoint arcs closed by their chords. Uniform integrability of these finitely many arc winding functions would permit L¹ transfer of signed good-cell degrees, without impossible absolute-count bounds; it does not control cut cells. A shrinking injective spiral arc against a straight remote segment exhibits nonvanishing rectangle L¹ degree even when its integrated signed degree tends to zero, by separated translates of the genuine winding mass. This is an elementary model obstruction, not a square-free Jordan example. Next target: bound the signed defect of the cells cut by the exact triple loop, or show persistent separation of opposite translated winding contributions forces fourth contact, using C4-A. Neither global noncollapse nor diagonal collapse is eliminated. Paper-level, not Lean verified; C4 and ROOT OPEN. C4-A preserved.

## C4-B — Exact triple sweeps, normalized separator and common-annulus transport (K68–K71)
[Triple sweeps and signed transport](../research/2026-12-13-c4-b-triple-segment-sweeps.md) strengthens the stable adverse branch of K55. All three missing-to-genuine segment sweeps of the SAME exact polygon triple loop have relative degree w−I. A stable adverse q off Γ and M therefore yields three original exact triples with q in their respective open segments, separated in labeled vertex distance by at least dist(q,M)/√2. These statements hold on a common open disk. More strongly, in normalized square coordinates z=(q−D)/(A−D), the polygon loop has winding w−1 at the missing corner 0 and I−1 at each genuine corner 1,i,1+i. Its compact original limit separates 0 from every genuine corner and infinity, hence meets every relative direction. The common annulus between the two disjoint essential side-pair loops AC and CB also has identical signed Jacobians for its two completion maps, with opposite degrees. This yields an exact signed transport identity and requires positive Jacobian mass on configurations whose completions straddle the same adverse set. Neither separator nor transport has yet been ruled out; the adverse point is off Γ, the concentrating branch near M persists, and global collapse remains open. Conditional paper-level, not Lean verified; C4 and ROOT OPEN. C4-A preserved.

## C4-B — Cyclic crossing audit and antipodal triple exclusion (K72–K74)
[Cyclic crossing audit](../research/2026-12-13-c4-b-cyclic-crossing-audit.md) distinguishes canonical third-vertex-inside crossing counts from the chosen triple-loop bank degrees. For the three positively oriented similarity boundaries the canonical signed counts satisfy K12=K23=−K13 by periodic indicator-product jumps. A smooth radial family r=exp(a cos(kθ)), k≡1 mod 8 and a sufficiently large fixed, has K12=k, no common intersection at the prescribed center q, and a uniform noncollapse scale; these properties persist locally in q. This rules out a signed-count bound based only on Jordan simplicity, same-curve similarities, fixed scale and pointwise absence of triple intersection. It is NOT a square-free model and does not realize the selected banks. The actual global square exclusion gives a separate quantitative incompatibility for exact triples (D,v),(D',v'): |D−D'|+|v+v'|≥μΓ(√2r) when |v|≥r, since the antipodal pair would form a genuine square. Thus any connected exact-triple cluster small in missing position and side-radius width has side directions in an open semicircle. Next task: exploit this global exclusion in the normalized separator K70 or control the allowed local clusters; relative directions alone do not force antipodal vectors at the same position and radius. Concentration and diagonal-collapse branches remain open. Paper-level, not Lean verified; C4 and ROOT OPEN. C4-A preserved.

## C4-B — Equal-radius rotation matching and acute-anchor exclusions (K75–K78)
[Rotation matching](../research/2026-12-13-c4-b-equal-radius-rotation.md) proves that an essential plane loop intersects every rotation of itself: disjoint rotated simple essential cycles would have to be nested despite equal enclosed area. Thus any nonzero-degree direction loop can match an arbitrary single scalar at any prescribed angular separation; compact limits retain matching. Applied to the actual essential exact-triple family, this forces equal-radius antipodal pairs, hence diam D(T)≥μΓ(√2r), independent of radius variation. Applied to the stable adverse normalized direction, it gives equal-radius relative-antipodal pairs with |D−D'|≥μΓ(√2r)d/(d+R), where d=dist(q,M)>0 and R=max|v|. Acute genuine anchors give stronger quarter-turn exclusions via the missing-vertex clearance, restricting connected small-anchor/small-radius clusters to an arc shorter than π/2. An abstract loop v=e^(it), D=ρe^(3it) satisfies the normalized adverse winding pattern and positive pair exclusion, but not common genuine boundary or common signed area: this shows matching alone cannot finish the proof. Next target: use exact common-boundary degree/area and the genuine winding/essential bank cut to force a forbidden matched pair or localized essentiality. Stable adverse, concentrating adverse and diagonal-collapse branches remain open. Paper-level, not Lean verified; C4 and ROOT OPEN. C4-A preserved.

## C4-B — Local missing-position action and genuine winding transfer (K79–K82)
[Local missing action](../research/2026-12-13-c4-b-local-missing-action.md) uses the common genuine Jordan boundary rather than matching radii. If all missing points lie within δ<(3−2√2)dist(p,Γ) of p off Γ, the two acute genuine contacts omit a farthest boundary point from p and the right-angle contact omits a nearest boundary point, uniformly away from those cuts. All three boundary parameters have real lifts; so does the side direction, with bounded angle oscillation independent of radius variation. On exact polygon triple paths in such a cluster, the missing area one-form is the differential of a single-valued potential given by the two acute boundary action primitives minus the right-angle primitive. Closed localized configuration paths have zero missing signed area; closed missing excursions between different configurations have action equal to their fiber potential difference. Closing each vertex path by a chord shows that any nonzero net missing excursion area is the signed sum of three genuine subarc areas. If localized excursions on the approximations have fixed positive net area and coalescing endpoint side vectors at the same missing point, a shrinking genuine polygon subarc must carry nonvanishing winding mass. No transfer of that mass to the original rough Γ, nor existence of these excursions from K52, is claimed. Next target: derive a localized net-area excursion or bound action separation on missing fibers; a cycle decomposition may splice distinct configurations and does not establish the needed continuation. Stable adverse, concentrating adverse and diagonal-collapse branches remain open. Paper-level, not Lean verified; C4 and ROOT OPEN. C4-A preserved.

## C4-B — Missing-fiber action defect and face quantization (K83–K86)
[Missing-fiber action defect](../research/2026-12-13-c4-b-fiber-action-defect.md) replaces the unproved contiguous-excursion extraction of K82 by a global action potential modulo the polygon interior area S_n. On a finite graph of the missing trace, every closed edge walk has signed area congruent modulo S_n to the sum of action jumps at explicitly recorded switches between triples with identical missing vertex. Each bounded face pays at least dist(area,S_n Z) in total action mismatch. In the interior-sign branch, the missing trace excludes a fixed positive-area interior collar, so the K52 adverse winding forces a uniform positive weighted sum of fiber-action mismatches, even in the concentrating case. Constancy of the potential modulo S_n on relevant missing fibers would contradict this branch; it is not established. Exterior sign instead allows quantized large faces or defects, and if all fibers have constant action the number of bounded faces is uniformly bounded. Any individual action jump is bounded by the three genuine chord-closed subarc actions without requiring an actual connecting excursion. For coalescing side vectors these subarcs shrink, but an unbounded weighted number of small jumps or separated switches can still sustain the defect. Next target: prove fiber-action compatibility or a sufficiently small weighted defect using global square exclusion and genuine cyclic order. No proof of either sign or diagonal-collapse branch. Paper-level, not Lean verified; C4 and ROOT OPEN. C4-A preserved.

## C4-B — Winding-layer cancellation and unweighted action defects (K87–K90)
[Winding-layer action](../research/2026-12-13-c4-b-winding-layer-action.md) improves K84 by summing signed face congruences BEFORE taking absolute values. At each transverse double crossing the four sector indices are m,m+1,m+2,m+1 and action jumps alternate, yielding the discrete second difference g(m)+g(m+2)−2g(m+1) as the coefficient for any integer face weight g with g(0)=0. For superlevel areas |{w≥k}| each crossing contributes only at two adjacent thresholds. The protected interior collar and K52 therefore imply an UNWEIGHTED sum of same-missing-fiber action distances ≥c c0/(2 S_max), even in the concentrating branch. For nongeneric polygon traces a fixed-n generic perturbation and limit yields a finite multiset of exact original polygon-fiber switches, without assuming perturbations are exact triples. The count may diverge with n. Negative exterior layers obey the same cancellation but need a small-area bound for the corresponding estimate. An explicit six-contact Jordan hexagon has equal missing point, no square among its six specified vertices, and action mismatch S/2; local area-preserving detours vary the mismatch without changing contact data or cyclic order. This is NOT a square-free curve; it rules out deducing fiber-action compatibility solely from local contact algebra and cyclic order. Next target: use global square exclusion and genuine winding to control the unweighted sum or force a square from its positive lower bound. Exterior large layers and diagonal collapse remain open. Paper-level, not Lean verified; C4 and ROOT OPEN. C4-A preserved.

## C4-B — Joint winding-layer quantization and exterior area envelope (K91–K93)
[Exterior layer envelope](../research/2026-12-13-c4-b-exterior-layer-envelope.md) extends K87 to all positive and negative winding layers simultaneously: the total error from integer multiples of the polygon area S is at most twice the unweighted switch defect J. For exterior sign, J→0 forces negative support area at least S in the limit despite arbitrary multiplicity, and positive support area at least 2S because it contains Ω plus a fixed exterior collar. Hence the limiting convex hull of the missing trace must have area ≥3 area Ω. A strict uniform hull gap H_n≤3S_n−δ gives J≥min(c,δ/2,δ c/(4 S_max))>0. The exact square identity also bounds the missing trace inside the intersection of disks B(p,sqrt(2 R(p)^2−m(p)^2)), where R,m are the farthest/nearest genuine distances to p. An envelope area below 3 area Ω suffices for the exterior defect bound; not proved universally. In the concentrating exterior branch, |M|<area Ω is another sufficient condition for positive defect, not a known property. These are conditional obstructions to vanishing action defect, NOT elimination of the exterior sign. Next target remains forcing action compatibility or a square from positive defect using full global square exclusion and genuine winding; diagonal collapse remains open. Paper-level, not Lean verified; C4 and ROOT OPEN. C4-A preserved.

## C4-B — Paired winding from action defects; approximation audit (K94–K96)
[Paired switch winding](../research/2026-12-13-c4-b-paired-switch-winding.md) shows that a shrinking genuine polygon subarc with net chord-closed action ≥a forces an adjacent shrinking genuine polygon subarc with opposite forward winding and common integrated winding mass ≥a/3. The Jordan index identity and a uniform argument bound on the remote complement give this pairing after a diagonal subsequence; orienting both away from their shared endpoint gives the same sign as C4-A. A large coalescing missing-fiber action jump ≥a0 therefore forces common paired polygon winding ≥a0/9. This applies conditionally if the unweighted switch count is bounded and all mismatches coalesce in the positive-defect branches. An explicit double-spiral replacement of a shrinking straight boundary segment, with m≈r^(-2), demonstrates that uniform parametrized Jordan polygon convergence and convergence of enclosed areas can create such paired net action and winding even when the original straight arc has none. This is NOT a square-free or exact-triple-loop counterexample. Thus the bridge to C4-A's ORIGINAL conformal boundary winding needs controlled approximation or direct original-curve transfer; ordinary compactness does not suffice. No proof of such control, bounded switch count, or exclusion of separated switches. Stable adverse, concentrating adverse and diagonal-collapse branches remain open. Paper-level, not Lean verified; C4 and ROOT OPEN. C4-A preserved.

## C4-C — Unified feasibility-space coordination
[Unified feasibility space](../research/2026-12-13-c4-c-unified-feasibility-space.md) preserves C4-A and all K01–K96 entries of C4-B while organizing the same open C4 obligation into compact profile classes. Normalize diameter endpoints at parameters 0 and 1/2. Fix arbitrary upper continuity, lower inverse-continuity and nonzero completion-clearance profiles. The dyadic finite semialgebraic outer sets form a restriction hierarchy, and nonemptiness at every resolution is equivalent to an actual square-free Jordan curve for those FIXED profiles. Thus empty fixed-profile classes admit finite emptiness certificates; quantifying over all profiles remains the essential universal obstacle. A four-point inequality excludes an explicit open region of (a2,b2,c2) values, with an exact rational example checked in Python. K22–K23 also gives a finite topological rejection test: two opposite sign-avoiding endpoint exchange paths certified on the chord grid using the interpolation error a_n are incompatible. The graph test is specified, not yet implemented/run; no claim every candidate has both paths. Conditional constraints remain branch guarded; models and failed shortcuts are not treated as necessary properties. Next priority: derive opposite certified exchanges or a metric infeasibility using actual C4-A winding on the same curve, without fixing universal profile rates. This is paper-level coordination and a partial finite rejection certificate, not a solver proof for all profiles or Lean verification. C4 and ROOT OPEN.

## C4-C — Implemented exact exchange certificates and strict finite strengthening
[Exchange implementation and refinement theorem](../research/2026-12-13-c4-c-exchange-implementation.md) records a Python integer/rational graph search and independent witness checker in research/c4c, with four local regression tests passing. The 7a/4 margin certifies an entire grid edge from either endpoint. Rounded ellipse and three-lobed examples produced both incompatible exchange paths, while the circle remained inconclusive. The normalized 128-point ellipse array passes the core finite metric constraints for explicit rational a,b,c (min completion squared clearance exact and positive, no square among sample vertices), but the phase certificate rejects any square-free extension with the specified modulus. Thus combining global topology with finite metric constraints strictly strengthens individual-array rejection. Every fixed strictly protected continuous exchange path is detected at all sufficiently fine grids with valid vanishing upper modulus; conversely every certificate lifts to the true grid path. The circle proves exchange-only completeness is false, since every endpoint exchange passes a diameter square. Next target: actual paired winding must force opposite protected exchanges OR a phase barrier yielding nondegenerate square geometry or a winding contradiction. No general profile exhaustion, no new Lean verification or CI result. C4-A/B preserved; C4 and ROOT OPEN.

## C4-C — Competing phase barriers and alternating collapse
[Barrier alternation](../research/2026-12-13-c4-c-barrier-alternation.md) handles the residual NEITHER-exchange branch without essential triple-loop or regularity assumptions. The two closed same-side completion barriers in the unordered chord Möbius band are disjoint away from the diagonal under square-freeness. If a barrier blocks every odd loop, every neighborhood contains a proper PL relative mod-two cycle with odd crossing parity against every odd loop, constructed by equivariant PL approximation of a sign function on the ordered annulus cover. If neither protected exchange exists, both barriers must meet the diagonal in their closures. Their diagonal traces must either intersect at a genuine point (both collapse signs near it) or contain four distinct cyclically alternating points. Otherwise close one relative cycle using a boundary interval missing the other barrier; it gives a disjoint odd loop, contradiction. This is a new necessary condition in the neither-exchange branch, not a proof that neither or exactly one exchange is impossible. A direct graph estimate also excludes both collapse types from any local rotated Lipschitz graph of slope k<1, improving the earlier small-slope criterion; at k=1 a completion contact requires an exact 45-degree linear tent or inverted tent. Next: force incompatible placement of the actual collapse signs using genuine paired winding, or extract fourth contact from common/alternating collapse. Exactly-one-exchange remains a separate branch with fixed global sign. Paper-level, no new Lean verification. C4-A/B preserved, C4 and ROOT OPEN.

## C4-C — Whole phase spectrum and formalization audit
[Phase spectrum](../research/2026-12-13-c4-c-phase-spectrum.md) strengthens the neither-exchange branch: each unordered absolute phase level λ∈[0,3π/4] blocks every odd loop, so its diagonal trace is nonempty and every pair of distinct level traces intersects or alternates cyclically. At λ=π/4 and 3π/4 these are exact triple contacts with selected and opposite fourth signs respectively. If the extreme traces share a boundary point, all intervening exact levels collapse at that same point by connectedness of the small chord triangle. No comparable-scale choice follows; exactly-one-exchange remains open. [Formalization audit](c4-constraint-formalization-audit.md) lists outstanding bridges across K01–K96 and C4-C. New SquarePeg/ConstraintSpace.lean (imported in the default build) includes the scalar IVT, action and radius identities, completion Jacobians, algebraic defect bounds, numerical profile example, checker margin and local graph estimate, without new axioms or sorry. The initial Lean run reported a multiplication-order type mismatch, corrected in the subsequent code; exact-head verification must be checked separately. Global lift, barrier topology, approximation, incidence/degree, and genuine winding remain unformalized in full. Next: exploit exact opposite-sign triple collapse on the same original boundary with scale-sensitive continuation. C4-A/B preserved; C4 and ROOT OPEN.

## C4-C — Spanning phase barriers and common exact scales
[Common-scale barriers](../research/2026-12-13-c4-c-common-scale-barriers.md) strengthens the neither-exchange branch. Two distinct disjoint level barriers off the diagonal imply that each has a compact connected lift in the ordered annulus closure meeting both diagonal boundary circles. Use the PL relative cycle approximation: an odd-intersection arc lifts between opposite boundaries, while an odd circle must hit the other barrier at points tending to the diagonal; its connected invariant lift reaches both sides in the Hausdorff limit. Consequently, with b=min_s |γ(s+1/2)−γ(s)|>0, EVERY phase λ∈[0,3π/4] occurs at EVERY prescribed genuine chord length in (0,b], and separately at every parameter displacement in (0,1). Thus selected/opposite exact triples have exactly matched side lengths on the original curve, without approximation or profile-rate assumptions. The fixed-scale clearance μ implies their unordered matched endpoints differ by at least μ in maximum endpoint distance, by the squared completion displacement identity and opposite one-coordinate residuals. Added two supporting Lean lemmas for this separation; full PL/Hausdorff topology still paper-level. Next: force location compatibility at a common scale from genuine winding or continuum geometry; do not infer common centers or a rate for μ. Exactly-one-exchange remains open. C4-A/B preserved; C4 and ROOT OPEN.

## C4-C — One connected exact-length family with full signed phase spectrum
[Connected length fiber](../research/2026-12-13-c4-c-connected-length-fiber.md) combines the previous spanning-phase lemma with a transverse essential length-level loop. In the neither-exchange branch, for every 0<ell<b=min_s L(s,1/2), opposite signed extreme phase continua span a compact ordered slab (use |h|=3π/4 and its swapped copy). A PL approximation of L−ell on a lower half annulus has a simple essential zero circle separating its two boundaries, since their signs are opposite. Each circle meets both actual signed phase continua. Hausdorff limits produce ONE compact connected exact-length family K_ell, whose two endpoint projections cover Γ and whose h-image contains [−3π/4,3π/4], including all four signed exact triple types. The b endpoint follows by a length limit. Cutting the approximating circle between the two phase extremes yields two limiting transition subcontinua (not necessarily disjoint or path-connected). Uniform inverse continuity makes the entire K_ell converge to the lower diagonal boundary as ell→0, and surjectivity brings its chords into every prescribed genuine winding flank at sufficiently small ell. Phase values at those flank locations remain uncontrolled. Added Lean connected-set IVT lemmas, using Mathlib v4.20.0; full annulus separation and Hausdorff extraction not formalized. Next: derive a local phase constraint from K10/K12/K15 on the restricted same-length family or force protected fourth contact. No common center or rate for clearance inferred, exactly-one-exchange still separate. C4 and ROOT OPEN; C4-A/B preserved.

## C4-C — Local exact-length families carry genuine paired winding
[Local length winding](../research/2026-12-13-c4-c-local-length-winding.md) trims the parameter-space approximating essential circles over finitely many prescribed actual flank intervals and takes simultaneous Hausdorff limits. At sufficiently small common fixed length ell, the restricted connected families cover the genuine flanks and keep their second endpoints in prescribed larger intervals. All four vertex maps, evaluated on the ORIGINAL gamma, have the same chord-closed winding as the genuine flank at centers whose distance to its trace exceeds ell, along the approximating parameter paths. On the exact limiting compact images with marked straight closures this gives separation, not a parametrized index. For K10 paired mass c, discard the 2ell neighborhoods of the two null closed traces by monotone convergence, then choose one complementary side carrying common mass >=c/4. All eight vertex paths retain this mass at the same length and centers. If a compact completion image lies wholly in the opposite complementary domain, a rectifiable connector closing its approximating paths within that domain (and local for exterior) costs at least c/(4R)-3R by the index kernel bound. This is conditional on such a same-side image and does not provide short connectors. Existing short conformal end crosscuts join different flanks at corresponding ends, not the two ends of one flank; their winding cancels. Need force a short closing connector, phase restriction, or exact fourth contact using genuine cap geometry, not mere Euclidean closeness. Added two scalar Lean lemmas; topology and kernel estimates still paper-level. Earlier Lean builds 49196879517 and 49197693495 completed successfully including axiom audit and declaration replay; exact new head remains to be checked. C4-A/B preserved; C4 and ROOT OPEN.

## C4-C — Nested cap depth and alternating exact contacts
[Cap-depth contacts](../research/2026-12-13-c4-c-cap-depth-contacts.md) uses the original PR214 nested caps, not short intrinsic connectors. For nested disks with disjoint genuine boundary arcs off the common seam disk, any completion depth change outside the seam requires genuine contact. Along an actual continuous genuine chord path with positive length cutoff ell0 and completion segment CD avoiding the seam, suppose C traverses N nested caps. Either |d(C)−d(D)|>m somewhere, so CD contains at least m+1 distinct genuine cap contacts, or a chronological C/D alternating exact triple chain has at least 2 floor((N−1)/(2m+2)) label changes. Distinct contact labels (irrespective of fourth sign) are separated by sqrt(2)*mu_Gamma(ell0/sqrt(2)) in ordered endpoint product distance. Thus the chain supplies a corresponding p-variation lower bound, and cannot occur inside a region of smaller product diameter. No claim of a variation upper bound or that many collinear contacts alone force a square. Need actual traversal extraction and an independently certified incompatible bound for one alternative; global fixed-length surjectivity does not guarantee such a completion traversal outside seams. Two scalar Lean lemmas added; full cap topology and extraction paper-level. Previous local-connector build 49200198680 passed compilation and axiom audit; declaration replay was in progress at check. Latest exact-head verification remains pending. C4-A/B preserved; C4 and ROOT OPEN.

## C4-C — Actual anchored cap sweeps and quantitative seam escape
[Anchored cap sweep](../research/2026-12-13-c4-c-anchored-cap-sweep.md) constructs a continuous genuine chord path with fixed trapped anchor P and positive length cutoff, starting with both completions inside all nested disks and ending with the entire completion segment outside all disks. It uses a genuine remote point and last exit from a small chord-length circle, not a continuous selection from the fixed-length fiber. The remaining seam obstruction is exact: with seam disk B(q,δ) and r=|P−q|, endpoint seam hits force the moving genuine endpoint into disks of radius sqrt(2)δ centered at q±J(P−q). A segment seam hit forces ||B−q|−r|≤2δ. Both endpoint seam escapes imply max(sqrt(2)δ,dist(2q−P,Γ))≥μ_Γ(sqrt(2)r), by the centered approximate square with genuine P. If the antipode and seam errors are below this clearance, at least one completion avoids the seam and makes N genuine cap contacts with fixed anchor; no fourth contact follows automatically. On any radial subpath avoiding the seam annulus the previous cap-depth theorem applies to an actually traversed substack. This supplies the missing sweep in the nested-cap branch but does not universally eliminate seam escape, dense contacts, or alternating contacts. Added three algebraic Lean lemmas; global topology and extraction remain paper-level. Prior cap-depth Lean build 49201145527 passed compilation; axiom audit and replay not yet confirmed at check. New head verification pending. C4-A/B preserved; C4 and ROOT OPEN.

## C4-C — Two-route seam exclusion and square-edge bypass
[Two-route seam exclusion](../research/2026-12-13-c4-c-two-route-seam-exclusion.md) uses both complementary original parameter arcs from a genuine trapped P to remote B_*, with common positive cutoff. For each completion the inflated seam of radius sqrt(2)δ has moving-endpoint preimage disk radius 2δ about the quarter-rotated anchor target. If both routes hit one target disk, there are actual opposite-arc genuine returns separated from both anchors by at least d0−2δ (d0 is the minimum target-to-anchor distance), and at physical distance at most 4δ from each other. Thus a_j<d0−2δ and 4δ<b_j exclude double visits using the fixed profile, independently of antipodal fourth contact. Under these inequalities at least one sweep per label avoids the enlarged seam and traverses all N caps: >=2N distinct anchored exact triples under square-freeness. Either one route avoids both labels or the labels split. When both avoid the enlarged seam and |P−q|>3δ, at every configuration at least one square-edge route C-P-D or C-B-D avoids the original seam, even when CD meets it (small squares use P; otherwise opposite sides cannot both meet the seam, nor adjacent sides sharing C/D). Cap-depth dichotomy now applies with dense contacts along two adjacent sides. Anchored chronological label changes consume parameter increments >2^-j if a_j<sqrt(2)μ, giving fewer than 2^j changes without assuming finite variation. Still need compatible inverse-profile inequalities and a dense-contact exclusion or contradiction to the actual returns; no universal rate or fourth contact. Prior anchored Lean run 49201533183 failed on absolute-value multiplication syntax, corrected; four elementary supporting inequalities added, latest build not yet confirmed. Full topology paper-level. C4-A/B preserved; C4 and ROOT OPEN.

## C4-C — Turn-label exclusion of double seam escape
[Turn-label seam exclusion](../research/2026-12-13-c4-c-turn-label-seam-exclusion.md) provides a second seam test independent of inverse-continuity rates. If the two FULL anchored parameter arcs from P to B_* both meet a target disk avoiding the anchors, a straight segment in that disk contains a genuine crosscut joining the arcs (first hit of one, last preceding hit of the other). Its union with the genuine P-side boundary arc is a Jordan loop. For q outside the target disk and Γ, common-initial angular lifts define integer visit labels relative to a single argument branch on the disk; the Jordan index equals the difference of the two selected labels and has magnitude at most one. Hence if all cross-route visit-label differences have magnitude >=2, at least one full route misses the target, forcing a genuine cap traversal. The selected visits need not lie after the last-exit trimming, so use full-arc label sets unless omitted visits are separately excluded. Both enlarged seam target disks satisfy the geometric disjointness hypotheses under the existing r>3δ and remote-anchor conditions. If both targets double-visit, the extracted disjoint crosscuts have consistent endpoint order on both routes when in the same complementary domain; opposite order forces opposite sides. This is a precise original-winding constraint, not an inferred gap from high net winding or a restriction on all raw pairs. Need exclude compatible low-turn returns or prove the selected P-side arc retains high chord-closed winding. Two supporting integer/real Lean lemmas added. Previous radial proof failed on an unavailable Mathlib identifier; repaired by strict multiplication and contradiction. Latest build unconfirmed. C4-A/B preserved; C4 and ROOT OPEN.

## Global synthesis — anchored collar deformation (C4-G, independent attack on ROOT)
[Global collar deformation](../research/2026-12-13-c4-global-collar-deformation.md) uses K05 and K06, with Feller–Golla Theorem 1.2 and planar arc extension/group topology from Yagasaki. For any small cutoff χ of half-length (1 near zero, 0 outside the unique short forward ordering), deform the entire square-free chord embedding to Fχ=(m−χ(|d|)d,d⁴). Paper-level claim/proof: if injective, Fχ is locally flat off the diagonal via local ambient translation in m at fixed fourth-root branch. Its anchored inner collar is a loop of planar arc embeddings over Γ. Periodic planar straightening, corrected by the degree-four rotation to remove the monodromy in the ambient homeomorphism group, extends over the base plane. The straightened collar is (γ(s),e^(8πis)t); cutting produces a properly locally-flat Möbius band in D³×S¹ bounding forbidden K_(1,4). Thus under square-freeness every cutoff must have an actual collision. With λ=χ(r)>0 and ζ∈{−1,i,−i}, genuine endpoints are X−(1−λ)d,X+(1+λ)d,X−(1−λ)ζd,X+(1+λ)ζd. Strict λ<1 gives perpendicular-diagonal isosceles trapezoid or oppositely directed collinear equal-chord overlap; λ=1 gives anchored right-isosceles or straight triple. Either such forward anchored triples occur arbitrarily small, or for every sufficiently small prescribed half-length r one has an exact nondegenerate trapezoid/collinear overlap by squeezing the χ transition and compactness. For perpendicular witnesses K06 gives λ≥μΓ(sqrt(2)r)/(sqrt(2)r). No inference that square-freeness excludes these other geometries. C4-A genuine paired winding and C4-C local length fibers/turn labels preserved, but their compatibility with the forced collision branches has not been proved. Next direct objective: exclude all collar collision branches on one actual Γ, or construct a collision-free anchored deformation despite them. Independent topological audit of the planar stabilizer/degree-normalized extension is needed. Five algebraic Lean lemmas added; exact new build not yet confirmed. Previous turn-label build 49202589404 passed compilation and axiom audit, replay in progress at check. ROOT/C4 OPEN. Do not mark the full collar theorem or conjecture Lean-verified.

## C4-G — Complex coefficient barriers and actual witness winding
[Complex coefficient separation](../research/2026-12-13-c4-complex-coefficient-separation.md) completes the interrupted complex-valued cutoff proof and adds orientation-resolved deformation paths. Conditional on the audited status of the preceding global anchored-collar argument, either same-endpoint anchored degeneracies for a sign e=±1 occur arbitrarily small or the compact forbidden coefficient set K_r separates 0 from e at every sufficiently small fixed half-length r. Its perpendicular part has |κ|≥μΓ(sqrt(2)r)/(sqrt(2)r), and its parallel part has |κ|≥b_j/(2r) if a_j<2r by the unique short forward ordering. A connected separating subset is obtained via PL separator loops and Hausdorff compactness. Cutoffs depending continuously on fourth-power direction ω show no continuous family of avoiding paths e→0 through C\K_{r,ω} can exist in this branch. If endpoints were in the same simply connected complementary component at every direction, finite local paths and homotopies would patch, a contradiction. Pointwise path existence alone does not suffice (rotating singleton example). [Witness winding rigidity](../research/2026-12-13-c4-coefficient-witness-winding.md) gives exact endpoint factors (κ−1),(κ+1),(κ−cζ),(κ+cζ) times d−d', cζ=0 or ±i. On the entire protected actual witness relation, the normalized quotient of any two such factors has a continuous real argument lift by homotopy of ordered Jordan chord directions to their endpoint parameters. If K_r^parallel separates 0,e with ±1 excluded, this lift cannot descend: a separating compact planar set admits no lift of the ratio (κ−0)/(κ−e), proved by approximation loops. Thus there is an exact same-scale same-coefficient pair of parallel witnesses with lifted angles differing by nonzero 2π integer; some fiber is disconnected. Perpendicular analog compares ±1,±i, not 0. Mixed separators and arbitrarily small anchored degeneracies remain open. Do not assume continuous lift of a separator to chord witnesses. Seven supporting Lean algebra lemmas added; full planar topology, argument lifts and prior collar theorem not formally verified. C4-A/B/C preserved; C4 and ROOT OPEN.

## C4-G — Four-root collision repulsion and actual local winding
[Four-root repulsion](../research/2026-12-14-c4-four-root-repulsion.md) uses the exact four root directions d,i d,−d,−i d at fixed positive scale and common coefficient. Four pushed midpoints in one collision class would give a genuine square from either all first or all second endpoints; at least one radius is >=r since max(|1−κ|,|1+κ|)≥1. Thus every collision class has multiplicity at most three. More generally the enclosing radius of four root representatives' pushed midpoints is >=μΓ(sqrt(2)r); two complementary root-pair collision centers have separation >=2μ. Approximate directions/coefficients give a finite radius-plus-error clearance test. This does not infer that disconnected witness fibers supply complementary roots or proximity. Bounded-coefficient parallel witnesses at sufficiently small scale localize all four parameters in one short interval. Choose the earlier starting anchor; the genuine later short arc's angular increment about it gives a canonical real lift of κ/(κ−1). Off [0,1], lift disagreement equals a genuine chord-closed integer winding discrepancy; on (0,1) retain the collinear seam case. A compact LOCAL separating subset forces such disagreement but global separation need not localize. Overlapping parameter intervals admit reciprocal cross-pair transfer κ→1/κ at scale |κ|r with same pushed center; disjoint intervals do not. Parallel κ=±i would itself be a square. Next: force a complementary-root cluster or use genuine winding to exclude the local/disjoint/reciprocal returns. No rate for μ, no continuous witness selection, and no proof of the global collar obstruction's unverified topology. Prior exact head d3ed49d9f5e8b9676090a193447d00f62741fe50 passed Lean, Python and website checks. Five new elementary Lean lemmas added; verify the new exact head separately. C4-A/B/C/G preserved; C4 and ROOT OPEN.

## C4-G — Midpoint-fiber topology and forced local-lift disagreement
[Midpoint-fiber topology](../research/2026-12-14-c4-midpoint-fiber-topology.md) is independent of the unverified global collar straightening and analytic winding extraction. Under square-freeness the antipodal direction fiber D_m is a proper compact subset of Γ−m (central symmetry would force a square). All positive-cutoff components are intervals or points exchanged freely by negation; a finite clopen selector makes the fourth-power fiber homeomorphic to a compact subset of an interval, hence nonseparating. At a diagonal midpoint no free selector is asserted, but every connected component of the full quotient D_m/(±1) is contractible. The midpoint map p of the Möbius band covers the closed Jordan disk because an omitted interior point would give a circle map of odd boundary degree. Over that disk, connected fibers everywhere would give zero H¹ of the preimage by Vietoris–Begle, contradicting the nonzero restriction of the Möbius core class to its boundary. Equivalently each full fiber admits a real lift of the core map by clopen partition of component neighborhoods, giving local lifts over the base disk; fiber-constant transition integers would descend and patch over the contractible disk, impossible. Thus every such atlas has an exact same-midpoint pair of chords in distinct components with a nonzero 2π transition-lift discrepancy. At most one is collapsed; an interior midpoint gives positive scale throughout the fiber, but the forced midpoint may be on Γ. This is not yet the same-coefficient collision relation and does not imply equal lengths or complementary directions. The new obligation is to force an equal-radius quarter-turn match from component changes; disconnectedness alone is also possible on nonsymmetric curves with squares. Three elementary Lean lemmas added, full topology remains paper-level. Prior four-root build 49263903894 passed compilation and axiom audit, replay was still in progress; new exact head unconfirmed. C4-A/B/C/G preserved; C4 and ROOT OPEN.

## C4-G — Three odd midpoint branches or protected active boundary escape
[Midpoint degree branches](../research/2026-12-14-c4-midpoint-degree-branches.md) refines mere disconnectedness independently of the unverified collar theorem. The mod-two midpoint degree is 1 on Ω and 0 outside Γ by the boundary winding and relative fundamental class. Local degree on clopen pieces of each protected fiber is additive and stable under small target displacement. At each interior midpoint either there are three disjoint clopen degree-one groups (at least three connected components, not necessarily one component per group), or the odd clopen sets define a unique active component by the compact quasicomponent theorem. In the latter case everywhere on Ω, active components are upper semicontinuous by isolating neighborhoods and local stability. If they all collapse towards Δ at the boundary, their union with Δ is compact and maps onto the closed Jordan disk with contractible fibers, contradicting the restriction of the Möbius core H¹ class by Vietoris–Begle. Thus some positive-length active chord tends to a genuine boundary midpoint P. If its limiting component contains the collapsed chord at P, there is an actual nontrivial centrally symmetric subarc through P. Otherwise a clopen remote fiber piece disjoint from Δ has odd local degree stable across P, forcing two disjoint odd groups at nearby exterior midpoints (total degree zero). This does not supply equal length or perpendicular direction; new target is to combine the odd interior or protected boundary alternatives with K05/K06 and genuine winding. Two parity lemmas added to Lean; full degree and topology remain paper-level. Previous midpoint Lean compilation passed, axiom audit was in progress at check. C4-A/B/C/G preserved; C4 and ROOT OPEN.

## C4-G — Remote boundary monodromy and macroscopic endpoint coverage
[Remote boundary monodromy](../research/2026-12-14-c4-remote-boundary-monodromy.md) strictly strengthens the preceding midpoint degree dichotomy, independently of the unverified collar theorem. If no interior fiber has three odd clopen groups, let B_P be the diagonal-containing component at boundary P. Its graph is closed by Hausdorff limits of continua containing the marked collapsed chord. If all active boundary escapes lay in B_P, adjoining all B_P to the interior active graph would give a compact contractible-fiber surjection onto the closed Jordan disk, contradicting the core H¹ boundary restriction. Thus a genuinely remote odd branch exists. Its locus R on Γ is nonempty relatively open, excluding both diameter endpoints, and has a unique active remote component C_P (two disjoint odd pieces would persist inside and give three odd groups). The active graph over Ω∪R plus the B_P over Γ\R is compact, with contractible fibers, hence has a global real lift L of the core map u({γ(s),γ(t)})=exp(2πi(s+t)). On the closed complement of R, n(s)=(4πs−L(Δγ(s)))/(2π) is integer-valued; the integer jumps k_I across the open components I of R sum to 2, with only finitely many nonzero. For any nonzero-defect interval I=(a,b), the actual compact connected active family over J=γ([a,b]) has every Q∈Γ\J as a genuine endpoint; otherwise the real parameter on Γ\{Q} supplies a second lift with endpoint increment 4π(b−a), contradicting k_I≠0. Thus for each such Q some m∈J satisfies 2m−Q∈Γ, with half-length≥dist(Q,J). For P∈J the reflection defect η(P)=max_Q dist(2P−Q,Γ)≤2 diam J; its minimum η_*>0 on the fixed hypothetical square-free Γ (zero would imply central symmetry). Hence diam J≥η_*/2. This excludes symmetry-only escape and shrinking essential remote arcs, not all remote geometry. Remaining alternatives: three interior odd groups OR a macroscopic remote arc with global endpoint coverage and nonzero integer defect. No inference that its witness chords share midpoint/length/direction. Four elementary Lean supporting identities added; full local degree, lifts and Vietoris–Begle remain paper-level. C4-A/B/C/G preserved; C4 and ROOT OPEN.

## C4-G — Exact endpoint-order defect and protected antipodal-parameter chord
[Endpoint-order defect](../research/2026-12-14-c4-boundary-defect-endpoint-order.md) refines the remote-boundary branch on the actual active family. Order genuine endpoint parameters relative to boundary midpoint gamma(s) by s<t1<t2<s+1. The continuous integer c_I=t1+t2−L/(2π) is constant on the connected active graph over each remote interval. At either end s=a,b the integer h_s=c_I−n(s) is in {0,1,2}: for collapse it counts forward offsets approaching 1; a noncollapsed limit in the diagonal-connected centrally symmetric subarc always gives h_s=1 by a real parameter lift across that arc. Therefore k_I=h_a−h_b∈[−2,2]. Positive defect forces h_a=2 or h_b=0, i.e. actual same-side collapsing midpoint triples relative to the moving midpoint. Sum k_I=2 forces at least two such ends counted with multiplicity, not necessarily distinct boundary points. These ends cannot have locally strictly monotone linear projection, but differentiability at the fixed end is not excluded. On a compact connected interval family retaining only the collapsed end at h=0/2 and the entire diagonal component at h=1, the ordered offsets extend continuously with end values (0,0),(0,1),(1,1). For every nonzero defect a specified endpoint label realizes every prescribed offset θ∈(0,1); θ=1/2 gives a genuine boundary-midpoint chord of half-length≥min_s|gamma(s+1/2)−gamma(s)|>0. For k=2 both labels independently cover every offset and the complementary parameter arc. This is an exact parameter antipode, NOT a physical quarter-turn match. Neither three odd interior groups nor same-side remote returns have been excluded. Four integer/real supporting Lean lemmas added; full topology remains paper-level. Prior remote-boundary Lean compilation passed, axiom audit still in progress at check; latest head not yet verified. All earlier branches preserved. C4 and ROOT OPEN.

## C4-G — Integer cut degree and exact geometric remote locus
[Reflected-domain cut degree](../research/2026-12-14-c4-reflected-domain-cut-degree.md) obtains an exact integer degree from the oriented cut chord triangle at Q: deg(P_q,z)=1_Ω(z)−2·1_Ω(2z−Q), since its three boundary edges trace Γ positively and the two cut midpoint loops negatively. For cuts Q,Q' missing the fiber, the two orientation charts differ precisely on chords with one endpoint in the intervening parameter interval. Their local degree is the difference of the reflected-domain indicators, and its mod-two value detects opposite strict signs. Four cyclically alternating reflection signs at any z in the closed Jordan disk force three odd interior groups (partition the fiber by unordered pairs of consecutive cut intervals; each interval has an odd incident cell, so at least two distinct odd cells, and odd total gives a third). In the surviving unique-active branch, any chord in C_z determines whether the signs at two cuts agree, by whether its endpoints separate the cuts. Taking interior limits to boundary P yields the exact equality R=Γ∩((Ω+Ω)/2): for a remote C_P, the two exchanged endpoint components of the reflection intersection have noncontact cuts in both complementary gaps and opposite signs, giving overlapping reflected interiors; for P outside R, all noncontact cuts lie outside the same centrally symmetric diagonal arc and have equal signs, necessarily exterior by equal-area Jordan-domain nesting and absence of global central symmetry. Consequently both ends of each defect interval are actual centers of disjoint original and reflected interiors; its open part has overlapping interiors. This adds an exact geometric constraint on the previously forced same-side collapsing returns, not a universal exclusion or equal-radius quarter-turn match. No first-variation formula for a rough Jordan curve assumed. Four supporting arithmetic/algebraic Lean lemmas added; local degree and geometric arguments remain paper-level. Previous build 49268761873 passed compilation, axiom audit was still running at check; latest head not yet verified. All earlier branches preserved. C4 and ROOT OPEN.

## C4-G — Exclusion of the unique-active remote branch; three odd groups become the target

[Remote branch exclusion](../research/2026-12-14-c4-remote-branch-exclusion.md) gives a paper-level reduction using the preceding midpoint-degree/component/lift arguments. At a remote boundary midpoint, the strict reflection signs in the ordered endpoint gap and its complement have two types: A (interior in gap) and B (exterior in gap). The type is constant on each remote interval by strict sign stability, connectedness and upper semicontinuity of the active fiber. A same-side collapsed end (h=0 or 2) forces A, and h=1 forces B, using a fixed strict exterior cut at the endpoint. Therefore k_I is -2, 0 or 2, and every nonzero defect requires A. At any Type A midpoint P, each of the two portions of the exterior-sign region from P to a genuine chord endpoint contains a strict exterior cut; otherwise the whole portion consists of reflection contacts, producing a connected chord family from Δ(P) to the remote active chord, impossible. A strict interior cut lies between the endpoints. Type A persists in an open boundary neighborhood. Choose an interior X close to it and a closest boundary point P therein; the inward open straight segment (P,X] lies in Ω. Moving the reflection center slightly along this segment makes 2z−P interior while preserving the other three strict signs. The four cyclic cuts now alternate interior/exterior at z∈Ω, forcing three odd groups by the cut-degree theorem. This contradicts the unique-active hypothesis. Thus all remote intervals would be Type B and have zero defect, contradicting Σ k_I=2. Branch B is excluded conditional on the inherited paper-level results. The local-convexity shortcut is unnecessary and not certified. Three elementary supporting Lean lemmas in ConstraintSpace.lean have been added; compilation and full topological formalization are not verified here.

**Current next obligation:** exclude the three-odd-interior-groups alternative under K05/K06, or construct a nonzero equal-radius quarter-turn match at one actual midpoint using continuation of those groups. No selection of a single chord from a group is assumed. Preserve all earlier routes and audit the inherited local degree/topology independently. C4 and ROOT OPEN.

## C4-G — Exact sign multiplicity and conservation under active-component mergers

[Odd-group/sign multiplicity](../research/2026-12-14-c4-odd-groups-sign-multiplicity.md) proves (conditional on the inherited paper-level topology/degree) that the supremum M(z) of disjoint odd clopen groups equals half the supremum of the number of cyclically alternating strict reflection signs. Split each odd piece into its two free clopen endpoint banks; endpoint parity is finitely additive via symmetric difference, so a finite cyclic cut partition separating the banks gives one strict sign change per bank. The reverse bound is the earlier alternating-cut theorem. Finite M is odd; four alternating signs force six, and in general 4j force 4j+2. Both multiplicities are lower semicontinuous. An explicit smooth radial example r(θ)=1+ε cos(3θ) has exactly three unordered midpoint directions at its origin, spaced by π/3 modulo π, and six alternating signs but no square centered there. Compactness and sign stability give a whole open three-odd patch with no square centers. This is not a square-free curve; it rules out a purely local implication from odd multiplicity to a centered square.

[Odd-group continuation](../research/2026-12-14-c4-odd-groups-continuation.md) shows that finite multiplicity m is represented by exactly m intrinsic active connected components; the degree of any clopen set equals the parity of the number of active components it contains. Over the constant finite stratum their abstract labels form a local m-sheeted covering with upper semicontinuous compact continua; no individual chord selection. Either the three-or-more patch has a constant finite open subpatch or infinite multiplicity holds on a residual subset (Baire). If z_n→z∈Ω with M(z_n)=m finite constant, pass to Hausdorff limits of the m labeled active continua, each lying in a limiting fiber component B. Writing n_B for the number entering B, the exact conservation law is M(z)=#{B:n_B odd}, m−M(z)=Σ_B 2 floor(n_B/2), by clopen isolation and degree stability. Any interior multiplicity drop thus requires a merger in a connected midpoint-fiber component, at positive chord length; limiting continua need not coincide. Three-to-one requires a pair or triple merger. Three elementary arithmetic/algebraic Lean support lemmas added; compilation not checked at this head; the topology and example analysis are paper-level.

**Next obligation:** use global square-freeness/quarter-turn exclusion to obstruct active-component continuation and merger, or the unbounded multiplicity alternative; also handle possible continuation to boundary centers. No local parity-only shortcut. Earlier branches preserved; conditional remote-branch exclusion retained. ROOT/C4 OPEN.

## C4-G — Cyclic endpoint-bank mergers and a conditional global stratum

[Cyclic bank mergers](../research/2026-12-14-c4-cyclic-bank-merger.md) supplies a smooth local fold countermodel r(θ)=1+ε sinθ sin²(θ−π/3): near the origin along the double direction, the active multiplicity changes from three to one at positive chord length, with no square centered in an open neighborhood of the merger. The simple branch is transverse, the double branch has a strict positive second derivative of its midpoint coordinate in local endpoint graphs. This rules out a purely local positive-length merger exclusion, not the conjecture.

For any finite active multiplicity m, label the two compact connected endpoint banks of each intrinsic active component by its label; the cyclic double-occurrence word is locally constant on S_m. At an interior limit, each cluster of k groups entering one limiting fiber component has its banks in two disjoint proper endpoint neighborhoods, forcing two consecutive cyclic blocks of k distinct labels with the same label set. A loss of exactly two requires one cluster of size two or three. The example word (0,2,1,3,2,4,3,0,4,1) has no such blocks for any k≥2, as checked by exact enumeration; it also has no proper consecutive block of whole label pairs. This is not a claim of realizability. A merger-resistant word has a relatively closed stratum in Ω. If attained at the global finite maximum m, the stratum is also open, hence all Ω has constant m and word. With the additional no-proper-whole-pairs-block hypothesis, each boundary limiting collection is either entirely in the diagonal component or consists of m distinct remote components (partial collapse would form a proper consecutive whole-pairs block). Some remote limit is forced by Vietoris–Begle applied to one globally labeled family plus the diagonal components if all limits were diagonal. The all-remote locus is relatively open by degree stability. At any all-remote point the 2m banks alternate strict signs across their gaps; the gap containing the boundary midpoint must have interior sign, since an exterior gap has strict exterior cuts on both sides of the midpoint and the nearest-boundary inward displacement then adds two alternations, exceeding the global maximum. These global restrictions are conditional on the word and finite-maximum premises, which have not been proved for a hypothetical square-free curve. Three Lean arithmetic/finite-certificate declarations added; latest compilation is unverified, and topology remains paper-level.

**Next obligation:** constrain actual cyclic words and their permitted merger/diagonal-escape histories using global quarter-turn exclusion and prior winding constraints, including the interior-sign remote case; handle unbounded multiplicity separately. Preserve all previous routes. C4/ROOT OPEN.

## C4-G — Planar reflected-bank matchings rule out merger-resistant words

[Planar bank matchings](../research/2026-12-14-c4-planar-bank-matchings.md) refines the preceding abstract word criterion using the actual Jordan geometry. At any interior finite odd multiplicity m, all strict cuts in a gap between active endpoint banks have the same reflection sign by the active degree rule, and consecutive gaps have opposite signs. Reflect the actual closed gaps: each sign class consists of disjoint arcs in the closed interior or exterior Jordan disk. Hence the partner involution τ sends the two alternating adjacency matchings of 2m cyclic banks to two noncrossing matchings. Each matching edge joins opposite index parities; τ therefore preserves or swaps parity globally, and the odd class sizes and absence of fixed banks exclude preservation. Construct an auxiliary cellular sphere graph with the original equatorial cycle and the reflected cycle formed by those two matchings in opposite disks. The partner involution exchanges directed cycles and preserves the rotation system because it swaps parity. It extends over disk faces, fixes no vertices or edges, and its orientable surface quotient has Euler characteristic 1+f/2≤2 for f fixed faces. Thus f≤2. For m>1 each matching has at least two adjacent edges, giving at least four bigon faces; at least two are nonfixed. A nonfixed bigon supplies two disjoint adjacent pairs exchanged by τ, i.e. a paired consecutive block of size two. Therefore EVERY actual finite word with m>1 admits a combinatorially permitted pair merger. This rules out the previous merger-resistant global stratum as a realizable finite option for m>1; the five-label example fails the noncrossing test explicitly. Exact enumeration of labeled parity-swapping involutions gives passing necessary planarity tests 4/6, 36/120, 330/5040 at m=3,5,7. No actual realization or dynamic merger is asserted by these counts or the bigon proof. Three elementary Lean arithmetic lemmas added; compilation unverified, topological proof paper-level.

**Current next obligation:** use the forced paired adjacency to constrain actual global continuation, distinguishing a combinatorially permitted merger from a realized one, and link the resulting global histories to equal-radius quarter-turn clearance or boundary obstruction. Local folds remain possible without a centered square. Infinite multiplicity remains open. Preserve earlier research and conditional remote-branch reduction. ROOT/C4 OPEN.

## C4-G — Signed degree and bounded-multiplicity global cycle transport

[Signed degree and cycle transport](../research/2026-12-14-c4-signed-degree-cycle-transport.md) refines the finite active representation from mod-two to integer degree in any fixed cut chart. The earlier endpoint map identifies the chord fiber with a compact clopen subset of the boundary endpoint set. Partition by strict cuts into cells distinguishing earlier endpoints of a clopen chord piece from all other endpoints, also separating finite active banks. On each earlier-endpoint cell (a,b) the cut chart at a preserves the original orientation and its integer local degree is s(b)−s(a), where s is the strict reflected-domain indicator. Thus at finite multiplicity every clopen piece has integer degree equal to the sum of its active component charges ±1, with no hidden even charge on inactive pieces. At an interior limit each cluster conserves signed charge in a common cut chart, giving zero for inactive and ±1 for active limit components. An annihilating pair must have opposite signs; local folds remain possible. Orientation depends on the cut, so a global signed sum is not automatic.

The full chord Möbius band admits a compact metrizable component quotient X by connected components of actual midpoint fibers (closed equivalence relation by Hausdorff compactness). Its induced midpoint map is light and its quotient projection is acyclic under square-freeness. Vietoris–Begle preserves integral H¹ and the degree-two diagonal restriction. Under the additional hypothesis of a uniform finite bound N on interior odd multiplicity, form the compact metrizable space Z_N(X) of odd mod-two zero-cycles of size ≤N, by quotienting finite tuples by permutation and pair cancellation. The intrinsic active-component cycle defines a continuous map T:Ω→Z_N(X) through every interior merger by the conservation law. It extends uniquely to Ωbar: any sequence of interior centers approaching P has subsequential limiting cycles; their coefficients on remote components are determined by clopen local degrees stable across the boundary, and the coefficient on the diagonal-containing component is determined by odd total parity. Therefore T|Γ is null-homotopic. This gives a global transport constraint without individual chord selection. It is NOT a contradiction: the original integral degree-two diagonal class vanishes after mod-two reduction, and an integral transport lift has not been established. The finite-bound premise is also open.

Three elementary arithmetic lemmas added. The previous Lean run 49277645347 failed at doc-comment placement before set_option in the finite word certificate; corrected the syntax and await verification of the new head. Python and site runs at the previous head passed. All topology remains paper-level.

**Current next obligation:** find a quarter-turn-sensitive invariant of the actual cycle transport, or a suitable integral orientation lift that detects boundary monodromy despite pair cancellation; handle unbounded multiplicity separately. C4/ROOT OPEN.

## C4-G — Four-sheeted direction monodromy detects doubled loops without a multiplicity bound

[Four-sheeted direction monodromy](../research/2026-12-14-c4-four-sheet-direction-monodromy.md) audits the preceding cycle-space approach: the triangular map H(s,t)=[a(s)]+[a(t)]+[p] explicitly contracts the doubled singleton loop in Z_3(X), so unrestricted odd-cycle homotopy cannot recover the degree-two diagonal class. Retain actual folded geometry instead. Over the complement E of the genuine folded chord graph W in (z,u), z∈Ω and u=v^4≠0, normalize the two signed-distance residual phases by exp(−iπ/4), giving G(z,−v)=conj G(z,v). Take independent square roots a²=G(z,v), b²=G(z,iv), and quotient by the order-four identification (v,a,b)↦(iv,b,conj a). Local fourth-root and square-root branches prove a four-sheeted covering. At small radius all vertices are interior, so one turn swaps the two signs; at large radius all vertices are exterior, so one turn is a signed swap of order four. Doubled inner/outer loops thus have identity versus simultaneous sign-flip monodromy, even under free homotopies with varying centers in E. This is a geometric obstruction criterion, not a proof that the requisite homotopy exists.

For any closed Jordan disk in u avoiding 0 with boundary missing W_z, choose a fourth-root chart. Under square-freeness the two opposite-pair residual zero sets are disjoint and give two clopen pieces of the midpoint fiber. Their residual local degrees mod two equal their actual midpoint local degrees: use Schoenflies collar normal coordinates and the four-dimensional map (m,v)↦(g(m+v),g(m−v),m−z), reducing by the product degree formula first with m frozen and then with the two normal coordinates frozen. The two bit flips of the boundary monodromy are exactly these two parities. This test needs NO finite multiplicity bound. It retains root-pair information, including across varying centers, provided the root chart is tracked.

For a genuine protected endpoint-exchange chord loop with interior midpoints, u has winding 2 mod 4. Its nonvanishing completion bit has monodromy equal to the global K22 sign σ by the real phase lift h and its swap relation. A sufficiently close closed push-off into E, IF it exists, preserves this bit; homotopy to a doubled inner loop forces σ=+1, while homotopy to a doubled outer loop forces σ=−1. Two such incompatible constructions on the same curve would give a contradiction. No push-off, locally flat normal bundle or such homotopies are established for an arbitrary Jordan curve. Four elementary finite-permutation theorems and a folded-direction identity added to Lean; full topology and degree comparison remain paper-level.

**Next obligation:** use actual winding/cap constraints and boundary/merger geometry to force the incompatible protected push-offs/homotopies, or simultaneous zero sets of the perpendicular residual pairs at nonzero scale. The local charge test works at unbounded multiplicity, but the full cycle-transport theorem's finite-bound assumption remains. Earlier routes preserved. C4/ROOT OPEN.

## C4-G — Canonical collar push-offs and proper opposite-side completion-midpoint degree

[Collar sweep and opposite-domain degree](../research/2026-12-14-c4-collar-sweep-opposite-domain-degree.md) supplies actual protected push-offs of any given noncollapsed genuine exchange loop. Jordan–Schoenflies radial collar deformation pushes both endpoints to the same strict side, preserving exchange, and compact square-free completion clearance protects the perpendicular residuals. This works in the full center complement and, if the original midpoint loop is compact in Ω, in the interior-center complement. No existence of an interior-midpoint exchange loop or arbitrary avoiding contraction is assumed.

For either complementary domain D with sign δ, use a disk chart centered at any finite p∈D and sweep opposite pairs r exp(iθ), −r exp(iθ) in that chart. The two perpendicular residuals form a rank-two bundle section on the annulus θ modulo π, with mean invariant and difference changing sign at the seam. Its normalized boundary phase is homotopic to δ at small r and to the single K22 sign σ at r=1. An explicit interpolating real coordinate and a bump times cos θ give relative mod-two index (1−δσ)/2. For the exterior chart singularity with one endpoint at infinity, truncate signed distance; both residuals are constantly exterior near the singularity, so extend with no zeros. No finite multiplicity assumption.

Fix a disk model of each domain (exterior includes infinity) and map the open genuine chord region V_D, with both perpendicular completions strictly in D, to D by their hyperbolic midpoint in that model. This map is proper under square-freeness: at a limit outside V_D either the chord collapses and both completions tend to the same boundary point or exactly one completion tends to Γ while the other remains in D. The weighted Klein midpoint formula shows convergence to the corresponding boundary point. The sweep index equals the proper map degree mod two by the quarter-rotation change of ambient endpoint coordinates and product degree in midpoint/radius-direction coordinates versus the genuine-pair Schoenflies normal collars. This comparison is paper-level; the swapped normal variables use mod-two indices. Degree is constant throughout D, including infinity in the exterior target. Consequently for δ=−σ the map has odd degree, and a SINGLE connected open component U of V_D has odd proper degree and covers all of D. Its orientation double cover is trivialized by h>0 since it avoids the central selected-sign gate. For every P∈Γ, compactness and the proper midpoint boundary limit imply either Δ(P) lies in closure U or an exact triple with genuine completion P and fourth vertex strictly in D lies in closure U. Local Lipschitz graphs of constant <1 exclude the collapse case by the earlier straddling lemma. Thus both the earlier selected-sign universal gate and the new opposite-sign proper degree family impose simultaneous global coverage on the same hypothetical curve; their covering maps differ and no positive-scale intersection is proved.

Three supporting arithmetic/algebraic Lean lemmas added. The full sweep, product-degree comparison and proper-map argument are paper-level and require audit. Latest compilation not yet verified.

**Next obligation:** use the two simultaneous global families and their boundary coverage to force a noncollapsed intersection or contradictory diagonal escape, with the original paired-winding/cap constraints. The opposite-side contraction is forced to meet the perpendicular genuine-pair graph, not necessarily a square. Do not assume incompatible avoiding homotopies or a uniform length cutoff. C4/ROOT OPEN.

## C4-G — Essential opposite-side boundary phase forces collapse and a connected triple ladder

[Opposite boundary phase obstruction](../research/2026-12-14-c4-opposite-boundary-phase-obstruction.md) strengthens the preceding conditional proper odd-degree map H:U→D. The ordering h>0 extends the endpoint maps A,B continuously over cl U (at collapse both coincide), and the hyperbolic boundary estimate extends H to cl U, mapping L=cl U minus U into Γ. At a noncollapsed point of L, H is exactly the genuine perpendicular completion of A,B, with fourth point strictly opposite-side. Write α for the original circle parameter and F_A=α(H)/α(A) on L, similarly F_B; either equals 1 exactly on collapsed chords. Using disk radial projection to define the relative phases near L, exhaust U by compact oriented subsurfaces containing the full central fiber. The sum of the boundary winding degrees of each relative phase is ±deg(H), an odd nonzero integer, because the endpoint phase extends across the subsurface and contributes zero. If a relative phase had a real lift on L, Tietze extension and principal-argument correction would give a lift near L, contradicting the winding sum on a sufficiently large subsurface. If every connected component of L had a lift, finite clopen refinement of their lifting neighborhoods would give a lift on L. Thus for each phase some compact connected component L_* has no real lift and maps onto the entire circle. It contains a collapsed chord and triples for every exact forward parameter offset θ∈(0,1), with diagonal length≥sqrt(2) min_s |γ(s+θ)−γ(s)|>0. Connectedness gives all positive lengths up to the fixed-curve parameter-antipodal bound in the SAME opposite-side triple continuum. Therefore uniform noncollapse of U is impossible. No common component for both phases claimed.

For the chosen L_* let Z=F^{-1}(1) and Z_0,Z_1 be collapse limits of noncollapsed relative offsets approaching 0 and 1 respectively. Both sets are compact nonempty. If they were disjoint and no component of Z met both, a clopen separation of Z would extend the canonical offset θ∈(0,1) on L_* minus Z to a continuous real lift, assigning 0 and 1 on the two clopen pieces. This contradicts nonliftability. Hence either a single diagonal point has both opposite parameter approach types, or a genuine connected diagonal arc of collapse joins the two types. If the collapse set has empty relative interior on the diagonal (e.g. locally <1-Lipschitz graph points are dense), only the common-point branch remains. These constraints concern parameter order and a connected length ladder, not a matched geometric scale or fourth contact. Two elementary Lean length lemmas added; the full boundary-phase proof and its inherited proper-degree premises remain paper-level.

**Current next obligation:** combine the selected-sign universal gate and the essential opposite-sign boundary triple continuum to exclude the common-point or diagonal-arc collapse alternatives using the actual paired winding/return geometry and positive-scale square clearance. No intersection of the two families proved. C4/ROOT OPEN.

## C4-G — Fixed triple type and ordered-cylinder collapse alternatives

[Fixed-type ordered collapse](../research/2026-12-14-c4-fixed-triple-type-ordered-collapse.md) retains the two diagonal copies in the compact ordered cylinder of the h>0 lift of the opposite-side proper odd-degree region U. The boundary phase F=α(H)/α(A) has no real lift on this compactification by the same independent subsurface degree argument. On the noncollapsed boundary, the four clopen triple types distinguish H=C or D and u<t or u>t, where u is the forward A→H parameter offset and t the A→B offset. Since the positive h-values on connected U belong to one opposite-quadrant interval (3π/4+2πn,5π/4+2πn), a fixed completion label fixes the actual real boundary phase level. Split F into the product of four circle-valued factors, each equal to F on one triple type and 1 elsewhere (including collapse). At least one factor has no real lift. For that type let E be its closure. If every component of E admitted a real lift vanishing on its collapse subset, Tietze correction, finite clopen refinement and closed pasting by zero off that type would lift the factor, impossible. Hence some single compact connected K⊂E has a RELATIVE lifting obstruction and F(K)=S¹, so it contains the complete offset and positive length ladder of exact triples with the SAME completion label, cyclic order and real phase level.

K either meets both ordered diagonal circles (then t(K)=[0,1], with genuine fixed-type triples for every endpoint parameter separation), or meets just the long-arc diagonal side: t=1 for u<t, t=0 for u>t. In the latter case surjectivity supplies sequences with u→0 and u→1 on that same diagonal side; in local parameter lifts the genuine third contact follows both diagonal endpoints in one sequence and precedes both in the other, with fixed geometric handedness and fixed local endpoint order. These are exact outer-extreme collapse types, not middle contacts on the shrinking parameter arc. Limiting points may differ. Important: this is a relative obstruction (no lift vanishing on the collapse subset), not necessarily an absolute nonliftable phase on K; the previous common-point-or-collapse-arc conclusion applies to its own possibly different continuum, not automatically to K. No continuous selection, comparable scale or fourth contact established. Three elementary scalar Lean lemmas added; full topology remains paper-level.

**Current next obligation:** use the fixed-type full cylinder crossing or the two outer-extreme collapse orders at a single ordered diagonal side to test the earlier genuine winding/nested-cap constraints, and force a positive-length fourth contact or contradict the global selected-sign gate. Preserve previous absolute boundary phase alternative independently. C4/ROOT OPEN.

## C4-G — Fixed three-arc winding vector and shrinking genuine winding witness

[Fixed triple winding labels](../research/2026-12-14-c4-fixed-triple-winding-labels.md) reconnects the fixed-type opposite-side continuum to C4-A. For any noncollinear cyclic triple on the positively parametrized Jordan curve, the direction map of ordered chords has degree one (contract the second endpoint into the interior using Schoenflies). Its real angle lift satisfies Θ(s+t,1−t)=Θ(s,t)+π because two swaps translate s by one. Hence the genuine angle increments along the three arcs opposite their respective anchor vertices sum to π. Closing each arc by its straight chord contributes minus the signed interior triangle angle, giving integer indices n_A+n_B+n_H=(1−η)/2, with η the geometric triangle orientation relative to its cyclic parameter order. No individual sign or bound is asserted. A reversed triangle has a nonzero index.

The four-type phase factor G_j is further split by the locally constant integer triple-index vector n. Although infinitely many labels may occur near collapse, only finitely many occur on the compact region where the relative phase avoids an open arc about 1. The quotient by these finitely many factors lies in that open arc and has a real lift. Therefore one fixed type and fixed winding vector still has a nonliftable phase factor; applying the preceding relative-component lemma yields a compact connected continuum K with all exact offsets and its protected length ladder, fixed completion label, cyclic order, real phase and all three integer winding indices. Both ordered-collapse alternatives yield two genuine collapse sequences with distinct local middle vertex labels (for a full cylinder crossing choose exact interior t values tending to each end by connectedness). At collapse the index at the local middle vertex refers to the long parameter arc; both others refer to shrinking genuine arcs. Hence if n≠0, at least one of these sequences has a genuine shrinking arc with the same nonzero winding about the corresponding nearby genuine third vertex. In the one-sided outer-extreme case n_H≠0 forces short-arc winding in both sequences. Reversed orientation guarantees n≠0; a zero-index essential stratum with positive orientation remains possible. Three elementary arithmetic Lean lemmas added. The exact topological identity, phase factor extraction and collapse order argument remain paper-level. Do not infer C4-A paired-return premises or a comparable-scale fourth contact merely from this index.

**Current next obligation:** apply genuine winding/return constraints to the fixed nonzero-vector branch using its exact three anchors and fourth-completion sign, and separately exclude the zero-index essential branch or force an essential stratum of nonzero index. No C4 closure claimed. Preserve earlier routes. C4/ROOT OPEN.

## C4-G — Missing-vertex winding vector and forced square-segment contact

[Missing-vertex winding and crossing](../research/2026-12-14-c4-missing-vertex-winding-crossing.md) adds the integers w_i=ind(J_i,Q) for the three original chord-closed arcs J_i and missing square vertex Q=A+B−H. Their sum is (1+δ)/2, where δ is the side of Q, by additivity and the fact Q lies outside the genuine triangle. The prior genuine-anchor indices sum to (1−η)/2. The finite phase-factor extraction fixes the combined six-integer label (n,w) in a single essential fixed-type continuum K, retaining its scale ladder and distinct local middle collapse labels. Comparing indices along the segments from genuine anchors to Q gives exact crossing tests: for either leg anchor i=A,B, w_i≠n_i forces its opposite genuine arc to meet the open square edge (i,Q); for H, w_H≠n_H+η forces its opposite genuine arc to meet the open perpendicular diagonal (H,Q), because in the absence of an arc contact the only crossing of J_H is its oriented closing segment with index jump η. Thus δ≠η forces an additional genuine contact. For the zero-original-index branch η=+1: exterior Q and w≠0 force an edge contact and at least one short arc winding about Q at every collapse; exterior Q and w=0 force an additional genuine perpendicular chord H–X with X∈(H,Q) on the arc opposite H, which is a shrinking genuine arc in at least one of the two collapse sequences. Interior Q forces w≠0 and some shrinking arc winding about Q; unless w=e_H there is also a forced square-segment contact. Winding about Q is not winding about a genuine anchor. At any protected length cutoff the additional contact is uniformly separated from Q by the earlier square clearance, and from its genuine anchor by uniform continuity and inverse continuity on the original parameter circle. No uniform relative rate near collapse or equal-length perpendicular matching is inferred. Three elementary integer arithmetic Lean lemmas added; topology remains paper-level.

**Current next obligation:** exploit the additional protected perpendicular chord on the exterior all-zero branch and its exact shrinking-arc order to force a matched return or fourth vertex; separately transfer the interior missing-vertex winding to genuine-anchor geometry. Keep the prior nonzero original-index branch and all earlier routes. No full C4 closure claimed. C4/ROOT OPEN.

## C4-G — Odd intersection transport and homothetic nested-square descent

[Odd crossing and nested-square transport](../research/2026-12-14-c4-odd-crossing-nested-square-transport.md) sharpens the completely zero winding branch n=w=0. Parameterize the positive genuine arc opposite H by a(s), and its straight closure segment (same start/end order) by l(s). The actual extra-contact map a(s)−[H+t(Q−H)] on the parameter square avoids zero on its boundary. Its degree is η+n_H−w_H: the straight-segment model has degree η and the boundary winding differences at t=0 and t=1 are n_H and −w_H. Hence degree +1 in this branch. On any compact connected protected base B, local mod-two degree of each clopen piece of the compact zero relation is constant over B. Nested finite clopen chain partitions then give one compact connected component projecting onto all B, without selecting individual contacts. For every 0<ε<1/2, the essential relative phase continuum K has a connected component B_ε in the protected phase band u∈[ε,1−ε] meeting both level sets; otherwise a clopen separation would paste u and u−1 to a relative lift. Apply the odd crossing lift to B_ε and take a Hausdorff limit C⊂K×Γ as ε→0. This single connected four-contact continuum retains every relative offset and the original nonliftability relative to collapse: a putative lift vanishing at collapse would extend to a neighborhood of C and differ from u by a constant integer on each approximating connected contact relation, contradicting the difference 1−2ε of its endpoint levels tending to one rather than zero.

At every noncollapsed point write X=H+r(Q−H), 0<r<1. The smaller square with genuine diagonal HX is the homothetic image about H with factor r, so its other vertices are exactly H+r(A−H), H+r(B−H), on the two genuine triangle legs. At protected scales r is uniformly separated from 0 and 1 by the previous clearance results. Both AX and BX also have lengths ≤|AB|/sqrt(2). The original relative phase factors as α(X)/α(A) times α(H)/α(X), so at least one strictly shorter genuine chord AX or XH retains a relative lifting obstruction on the same C, and attains all parameter offsets. It need not inherit a genuine third contact or the all-zero label; no iterated descent asserted. An explicit convex hexagon with A=(-1,0), X=(0,-1/2), B=(1,0), E=(1/2,4/5), H=(0,1), F=(-1/2,4/5) has n=w=0 and exterior Q but both nested completion points strictly interior. It disproves automatic local homothetic completion, not global square-freeness. Three elementary Lean algebra lemmas added; the degree and continuum arguments remain paper-level. Lean workflow 49283235175 on the earlier fixed-type head fe40f4e passed; newer builds still need verification.

**Current next obligation:** force both homothetic leg points to be genuine using global completion phase/return geometry, or prove a legitimate descent staying in the original exact triple class. The all-zero branch retains actual connected perpendicular contacts and phase inheritance at smaller length, but those facts alone do not give a square. Other winding branches and previous routes preserved. C4/ROOT OPEN.

## C4-G — Essential short-leg coverage and roundness obstruction

[Short-leg global incidence](../research/2026-12-14-c4-short-leg-global-incidence.md) shows that a nonliftable relative phase of two genuine endpoint maps retains that obstruction when the positive boundary coordinate is replaced by ANY continuous degree-one circle map: the quotient of the two boundary coordinates has a real lift, whose endpoint difference vanishes at collapse. Taking the angular map about any p∈Ω gives an antipodal phase value, hence an actual open genuine chord segment containing p. Applied to the essential fixed-type triple continuum with phase α(H)/α(A), the SAME exact right-isosceles triangle LEG family covers ALL Ω, with its fixed signs and six winding indices. This applies to every winding branch. At p write r=dist(p,Γ), x=|A−p|≥r, y=|H−p|≥r. Then |B−p|²=y²+(x+y)²≥5r² by the right-isosceles geometry. Thus max_{Y∈Γ}|Y−p|≥sqrt(5)r, and diam Γ≥(1+sqrt(5))r because the closed disk of radius r about p lies in cl Ω, which has the same diameter as Γ. In particular inradius≤diam Γ/(1+sqrt(5)) is necessary under the inherited square-free premises. Profiles violating these inequalities are conditionally excluded; thin domains survive. No new unconditional priority claim.

For the all-zero four-contact continuum A,X,B,H, the product of the four cyclic side phases is 1. Since HA carries the original inverse relative obstruction, at least one of AX,XB,BH is also essential. BOTH essential side families separately cover Ω; no same-configuration simultaneous coverage claimed. Every cyclic side length is ≤L/sqrt(2), where L=|AB|, giving uniform contraction, strict for crossing edges AX,XB. If AX or XB is essential, the stronger pointwise strict eccentricity bound follows from normalized A=(-1,0), B=(1,0), X=(0,z), |z|<1 and p=A+q(X−A): |B−p|²/r²≥(9+z²)/(1+z²)>5. At a genuine center contact X=O the shorter diagonals AH,BH each have the genuine completion O and are exact smaller triple candidates. But an essential center-contact subrelation is not proved and their signs/indices need recomputation. For X between H and O the cyclic triangle A,X,B is reversed and its index sum is one, but it is not right-isosceles. No automatic local nesting, repeatable descent or unconditional closure. Three scalar Lean lemmas added; topological transfer and inherited degree results remain paper-level.

**Current next obligation:** use the fixed triple-leg cover of Ω and the two uniformly shorter side covers in the all-zero branch to force a protected center-contact essential family or an incompatible sign/winding configuration. The quantitative roundness test excludes only certain profiles; no general thin-domain obstruction yet. Preserve prior C4 branches. C4/ROOT OPEN.

## C4-G — Attained critical essential triple scale and obstruction to exact descent

[Minimum essential triple scale](../research/2026-12-14-c4-minimal-essential-triple-scale.md) introduces the compact space T of all ordered actual square triples (A,B,H), including collapse, with L=|A−B| and F=α(H)/α(A). No restriction on winding labels or missing-side sign is imposed here because exact descent could change them. Essential compact connected sets have no real lift of F vanishing at collapse, and their maximal L is at least 2√2 times the inradius by the prior short-leg cover. Essentiality is Hausdorff closed: a putative lift on a limit extends and corrects by a principal argument on a neighborhood, and the values on nearby collapsed points are integer multiples of 2π converging uniformly to zero. Therefore the infimum M_* of maximal L is attained by a minimizing essential continuum K_*. Every compact sublevel T_λ with λ<M_* admits a single relative lift (component lifts glue using finite clopen refinement); this is stronger than mere pointwise noncollapse. Fixed-type extraction can refine a minimizer, but its label need not be the all-zero branch.

On K_* the shorter genuine leg AH has perpendicular completions O=(A+B)/2 and T_A=A+H−O. The closed locus E where either is genuine admits a continuous unique third contact Y off collapse under square exclusion, extending at collapse. Both (A,H,Y) and (H,A,Y) belong to the shorter triple space of maximal length M_*/√2. Subtract their leg phase lifts to lift α(H)/α(A) on E, vanishing at collapse. Hence E cannot carry essentiality. Conversely an essential contact locus in any larger family really permits exact triple descent by 1/√2 (at least one of the two smaller leg phases is essential), possibly changing labels. In particular some minimizer configurations have BOTH shorter completions off Γ. More strongly, for some ε>0 no connected subset of E crosses the protected phase band ε≤u≤1−ε; otherwise Hausdorff limits of such crossings would retain the relative obstruction. Compactness then gives a fixed c>0 such that EVERY connected crossing of this band in K_* includes a configuration with min(dist(O,Γ),dist(T_A,Γ))≥c. This positive-scale gap is the exact remaining obstruction, not a square contradiction.

In the all-zero four-contact case over a minimizer, the X=O locus has a relative lift. Subtract an extension of that lift before splitting the corrected phase into factors on either strict side of the center. One side retains a relative obstruction with prescribed zero values on the center locus. This does NOT imply that the uncorrected phase is essential on that side, since gluing may have differing integer branches. No descent is inferred unless the actual shorter contact locus carries essentiality. Full topology remains paper-level; existing shorter-length algebra support applies.

**Current next obligation:** force an essential crossing inside E, or contradict the protected gap c by genuine winding/return geometry, without assuming a minimizer has the all-zero label. C4/ROOT OPEN. Preserve all earlier routes.

## C4-G — Connected exact leg incidence and robust moving-target gap

[Connected leg incidence sweep](../research/2026-12-14-c4-connected-leg-incidence-sweep.md) strengthens essential triple-leg coverage. For compact K with relative nonliftable phase F, any continuous family Φ(x,b) of the same relative phase class over a compact connected base B, and any moving target exp(2πiθ(b))≠1, the compact exact incidence relation has a single connected component projecting onto all B. Proof: pinch the circle to a degree-one map supported on a small protected phase neighborhood of θ(b), and localize that map to clopen pieces of the incidence relation. Its relative class is locally constant on B by principal-argument correction, independent of neighborhoods/support width by shrinking the pinch, and additive over finite clopen partitions. A nonzero class forces the piece to meet every fiber. Nested finite clopen chain partitions produce a connected component meeting all fibers. No continuous selection or finite fiber bound required. For β_p(Y)=(Y−p)/|Y−p| the quotient β_p/α has a jointly continuous real lift on Ω×Γ (Ω contracts to an interior point and the boundary degree is zero), so antipodal angular incidence supplies a connected exact leg family over every compact connected P⊂Ω, protected by L≥2√2 dist(P,Γ). Exhaustion gives a connected compact family over cl Ω with strict leg incidence at interior targets; the interior restriction need not be connected.

For fixed handedness κ the actual incidence coordinates are A=p−xe, H=p+ye, B=p+ye+κ i(x+y)e, Q=p−xe+κ i(x+y)e, with x,y≥dist(p,Γ) and x+y≤M_*/√2 in a minimizing family. Thus an admissible direction sector separation along a compact interior path, with endpoint fibers forced into different sectors, would contradict connected incidence. No universal direction separation has been proved.

Interpolate the original phase F to β_p(H)/β_p(A) by multiplying F by exp(2πiλ(t)[l(p,H)−l(p,A)]), where λ=0 near t=0,1 and λ=1 at t=1/2. Exact target exp(2πit) has a connected sweep over all P×[ε,1−ε], with real leg incidence at the middle stage and original parameter phase at both ends. The latter is necessary because angular phase 1 alone does not imply collapse. A Hausdorff limit as ε→0 projects to another essential continuum by the integer branch difference 1−2ε across each connected sweep. At the critical minimum the shorter-contact locus E has the prior relative lift; extend and correct it on a low-gap neighborhood. Its small values at the ORIGINAL endpoint phases contradict the same constant-integer difference for any sweep crossing that remains in this neighborhood. Hence fixed c>0 and ε_0>0, depending only on K_* and its lift, give max g≥c on EVERY connected interpolated sweep crossing t=ε to 1−ε for ε≤ε_0, independent of P or a prescribed moving center. The gap need not occur at the actual antipodal middle stage. Three supporting scalar Lean lemmas added; topological arguments remain paper-level.

**Current next obligation:** force a genuine geometric direction-sector separation for the connected incidence, or build an interpolated sweep with arbitrarily small shorter-completion gap using the accumulated winding/return constraints. The previous gap is strengthened, not eliminated. No simultaneous coverage by two legs of one triple, guaranteed center contact or repeated descent asserted. C4/ROOT OPEN. Preserve all prior branches.

> **Merged later.** The sections below come from PRs #216–#221 (December 14) and were merged after the
> December 15–20 work above. Their "next obligation" and "closing criterion" lines are kept as a record;
> the current objective is the one at the top of this file.

## C4-G — Exact circumcircle incidence and a concrete far-direction separator

[Angular circumcircle direction](../research/2026-12-14-c4-angular-circumcircle-direction.md) uses the essential fixed-handedness triple phase at angular target exp(−3κπi/4) around any p∈Ω. Writing A=p+xe with unit e, H=p−(1+κ i)ye/√2 gives B=p−κ i(x+√2y)e and Q=p+(1−κ i)(√2x+y)e/√2. Thus p lies on the open minor AH arc of the actual square circumcircle, both far vertices have exact distances x+√2y and √2x+y, and their directions are separated by precisely κπ/4. Connected incidence covers any compact connected interior region with those constraints. The genuine B gives R_p≥(1+√2)r_p and D≥(2+√2)r_* (improved inradius ratio ≤0.292893). For interior Q, its ray must extend to a boundary point at least the protected square clearance further out; thus a pair of far rays separated by 45 degrees is necessary, and the diameter bound strengthens by the fixed-curve clearance at side cutoff √(2+√2)r_p. Exterior Q need not have that second radial reach.

Concrete direction separation: on a connected compact interior P with continuous unit field n, forbid far boundary points at (Y−p)·n=0, and require far points at two endpoints to have opposite strict signs, where far means distance≥(1+√2)dist(p,Γ). The connected minor-arc incidence forces continuous nonzero (B−p)·n with opposite signs, impossible. In particular Γ contained in an expanded box [-a−ε,a+ε]×[-b−ε,b+ε], a≥b>0, with protected central segment P=[−a+b,a−b]×{0} in Ω and dist(P,Γ)≥b−ε, satisfies this criterion if (1+2√2)ε<b. The endpoint outward halfspaces have reach≤√2(b+ε)<(1+√2)(b−ε); transverse directions likewise excluded. This handles arbitrarily thin protected box-corridor profiles where the roundness inequality alone fails. Mere Hausdorff closeness to a rectangle without interior clearance is insufficient. The other angular target exp(κπi/4) gives the complementary major arc. If Q exterior, connected incidence over compact interiors cannot switch between the three quarter-arcs H–B, B–Q, Q–A (B,Q never interior targets); exhaustion gives one fixed additional quarter-arc covering Ω. These are separate witnesses. Interior Q may allow switching through Q itself. Three elementary algebra lemmas added; all topological dependencies remain paper-level.

**Current next obligation:** force an unavoidable far-direction separation for an arbitrary hypothetical Γ (handling remote returns and deep concavities), or exploit the two circumcircle arc covers to obtain a protected fourth contact. The earlier minimum-scale gap route remains open. Explicit robust profile exclusion is not a full Jordan-curve proof. PR #215 merged with all final checks green; current work begins from merged main. C4/ROOT OPEN.

## C4-G — Exterior square-edge phase transport and genuine shorter subedge incidence

[Exterior edge phase transport](../research/2026-12-14-c4-exterior-edge-phase-transport.md) extends α continuously over the finite closed exterior via Schoenflies radial projection. For p∈Ω, the quotient of the angular map β_p and this extension has a joint real lift on Ω×exterior (contract Ω and retract exterior to Γ, where the quotient has degree zero). Thus all four cyclic square edge relative classes a,b,c,d, for AH, HB, BQ, QA respectively, are defined when Q is exterior, and sum to zero; a≠0. The signed circumcircle power S=|p−O|²−R² equals uv(cos θ−κ sin θ) in radii and angle of any adjacent pair. Its four locally pinched arc charges are precisely κ times a,b,c,d by the sign derivative at the minor-arc angle −3κπ/4, and sum to zero. These arc charges are constant over the connected interior. This realizes the previous minor/major arc alternative as conserved relative classes.

If c or d is nonzero, the corresponding missing edge VQ has a connected antipodal incidence over every compact connected P⊂Ω, so p∈(V,Q). Signed distance on the segment p→Q has opposite endpoint signs, giving odd one-dimensional zero degree. The compact clopen-degree transport lemma produces one connected genuine contact family X∈(p,Q) projecting onto the chosen incidence component, with p∈(V,X). With r=dist(P,Γ), side s=|VQ| and clearance μ(2r)>0, the exact collinear relation gives 2r≤|VX|≤s−μ(2r), s≥2r+μ(2r). Thus actual shorter genuine subedges cover the interior in a connected relation. The same nonzero edge class gives a connected minor circumcircle arc incidence and odd signed-distance crossing between interior p and exterior Q along that quarter arc, producing four distinct genuine concyclic contacts A,H,B,X. These are separate straight-edge and arc witnesses, not matched at one configuration. Neither extra contact is the missing vertex Q; no shorter essential exact triple is inferred.

If both missing-edge classes vanish, b=−a≠0 and the genuine diagonal AB phase has a lift zero on collapse. In each protected essential A→H phase crossing the difference of the canonical forward A→B offset t and this lift is a constant integer. Passing to a Hausdorff limit of crossings in the compact ordered cylinder gives an essential continuum with ALL its collapse points on ONE diagonal side (t=0 or 1); the two outer-extreme orders must occur for the fixed type. The full-cylinder-crossing alternative can therefore be avoided in this branch. Three supporting Lean algebra lemmas added. The interior-Q branch is not addressed by the exterior retraction; full topology remains paper-level.

**Current next obligation:** for exterior Q with a nonzero missing-edge class, force an exact smaller third contact and essentiality using the new connected subedge and concyclic covers, or contradict their genuine winding/return geometry. With zero missing-edge classes, attack the forced outer-extreme collapse orders. Continue separately with interior Q and the unrestricted direction separation. No general square proof or repeated descent claimed. C4/ROOT OPEN.

## C4-G — Essential subedge phase by contact pasting

[Essential subedge contact pasting](../research/2026-12-14-c4-essential-subedge-contact-pasting.md) closes the *phase inheritance* gap for the exterior nonzero missing-edge class. For any continuous path family P(k,t) from genuine V to exterior Q, constant at original collapse, consider the full compact genuine-contact relation. If its phase α(X)/α(V) admitted a real lift zero on original collapse, extend that lift by Tietze to K×[0,1]. Paste the exterior phase α_e(P)/α(V) on the closed exterior preimage to the exponential of the extended lift on the closed interior preimage. The maps agree on genuine contacts, giving a continuous homotopy from 1 to the essential missing-edge phase, fixed at collapse. Homotopy lifting contradicts essentiality. Thus contact phase itself is essential. Compact clopen component extraction and projection to genuine ordered chord space give one compact connected essential shorter chord family, with relative obstruction at its own coincident endpoints. A subchord collapse need not collapse the original triple.

Apply separately to straight VQ and its minor quarter-circle arc. Every noncollapsed contact has |VX|<s=|VQ|, including X=V; by compactness the maximum subchord length is strictly smaller than s_max=max_K s. At side cutoff λ, straight contacts obey |VX|≤s−μ(λ). Circular contacts obey |VX|≤s−μ(λ)/√2, using s²=a²+b²+√2 ab for a=|VX|, b=|XQ| on the minor quarter arc and b≥μ(λ). One supporting Lean scalar estimate added. Both families now separately have essential phase, hence the previously established connected interior incidence property, not merely pointwise coverage. They need not share witnesses. The attained minimum essential ordered chord scale m_* satisfies 2r_*≤m_*≤M_*/√2. If a minimizing essential triple family has exterior Q and nonzero missing-edge phase, this strengthens to m_*<M_*/√2. The strict inequality is not asserted for a different minimizing label.

At that minimum, in the compact space W of genuine VX with |VX|≤M_*/√2, the locus with either perpendicular completion genuine carries a relative phase lift via the two smaller exact triple lifts. By Tietze and principal correction this lifts the phase in a uniform low-gap neighborhood of that locus. Hence every continuous path family V→Q, constant at collapse and with genuine contacts in W, must contain a genuine contact whose two perpendicular completions are both separated from Γ by a fixed c_0>0, independent of the path family. A continuous admissible path family avoiding all such high-gap contacts would contradict minimality by contact pasting. This is the precise remaining geometric construction, not an automatic descent or a square. Topology remains paper-level; preserve other missing-sign and zero-class branches. C4/ROOT OPEN.

## C4-G — Minimum essential chord exterior-lens obstruction

[Minimum chord exterior lens](../research/2026-12-14-c4-minimal-chord-exterior-lens-obstruction.md) uses the attained genuine ordered chord minimum m_*, which exists for EVERY Jordan curve (the anchored full-circle chord family is essential, and Hausdorff compactness plus angular incidence gives m_*≥2r_*>0). It does not require the inherited proper opposite-side degree for this existence. For m_*/√2<d<m_* the compact genuine chord sublevel of length≤d has a real relative lift l_d. Extend it by Tietze to the pointed disk bundle W_d={(A,Y):A∈Γ, |Y−A|≤d}. Paste the exterior phase α_e(Y)/α(A) to the exponential of that extension on the closed interior preimage. The resulting continuous circle map is 1 at Y=A; radial contraction of each disk and homotopy lifting give a single continuous real lift L(A,Y) on W_d, zero at Y=A, with the exact exterior exponential. This is simultaneous over all anchors and short intermediate points.

For a minimum essential chord family K, the common lens Lens_d(A,B) is the intersection of the two radius-d disks. Both perpendicular completions C,D lie in it. On its bundle J=L(A,Y)−L(B,Y), H=F exp(−2πiJ), with F=α(B)/α(A), satisfy H=1 on the closed exterior and at diagonal. On K_C={C exterior or genuine}, J_C is a relative lift of F; similarly J_D on K_D. If their union covers K and the lifts agree on the overlap, closed pasting contradicts essentiality. Thus at some protected noncollapsed chord either BOTH completions are strictly interior, or BOTH belong to the closed exterior and J_C−J_D is a nonzero integer. In the latter case C,D lie in different connected components of the exterior lens; if square-free, at least one is strictly exterior. Every connected subset of the lens joining them contains a point with H=−1 by the integer branch difference. Compactness gives a uniform c_d>0 distance of all H=−1 points from Γ on the interior side, so this is a protected interior barrier to every such joining path. For any connected compact normalized parameter set S⊂{|z|,|1−z|≤d/m_*}, the phase H(A,B,A+z(B−A)) has the same relative class as F; the earlier localization theorem gives a connected incidence component over S with H=−1, hence protected interior intermediate points for all z, including the two perpendicular positions. These may be distinct chord witnesses. The simultaneous two-interior/separated-exterior alternative is stronger than mere pointwise existence of interior completion witnesses.

A circle of radius a has m_*=2a and disconnected exterior lens for its diameter chord and √2 a<d<2a: every horizontal lens point satisfies |x|<a. This rules out automatic exterior connectivity from the Jordan property alone; the example has genuine squares and is not a counterexample to C4. One supporting Lean midline estimate added. The previous strict m_*<M_*/√2 conclusion is still restricted to an exterior nonzero missing-edge class on a minimizing triple family.

**Current next obligation:** use actual square-freeness and the existing genuine winding/return constraints to exclude the simultaneous interior pair or the protected separated-exterior lens branch, or transfer that barrier into an essential exact triple below M_*. Neither is proved. Preserve the prior exterior zero-class, interior-Q, and direction-sector routes. Topology remains paper-level. C4/ROOT OPEN.

## C4-G — Charged genuine perpendicular crosscuts

[Charged lens crosscuts](../research/2026-12-14-c4-lens-genuine-crosscut-jump.md) converts the separated-exterior lens branch into actual genuine return geometry. For the perpendicular segment CD parameterized on [0,1], j(t)=J(Y(t))−J(C) is integer-valued on the closed exterior preimage T and j(1)−j(0)=N≠0. Each complementary interval (a,b) is a genuine interior straight crosscut UV, with endpoints on Γ and integer charge j(b)−j(a). Only finitely many gaps have nonzero charge by uniform continuity; linearly interpolate j|T on its gaps, then telescope over the finitely many charged gaps (integer-valued continuous function is constant between them). Their signed sum is N. Thus a genuine perpendicular crosscut with nonzero charge exists, with no finite total contact hypothesis.

On the compact mismatch locus the original chord length has positive minimum λ. A charged crosscut contains a half-integer lift witness at distance ≥c_d from Γ, so |UV|≥2c_d. Under square-freeness the original completion clearance max(dist(C,Γ),dist(D,Γ))≥μ(λ/√2)=μ_0>0 gives |CU|+|VD|≥μ_0 and |UV|≤|AB|−μ_0≤m_*−μ_0. Every side distance AU,AV,BU,BV is ≤d<m_*. Hence actual perpendicular genuine chords and four strictly short side chords occur, but their lengths/midpoints are not matched. Both genuine boundary arcs joining U,V must exit the common lens, since J is constant on connected exterior lens sets; the two Jordan subdomains separated by the crosscut each have inradius ≥c_d/2 from the half-disks on either side of the half-integer witness. These are protected genuine return regions, not necessarily on distinct anchor sides.

Choose d' strictly between max(d,m_*−μ_0) and m_*. On actual short triangles (P,U,V) with anchor edges ≤d and UV≤d', the defect τ(P,U,V)=L(P,U)+l_{d'}(U,V)−L(P,V) is continuous integer-valued and zero on U=V. The difference τ(A,U,V)−τ(B,U,V)=J(U)−J(V) is the negative charged jump, independent of the third-edge lift. At least one triangle lies in a noncollapsing component of this short-triangle space. This is a lift cocycle, not automatically the winding index of an arc-plus-chord. Connecting both triangles to U=V while keeping genuine contacts and the cutoffs would contradict the jump, but has not been proved. On any connected compact mismatch base N is constant; the scalar function sign(N)(J(Y(t))−J(C))−1/2 has opposite endpoint signs and odd zero degree, giving a connected protected interior-core relation over that base. Its containing interval need not be charged; connected transport of the charged crosscut endpoint pair remains open. Two scalar Lean lemmas added; topology remains paper-level.

**Current next obligation:** apply the earlier actual paired-cap/winding return constraints to the charged genuine crosscut and its two lens-exiting arcs, to force equality of the short-triangle defects or an essential exact smaller triple. Also retain the simultaneous-interior completion branch; it has not been excluded. No fourth contact, universal geometric contradiction, or repeated descent claimed. C4/ROOT OPEN.

## C4-G — Reciprocal charged crosscuts and subcritical symmetry defects

[Reciprocal crosscut symmetry defects](../research/2026-12-14-c4-reciprocal-crosscut-symmetry-defect.md) uses the ACTUAL pointed disk lift L, with l(P,R)=L(P,R) on genuine short chords and s(P,R)=l(P,R)+l(R,P) integer, symmetric and zero at diagonal. On an exchange-invariant connected short-chord component disjoint from diagonal, the forward offset t has l−t constant integer n and s=1+2n odd. Such a component covers all chord directions, has a parameter-antipodal pair, and under square-freeness meets the selected-sign gate h=0. Separately, an antisymmetric lift on the genuine sublevel exists iff no such exchange-invariant component exists: even defects can be halved and odd components paired by a finite equivariant clopen partition. This does NOT automatically extend to the actual exterior-disk lift; the extension gap is explicitly retained.

For the original charged perpendicular crosscut UV with anchor AB, all cross-distances ≤d imply AB lies in the reciprocal lens of U,V. Define J_rev=L(U,Y)−L(V,Y) on AB. The exact jumps n=J(V)−J(U)≠0 and N_rev=J_rev(B)−J_rev(A) satisfy n+N_rev=s(A,V)−s(A,U)+s(B,U)−s(B,V). Thus if those actual symmetry defects cancel (in particular if all four side chords lie in the diagonal-containing short sublevel component), N_rev=−n≠0. The finite integer gap sum then gives a second genuine interior crosscut A'B'⊂AB, with nonzero reciprocal charge, perpendicular to UV and all cross-distances ≤d. Its length need not strictly decrease from AB. Both true arcs of A'B' leave the lens of U,V; both true UV arcs leave the ORIGINAL lens of A,B. They leave the new reciprocal lens only if its new forward jump is also nonzero, e.g. by cancellation of the four new side symmetry defects. If the two crosscuts intersect internally the actual boundary endpoints alternate; disjoint crosscuts do not alternate. No intersection or matched diagonal length/midpoint assumed.

If N_rev=0, at least one genuine side chord P,R has s≠0. Any such strictly subcritical short chord has its own lens J_PR with endpoint difference s(P,R), forcing a charged genuine interior subcrosscut UV⊂PR of length≤d<m_*. All six distances among P,R,U,V are ≤d because they are collinear. Its two boundary arcs leave the lens of P,R. On the compact lens bundle over the entire chord sublevel length≤m_*, H=−1 is separated positively from Γ; hence all these charged gaps have uniformly positive length. With the SAME short lift in all slots τ(P,U,V)=l(P,U)+l(U,V)−l(P,V), the two collinear triangle defects differ by the negative charge. Therefore either three DISTINCT genuine collinear contacts of diameter≤d have nonzero integer cocycle, or a repeated-anchor case yields s(U,V)≠0 on an actual genuine interior crosscut of length≤d. These are concrete alternatives below the minimum essential chord scale, not contradictions by themselves. Three supporting Lean algebra lemmas added.

**Current next obligation:** apply the earlier genuine winding/return constraints to the reciprocal crosscuts or the strictly subcritical collinear/interior-crosscut defect, to derive an essential exact triple or a matched square. Antisymmetry of an exterior lift, equality of the paired diagonals, and elimination of the simultaneous-interior completion branch are all unproved. Preserve every previous branch. C4/ROOT OPEN. Topology remains paper-level.

## C4-G — Two-anchor exterior lifts and the odd-exchange obstruction

[Two-anchor exterior lift](../research/2026-12-14-c4-two-anchor-exterior-lift.md) addresses the previous genuine-only antisymmetry extension gap. For any d<m_* and P in the finite closed exterior E, extend the real function −L(Y,P) from the compact genuine-contact subset Y∈Γ, |Y−P|≤d to the whole exterior-anchored disk bundle. Paste its exponential on the closed interior preimage to α_e(Y)/α_e(P) on the closed exterior preimage. Contract Y to P within the disk and lift this homotopy from zero. This produces a single real lift l_e(P,R) for BOTH exterior endpoints at distance≤d, zero at equality. Thus the critical exterior relative essential scale equals the genuine chord minimum m_* exactly.

The actual exterior symmetry defect S=l_e(P,R)+l_e(R,P) is integer, symmetric, zero on equality and zero if the whole segment PR is exterior (linear contraction to equality). Its nonzero locus is bounded, since the segment must meet Ω, so its odd locus is compact clopen. An antisymmetric exterior relative lift exists iff no connected component of the odd-S locus is invariant under swap: on an invariant component an integer lift adjustment changes S by an even number; otherwise even defects are halved and odd components paired via finite equivariant clopen partitions. A normalized exterior lift REALLY DOES extend as a real function to the genuine pointed disk bundle by Tietze; hence the lens theorem can be applied with all genuine short-edge symmetry defects zero. Any resulting separated lens mismatch has a reciprocal jump. Changing lifts can change the mismatch locus; no claim that genuine-only normalization extends automatically.

If an invariant odd exterior exchange component K_e exists, its S=s_0 is constant odd. For every interior p the angular relative lift l_p=l_e+a(p,R)−a(p,P) has the same symmetry sum, so g=l_p−s_0/2 is a continuous odd real function on K_e and must vanish. Thus every p lies strictly on a short exterior-pair segment. Over a compact connected interior region P0, equivariant pinch localization of −exp(2πi clamp(g/(2δ),−1/2,1/2)) carries the nonzero equivariant class of −1 modulo exponentials of odd real lifts. Localize to invariant clopen pieces of the exact zero relation; their classes are constant in p and additive, so nested chain partitions give a connected quotient component covering P0. The finite ordered double cover has a connected component surjecting onto it. No invariant ordered component or continuous selection inferred.

For d<d'<m_* push both endpoints slightly into strict exterior by Schoenflies, preserving odd parity and length≤d' (parity invariant on the original exchange component across lift changes). For each exact interior antipodal incidence, apply product zero degree to signed distances on the two half-segments p→P,p→R, retaining only genuine contact pairs with ODD S for the same d' lift. A scalar label lemma replaces negative values outside the chosen locally constant exterior label by their absolute values: the localized mod-two zero degree of that label equals the terminal label's parity. Apply twice and use finite clopen product partitions of the two compact zero sets to obtain odd product degree. Connected degree transport gives one connected genuine short-chord family over P0 with odd S, p strictly between its endpoints, length≤d'<m_* and protected scale on P0. Exhaustion covers cl Ω; smaller push-offs can recover length≤d in a limit for fixed d' lift. These pairs need not be whole interior crosscuts, essential relative to coincidence, or swap-invariant. Three supporting Lean parity/centering identities added. The new topological proofs remain paper-level.

**Current next obligation:** exploit the actual global odd-defect genuine short-chord cover in the exchange-obstruction branch, or the reciprocal perpendicular genuine crosscuts with a legitimately antisymmetric exterior lift in the other branch. Must still force an essential exact triple or a matched square; both-interior lens branch remains open. Preserve earlier exterior zero-class, interior-Q and direction-separation routes. C4/ROOT OPEN.

## C4-G — Equivariant odd genuine-contact transfer

[Equivariant odd-contact transfer](../research/2026-12-14-c4-equivariant-odd-contact-transfer.md) closes the exchange-invariance transfer left open by the two-anchor exterior lift. Fix an invariant connected exterior odd family at length≤d<m_* and a fixed lift at d<d'<m_*. Push both endpoints arbitrarily slightly into strict exterior, preserving the odd defect and length≤d'. On each WHOLE straight exterior segment parameterized by t∈[0,1], signed distance f is negative at both endpoints. On its closed exterior parameter set T, b(t,u)=S(Y(t),Y(u)) mod 2 is continuous, symmetric, zero on diagonal, b(0,1)=1. The localized mod-two degree of (f(t),f(u)) on the selected genuine odd contact pairs 0<t<u<1 is one. Proof: finite ordered clopen chain blocks of the zero set plus the two endpoints give constant parity on block products and zero on each same-block product; no zero-dimensional assumption is needed, so zero intervals are allowed. Each zero block has local degree q_i equal to the XOR of adjacent gap signs. The triangular pair degree is Σ_{i<j} b_ij q_i q_j. Merge adjacent blocks across negative gaps, preserving parity by exterior continuity; degree sums telescope to one on first and last merged blocks and zero on all intermediate blocks. The pair sum reduces to b(0,1)=1. This handles infinite intersections without halving a product count.

The selected compact total relation is invariant under (P,R,t,u)↦(R,P,1−u,1−t). Localized degree of clopen pieces is constant over the connected exterior base and unchanged by the involution. In finite invariant clopen chain partitions, exchanged pairs contribute even degree, so an invariant odd block exists at every nested refinement. Its intersection is connected, invariant and projects onto the entire exterior base. Its genuine ordered pair projection is a compact connected swap-invariant odd family. Taking arbitrarily small push-offs and a Hausdorff limit with the SAME d' lift gives the ORIGINAL length cutoff ≤d, and odd defect excludes genuine coincidence. No continuous contact selection or path connectedness assumed.

Consequently at every d<m_* an antisymmetric relative lift exists on the genuine short chord space iff one exists on the entire exterior short-pair space. This is an existence-level normalization theorem, not extension of every prescribed genuine lift. In the affirmative case the normalized exterior lift really extends to the pointed disk bundle by Tietze, so the separated-exterior lens argument gives reciprocal crosscuts. Otherwise a genuine invariant odd continuum at length≤d exists. On it the earlier square-free completion phase h is odd under swap, so h=0 occurs and both perpendicular completions have the globally selected strict sign. The direction map is onto S¹, parameter offset attains 1/2, and the centered angular lift gives full genuine short-segment interior coverage; these need not occur simultaneously at one configuration. Two elementary Lean parity lemmas added. Ordinary relative phase still has a lift on this family, so odd exchange is not an essentiality contradiction.

**Current next obligation:** combine the genuine invariant short continuum and its selected-sign gate with the opposite-sign proper-degree construction and actual winding/return geometry to force a smaller essential exact triple or a square, or match the reciprocal crosscuts in the normalized branch. Both-interior lens alternative remains open. C4/ROOT OPEN; topology remains paper-level. Preserve earlier routes.

## C4-G — Minimal exchange scale and strict exterior completion descent

[Minimal exchange completion descent](../research/2026-12-14-c4-minimal-exchange-completion-descent.md) fixes a subcritical cutoff d<m_* carrying a genuine invariant odd family and one exterior lift at d<d_1<m_*. Its compact genuine odd locus avoids coincidence by a uniform positive chord cutoff λ_1. Hausdorff compactness and closedness of connectedness, swap invariance and odd parity give an attained minimum e_* of the maximum length of invariant genuine odd continua, 2r_*≤e_*≤d<m_*. Fix a minimizer K. On ANY compact connected swap-invariant subcontinuum K_0⊂K with both perpendicular completions C,D in the closed exterior, n=l(C,D)−l(A,B)−l(B,D)+l(A,C) is a continuous integer, hence constant. Adding its exchanged expression gives 2n=S(C,D)−S(A,B); the completion pair inherits odd symmetry. Its image is an invariant exterior odd continuum of length≤e_*. Under square-freeness max(dist(C,Γ),dist(D,Γ))≥μ(λ_1/√2)=μ>0. Push both completions slightly into strict exterior, moving each by <ε<min((d_1−e_*)/4,μ/8), retaining odd parity for the same lift. The whole-segment equivariant contact transfer produces an invariant genuine odd continuum whose lengths satisfy |XY|≤e_*+2ε−(μ−ε)<e_*, since at least one discarded endpoint portion has the protected exterior clearance. This contradicts minimality. Only one completion needs uniform clearance. No contact selection assumed.

Therefore the closed invariant both-exterior completion locus E_2⊂K contains NO connected invariant subcontinuum; its components are exchanged in distinct pairs and admit a clopen odd selector. In particular E_2≠K, so K contains an actual chord with at least one strictly interior completion. If the earlier selected gate sign σ is exterior, the odd global completion phase h gives h=0 in K with both strict exterior completions. The continuous max(f(C),f(D)) then crosses zero within the same connected K, giving a protected EXACT genuine triple with missing fourth strictly exterior and diagonal between λ_1 and e_*. In fact both ordered real phase levels ±π/4 occur. If σ is interior, the gate has both strict interior completions and this argument does not force a third contact. The new exterior triple is not shown essential relative to collapse, so its smaller diagonal does not contradict M_*. Three elementary Lean parity/strict-length lemmas added; topology remains paper-level.

**Current next obligation:** exploit the clopen ordering of E_2 and the two protected exterior triple levels to force essentiality in a smaller actual triple family (or use another diagonal labeling); handle selected-interior and normalized reciprocal-crosscut branches separately. All-exterior completion exchange at the minimum is eliminated, but general square-free contradiction is not established. C4/ROOT OPEN. Preserve prior routes.

## C4-G — Critical exchange odd reciprocal lens and cylinder separator

[Critical exchange odd lens barrier](../research/2026-12-14-c4-critical-exchange-odd-lens-barrier.md) uses the attained subcritical exchange minimum e_* and chooses e_*/√2<d<e_*. By minimality and the genuine/exterior normalization equivalence, a genuinely antisymmetric exterior lift l_0 exists at cutoff d and extends to the pointed disk bundle L_0. Keep the distinct full exterior lift l_1 at d_1>e_* with fixed odd symmetry sum s_0 on the minimizing K. At each exterior common-lens point Y, n=l_1(A,B)−[L_0(A,Y)−L_0(B,Y)] is an integer, and swapping anchors at the same physical Y sends n to s_0−n, flipping parity. For perpendicular completions C,D, if their two exterior loci cover K and these parity labels agree on the overlap, closed pasting gives a continuous odd {±1}-valued map on the connected invariant K, impossible. Hence either both completions are strictly interior at some chord, or both are closed-exterior with ODD lens jump J(D)−J(C). This strengthens the earlier nonzero mismatch. The invariant odd mismatch locus need not have an invariant component.

The finite signed-gap decomposition on CD gives an actual perpendicular interior crosscut UV carrying odd charge. With all cross-distances≤d, the reciprocal identity for the truly antisymmetric short lift yields an odd jump on AB, hence a charged interior crosscut A'B'⊂AB of odd reciprocal jump. Applying the identity AGAIN to the new anchors A',B',U,V gives exactly opposite odd charges on these two actual crosscuts in their OWN reciprocal lenses. Both pairs' genuine boundary arcs exit the other pair's common lens; every joining path therein meets a uniformly protected half-integer interior core. UV is strictly shorter than e_* by the fixed square clearance; A'B'≤e_* may attain equality. Neither intersection nor matched lengths/midpoints is asserted. The genuine four-side lift cycle is odd and splits into two triangle defects using a lift on UV; changing the short-lift normalization can change individual cycle defects, so no assumption of consistency across arbitrary cutoffs. The odd cycle alone does not contradict minimality.

Independently, K separates the two ordered diagonal ends of the genuine chord cylinder: the map w=exp(2πi(s+t/2)) changes sign under exchange and cannot lift on connected invariant K (a lift difference would be a constant half-integer, negated by a second swap). Thus the homotopic s-coordinate cannot lift. A path avoiding K joining annular ends would supply a simple crosscut whose complement admits a real s-lift, contradiction. Any connected exact triple continuum crossing BOTH ordered diagonal circles therefore intersects K at a genuine noncollapsed triple of length≤e_*. If no exact triple occurs on K, connectedness, the global phase gate and the prior all-exterior strict descent imply the selected sign σ is interior and both completions are strictly interior THROUGHOUT K. The ordered opposite-exterior proper-degree region U^+ from the earlier sweep construction has closure disjoint from K, so its closure cannot meet both ordered diagonal circles. The canonical forward diagonal offset t or t−1 lifts the diagonal phase relative to collapse on that closure. Hence its essential exterior triple boundary family has one-sided ordered collapse and diagonal class zero: the two genuine leg classes satisfy b=−a and the two missing-edge classes d=−c. If one missing-edge class is nonzero both are nonzero; otherwise retain the outer-extreme collapse branch. No claim that full-cylinder crossing is forced.

**Current next obligation:** exploit the mutually odd actual reciprocal crosscuts to force matching, or exclude the one-sided outer-extreme collapse geometry on the opposite-exterior degree boundary. The latter is now the necessary no-short-triple alternative for a subcritical exchange obstruction. Earlier no-subcritical-exchange and both-interior lens branches remain open. Three supporting Lean algebra/parity lemmas added; topological statements paper-level. C4/ROOT OPEN.

## C4-G — Interior-completion winding conservation and forbidden alternating returns

[Interior completion winding parity](../research/2026-12-14-c4-interior-completion-winding-parity.md) addresses the previously surviving no-short-triple branch in which both completions C,D are strictly interior on the minimum genuine exchange continuum K. The actual positively oriented A→B arc closed by B→A defines winding indices n_C,n_D about the two completions. They are constant on connected K, and swap replaces the arc with its complement and exchanges C,D. Additivity to the Jordan winding one gives n_C+n_D=1, so n_D−n_C=1−2n_C is odd. This is a genuine arc winding, independent of real lift normalizations. Polygonal paths C→D in Ω avoiding Γ and transverse to AB show that this difference is the signed sum of actual interior crosscuts of AB separating C from D (a nonseparating crosscut contributes zero and a separating one ±1). There are an ODD number of separating crosscuts at every chord in K. A continuous Schoenflies disk-coordinate path from C to D has compact interior image over K at clearance r_0>0, hence every separating crosscut has length≥2r_0 and their count≤floor(e_*/(2r_0)). Both Jordan subdomains of each such crosscut have protected inradii from the two interior completions' clearances and distances |AB|/2 to the line.

On the actual perpendicular segment C→D, signed distance starts and ends positive. Its compact genuine contact relation splits into clopen true boundary arc labels + (A→B), − (B→A); endpoints A,B cannot occur there. Localized INTEGER scalar degrees satisfy I_++I_-=0 and n_D−n_C=1+I_+, the +1 coming from the oriented straight closing segment B→A. This remains valid with infinite or tangent contacts by finite isolation of the two compact labels and center: away from the center use additivity to the complementary closed loop; at the center the isolated chord contributes +1, or use the complementary chord's −1 if the arc contact coincides with the center. Thus I_+=−2n_C and I_-=2n_C. Each arc has at least 2|n_C| genuine contacts if n_C≠0. Compactness gives uniform interior completion clearance δ>0, so all perpendicular contact pairs have lengths≤e_*−2δ<e_*.

The two ordered MIXED-label contact relations t<u on CD (earlier + later −, or earlier − later +) are compact away from the triangle boundary and invariant under (k,t,u)↦(swap k,1−u,1−t). Both localized product MOD-TWO degrees must vanish: an odd degree permits the existing invariant clopen component extraction to give a connected swap-invariant genuine noncollapsed family of strictly smaller length, contradicting e_*. For finite contacts this says both mixed order pair counts among sign-changing contacts are even, excluding the alternating four-contact pattern +−+− or its reverse. When n_C is odd, the minimal 4|n_C| sign-changing contacts would have alternating labels (each label all exits or all entries), with odd mixed pair count |n_C|(2|n_C|±1). Thus finite sign-changing count≥4|n_C|+2; at least that many distinct contacts even without finiteness. This is a concrete forbidden return pattern on the whole minimum family. Three supporting Lean arithmetic lemmas added; topology remains paper-level.

**Current next obligation:** force an odd equivariant clopen perpendicular contact-pair degree from the true return geometry, or extract a strictly shorter invariant family of the genuine separating crosscuts of AB. The zero winding label n_C=0, nonzero even labels and complex even mixed-order patterns survive. Separating crosscuts can split/merge at tangencies, so their odd pointwise count alone is not a localized degree on a compact endpoint relation; do not assume invariant connected selection. Earlier reciprocal-exterior, one-sided-collapse and no-subcritical-exchange branches remain preserved. C4/ROOT OPEN.

## C4-G — Essential leg crossings of the exchange separator and signed contact-phase localization

[Leg separator contact phase localization](../research/2026-12-14-c4-leg-separator-contact-phase-localization.md) uses the surviving no-short-triple minimum exchange continuum K, whose perpendicular completions are strictly interior throughout. The genuine ordered cylinder complement has distinct lower/upper collar components, so its canonical offset t (or t−1 in the upper component) gives a real relative lift extending by zero at coincidence for ANY compact genuine pair family avoiding K off collapse. Thus every essential leg phase crosses K, and every connected protected phase-band crossing between sufficiently small opposite offsets intersects K. On the opposite-exterior proper-degree essential triple continuum T, the original diagonal phase lifts by one-sided collapse, so the two genuine leg classes are opposite and both essential. Each leg AH or HB separately hits K. At such a witness the original center O and the outer completion T_A=A+H−O or T_B=B+H−O are strictly interior with uniform clearance δ. Original missing Q is exterior with protected clearance μ at side s∈[λ,e_*]. Thus the actual open half-diagonal OQ has a genuine contact X distinct from A,B,H; δ+μ≤s/√2, and |AX|=|BX|<s≤e_* with squared gap ≥μλ/√2. Also |HX|≤original diagonal−μ. This forces extra actual contacts even for zero winding; the two leg crossings need not occur at the same triple. The side bound holds only at the leg-crossing configurations. With fixed cyclic triple order/handedness and six winding labels, the index of the opposite-leg arc loop J_i about O at each corresponding leg crossing is the same fixed r (one of K's completion indices). Differences r−w_i or r−n_i force actual labeled arc crossings on OQ or Oi respectively. No inference that all crossings have these labels.

On the compact center-exterior locus T_0⊂T the first leg avoids K off collapse, so its essential relative phase F has a real lift h_0 there, zero at collapse. Extend h_0 to h by Tietze and set F'=F exp(−2πih), equal to one on T_0 with nonzero relative class. The class localizes to O interior; it can also be localized where both O,T_A are interior, and both opposite leg classes can be corrected simultaneously to inverse phases on the common center-exterior locus. On the compact full genuine contact relation R of X on the closed segment OQ for O∈cl Ω, the corrected phase F' pulled back retains a nonzero class RELATIVE TO R_0=pi^{-1}(T_0). Proof: a hypothetical lift r zero on R_0 gives, locally in the interior-center base, integer labels j=r−a where a is a local argument of F'. The scalar signed-distance zero degrees d_j of the clopen labeled fiber pieces are locally constant and sum to −1 (inside-to-outside). Then g=a−Σj d_j is a continuous real lift on the base independent of the argument choice. Near T_0, compactness and the prescribed zero lift on R_0 make all contact lift values small, hence j=0 with the small principal argument; g extends by zero, contradicting relative essentiality. This does not assume finite zeros or bounded sum of absolute degrees. Compact component extraction retains the prescribed relative obstruction on an actual genuine contact continuum. The relative set R_0 can contain NONCOLLAPSED configurations; no essentiality relative only to original collapse or to coincident endpoints of a projected shorter chord is inferred. Three elementary Lean length/degree-branch algebra lemmas added.

**Current next obligation:** use actual winding and return order to reconcile the prescribed boundary lift on R_0 with smaller genuine chord lifts, or extract an invariant strictly shorter contact family. Neither the odd separating-crosscut count nor the new localized obstruction alone produces a square. Preserve the earlier reciprocal exterior crosscuts, no-subcritical-exchange and nonzero winding branches. C4/ROOT OPEN; topology remains paper-level.

## C4-G — Equivariant separating-winding return transport

[Equivariant separating-winding returns](../research/2026-12-14-c4-equivariant-separating-winding-returns.md) strengthens the surviving both-interior minimum exchange continuum K. The Schoenflies disk-coordinate path from its strict interior completions C to D varies continuously over K, reverses under swap, and has a compact interior image at clearance r>0. The scalar oriented-line residual has a compact clopen zero relation restricted to segment AB (the path cannot meet either genuine endpoint). Its localized mod-two degree is one by the true winding difference n_D−n_C=1−2n_C; polygonal path approximation inside Ω justifies the winding/degree comparison without regularity assumptions. Invariant clopen chain partitions extract one connected invariant interior-witness relation B projecting onto all K, with P∈(A,B)∩Ω and |PA|,|PB|≥r. The selected witness need not itself lie on a separating crosscut.

For exterior endpoints P0,R0 whose straight segment avoids C,D, the intrinsic integer W(C,D;P0,R0) is the real angular difference of β_C/β_D along any exterior path P0→R0 minus its angular difference along the straight segment. The jointly continuous real lift of β_C/β_D on Ω²×E exists by contractibility and degree zero. W is independent of the exterior path and lift, continuous, and preserved by simultaneous reversal of endpoints and winding centers. For genuine pairs W is the difference of actual arc-plus-chord winding indices; W(C,D;A,B)=n_C−n_D is odd. Push A,B slightly exterior equivariantly on B, and use the two rays from the protected interior P to the pushed endpoints. All pair segments lie in a small convex neighborhood of AB avoiding C,D. Selecting the genuine product zeros with odd W has localized mod-two degree one by the two successive scalar exterior-label reductions and finite clopen product partition argument. Invariant clopen extraction and a Hausdorff limit as push tends to zero yield a connected invariant genuine return relation over ALL B with X∈[A,P], Y∈[P,B], 2r≤|XY|≤|AB|≤e_*, and W(C,D;X,Y) odd. Every returned segment thus contains an odd number of genuine separating crosscuts, without assuming it is itself a whole interior crosscut or that P lies in a separating component.

The returned genuine pair projection is a valid invariant exchange continuum, so minimality forces its maximum length exactly e_*. There must be a saturated configuration X=A,Y=B with |AB|=e_*. The exact remaining strictness gap is to exclude saturation at every maximal chord of an invariant returned relation; any such pointwise strictness would give a uniform reduction by compactness. The degree argument alone can return the original endpoints (e.g. a single full interior crosscut), and does not prove shortening. Two supporting Lean arithmetic lemmas added. This includes n_C=0 without assuming perpendicular boundary contacts.

**Current next obligation:** use the exterior-triple leg crossings and genuine half-diagonal extra contacts to eliminate saturation, or construct another invariant odd contact relation excluding the original endpoint pair. The prescribed noncollapse normalization gap of the preceding localized phase transfer is still open. Preserve the exterior reciprocal-crosscut and other earlier branches. C4/ROOT OPEN; topology remains paper-level.

## C4-G — Equivariant outward perpendicular transfer and finite clearance budget

[Outward perpendicular transfer](../research/2026-12-14-c4-equivariant-outward-perpendicular-transfer.md) complements the preceding inward separating-winding return that can saturate. For any compact connected swap-invariant genuine noncollapsed family K with both perpendicular completions C,D strictly interior throughout, extend their two opposite rays from the square midpoint out to a fixed radius R>diam Γ. Both scalar signed-distance residuals start strictly positive and end strictly negative, so the compact genuine product zero relation has localized mod-two degree one per fiber. It is invariant under endpoint exchange combined with exchanging the two ray parameters. Invariant clopen chain extraction gives one compact connected invariant relation projecting onto all K, with genuine perpendicular output pair X,Y on the same supporting line CD, strictly beyond C,D respectively. Thus |XY|=|AB|+|XC|+|YD|, with positive uniform increase for fixed compact K. The output midpoint need not equal the original. No first/last crossing selection and no short-distance lift are required; the output may exceed m_*.

Under square-freeness, fix λ=min initial |AB|>0. On the compact genuine chord space at length≥λ, the maximum of the two completion clearances has a positive minimum μ, since both genuine completions would be a square. Every outward step increases EVERY chord length by ≥μ, and surjection onto the input increases both the minimum and maximum lengths of the output family by ≥μ. The SAME μ applies through repeated transfers since lengths only increase. Therefore at most floor((diam Γ−M)/μ) steps can occur from an initial family with maximum M. Starting with the surviving both-interior minimum exchange family M=e_* gives e_*+μ≤diam Γ. Since the global selected gate sign must be interior, the first output family not entirely both-interior still has an interior gate h=0; connectedness forces min(f(C),f(D))=0, hence an actual protected exact triple with its missing fourth vertex STRICTLY INTERIOR. Its diagonal is at least λ+jμ after j transfers. It has a pointwise finite ancestral chain of actual perpendicular extended genuine pairs from K, not a continuous selection or a connected fiber product of all chains. Thus the all-interior branch cannot continue indefinitely. This is an upward length budget, NOT a strict reduction of the minimum e_* or a square proof.

Independently, maximize the minimum length over genuine noncollapsed invariant continua with a fixed positive cutoff small enough to include the parameter-antipodal family. Hausdorff compactness attains this dual maximum E^up. Outward transfer excludes an entirely both-interior maximizing continuum, even without square-freeness. In the square-free selected-interior case the global gate forces an exact interior-missing triple at length≥E^up. No subcritical exchange assumption is required for this dual observation; the dual maximum of minimum lengths is distinct from the prior minimum of maximum lengths. Two supporting Lean scalar lemmas added.

**Current next obligation:** exploit the actual finite perpendicular chain linking the short exchange family to the protected selected-interior triple, together with the earlier opposite-exterior leg crossings, to transfer the winding obstruction or eliminate inward saturation. Both missing signs now have actual triple witnesses in the surviving branch, but their positions, scales and phase classes are not matched. Neither a smaller essential exact triple nor a square follows. Preserve all earlier branches. C4/ROOT OPEN; topology remains paper-level.

## C4-G — Proper exterior boundary charge (return to the original exact-triple obligation)

[Opposite-exterior boundary charge](../research/2026-12-14-c4-opposite-exterior-boundary-charge.md) returns to the original odd proper-degree component U when its opposite domain is exterior. On S=cl U both finite perpendicular completions C,D belong to the closed exterior, even where the hyperbolic midpoint reaches infinity. On its entire boundary L the genuine H and missing Q are the unordered pair {C,D}. For V=A or B, F_H,V=α(H)/α(V) and F_Q,V=α_e(Q)/α(V) satisfy the exact product identity F_H,V F_Q,V=G_V|L, where G_V=α_e(C)α_e(D)/α(V)^2 extends continuously over ALL S. Extend F_H,V near L via the proper midpoint collar phase, and extend F_Q,V there by division of G_V by that extension. On every sufficiently large compact oriented subsurface W of U containing the proper central fiber, the total boundary winding of F_H,V is the same nonzero odd signed proper degree I, whereas G_V extends over W and has total boundary winding zero. Thus the total boundary winding of F_Q,V is −I for BOTH choices of V. A real lift on L would extend and principal-correct near L, forcing zero total boundary winding on sufficiently large W, contradiction. Both missing-adjacent phases therefore have ABSOLUTELY nonliftable classes on the entire proper exterior boundary, without an additional missing-edge hypothesis. This excludes the globally zero missing-edge alternative for that boundary, not for arbitrary selected or minimizing essential leg subcontinua.

Absolute contact pasting along either straight missing edge transfers this to an actual compact connected genuine chord family with no real lift at all, and maximum length strictly below max_L |AB|/√2 by compactness and the missing-vertex clearance. The minor quarter-circle route also applies separately. In the surviving no-short-triple exchange-separator branch, the original diagonal phase lifts on L, so a single component can be selected where both missing-edge phases are absolutely nonliftable. The H leg phase on that same component need not be essential. Finite protected type/label factorization retains a fixed-stratum relative missing-edge obstruction, but not necessarily the original essential leg class. These distinctions prevent a false elimination of the zero-missing-edge minimum-scale branch.

**Closing criterion, unchanged:** force an actual fourth square vertex at positive length, or obtain a strictly smaller essential family of EXACT three-contact configurations, or contradict the proper-degree component itself. A shorter genuine chord does not meet this criterion. The new result is paper-level topology, not Lean verification; no redundant scalar lemma or new extremal scale added. All previous branches remain preserved. C4/ROOT OPEN.

## C4-G — All square interpretations of a shortened chord and the overlap-cycle test

[All square interpretations contact cycle](../research/2026-12-14-c4-all-square-interpretations-contact-cycle.md) directly addresses the exact third-contact obligation. For an exterior missing-edge family at original diagonal cap M with nonliftable missing phase, choose r covering its straight genuine contacts with r<M/√2 (the strict bound is proved earlier). On the compact genuine short-contact space W of VX at length≤r, test ALL THREE squares containing the genuine chord: the diagonal square with completions P+(1±i)(R−P)/2, and the two side squares with respective completions P±i(R−P),R±i(R−P). All six candidates are distinct off collapse. If the exact-triple sublevel of diagonal≤√2r<M fails to lift, component extraction gives an actual strictly smaller essential exact triple. Otherwise its genuine relative leg lift supplies a lift on EACH of the three closed good-contact loci E_d,E_+,E_−: subtract two triple-leg lifts for the diagonal square; for a side square use −ell(R,P±iv,P) or ell(P,R±iv,R) according to which third vertex is genuine. Uniqueness within each square under square-freeness and coalescence at collapse justify continuity. This covers possible inheritance missed by the diagonal-only test; either other genuine vertex of the inward homothetic side square suffices.

On their union E the three lifts may differ by integers on actual overlaps. For every finite relatively clopen block partition of each good locus, form a finite multigraph with edge weights equal to the attained lift differences on actual block overlaps; in the relative case add a root with zero edges to collapse blocks. Integer corrections on blocks paste the lifts iff all cycle weights vanish (telescoping/path independence). Conversely any continuous lift on E yields such a finite partition by the integer correction values on each compact good locus. Thus nonliftability of E is equivalent to persistent nonzero cycle sums for EVERY finite partition, not a mismatch of arbitrary lift choices. Every nonzero cycle contains an actual protected chord where two different square interpretations have genuine completions (four distinct genuine points, two actual smaller triples); nonzero integer edge differences are bounded away from collapse uniformly because all three lifts vanish there. Four overlap shapes up to similarity/swap/reflection are diagonal+side on same or opposite half-plane, or opposite side-square completions at same or opposite anchor. No square follows from these shapes alone, and the integer weights are not yet actual arc winding indices. Graph walks are not physical paths of genuine triples.

If the combined good locus lifts, extend/principal-correct near it and use contact pasting. There is then a uniform c>0 such that EVERY admissible short path family encounters an actual genuine chord for which ALL SIX possible third square vertices have distance≥c from Γ. Otherwise its contacts lie in the lifting neighborhood. If the good locus fails to lift, the persistent overlap-cycle alternative applies (without a root for the full proper-exterior absolute obstruction). Thus either genuine smaller essential triple, uniform six-vertex gap, or persistent actual overlap cycles. At M_* the first is excluded by definition, but a strict descent from the full proper boundary's larger cap need not contradict M_*. No new extremal scale or scalar-only Lean lemma added.

**Closing criterion unchanged:** eliminate the six-candidate gap or use the true boundary winding and paired-return geometry to turn the persistent actual contact overlap cycles into a smaller essential ACTUAL triple continuum, a square, or a rigorous contradiction. A finite graph cycle alone is not C4b's protected geometric index witness. Earlier branches preserved; C4/ROOT OPEN. The new topological argument is paper-level.

## C4-G — Clamped genuine rotation and physical fixed-radius triple bridges

[Clamped rotation triple bridge](../research/2026-12-14-c4-clamped-rotation-triple-bridge.md) directly attacks third-contact inheritance on a fixed-handedness compact connected original exterior triple family K, with V,H genuine and Q=V+κi(H−V) missing. Let b be its maximal genuine straight missing-edge contact length, and choose b<r<M/√2 where M is its original diagonal cap. Sweep Y over the actual boundary relative to V using the full circle parameter, rotate by κi about V, and radially clamp the result X_r at r. At the parameter of H the output Q_r lies on VQ, and the tail Q_r→Q is exterior (no genuine contacts at distance≥r>b), constant at collapse. Thus its phase differs from the missing phase by a relative real lift. No continuous real argument of the genuine leg is needed.

The compact genuine contact relation splits into the closed unclamped part R_in (|Y−V|≤r), where V,Y,X_r are ACTUAL exact triples with diagonal≤√2r<M, and the closed clamped part R_cap (|Y−V|≥r), where the genuine chord VX_r has EXACT length r. If the smaller exact-triple sublevel fails its relative leg lift, this is a genuine smaller essential triple descent. Otherwise the lift −ell(X_r,Y,V) supplies l_in on R_in; the canonical positive boundary offset supplies u_cap on R_cap. Their overlap difference q=l_in−u_cap is integer with finite image. If every connected component of R_cap meets at most one q label, finite clopen separation extends q as a continuous integer on R_cap and pastes the two lifts. Hence if the full relation cannot lift, a SINGLE compact connected physical fixed-radius bridge meets two distinct q labels on the overlap: it contains two actual smaller exact triples as attachments, with differing branch values. Unlike the previous finite overlap graph, this bridge is an actual connected relation. It need not be path connected, or itself consist of triples.

If a lift of the full contact relation exists, Tietze extension and exterior/interior pasting give a circle map Ψ on K×S¹, equal to one at the relative sweep parameter zero. Its fiber degree n is constant on connected K. Homotopy lifting gives Ψ=exp(2πia)exp(2πint) with a continuous real a zero at t=0. Evaluate at the genuine leg phase and append the exterior tail to obtain [F_Q]=n[F_H], absolutely and relative to original collapse. Therefore if the missing phase is NOT an integer multiple of the genuine adjacent leg phase, EVERY cutoff b<r<M/√2 gives either a smaller essential actual triple or the physical fixed-radius bridge, for every allowed choice of smaller triple lift. In particular this holds when F_H lifts but F_Q does not. The phase groups are torsion-free, so [F_Q]=−[F_H]≠0 permits only n=−1. The earlier proper exterior boundary charge supplies opposite TOTAL winding, not integer independence on a fixed-handedness continuum; degree −1 remains possible. No bridge or smaller triple is claimed unconditionally.

**Closing criterion unchanged:** force actual third contact across the clamp, or contradict the permitted degree relation using the proper-degree boundary. Third-contact inheritance is automatic away from the clamp in this particular sweep, but the clamp need not consist of triples. No smaller essential triple, contradiction or square has yet been established. No new extremal scale or scalar-only Lean lemma added. Topology remains paper-level. C4/ROOT OPEN.

## C4-G — Variable-radius rotation removes reliance on the fixed-loop degree

[Variable-radius rotation obstruction](../research/2026-12-14-c4-variable-radius-rotation-obstruction.md) replaces the single clamp radius by the entire continuous sweep 0≤ρ≤r, with b<r<M/√2 as before. Evaluating the genuine rotating boundary parameter at H and varying ρ traces the straight missing edge up to the exterior tail. Thus contact pasting implies that the full compact genuine contact relation has no relative lift zero at output coincidence (or no absolute lift in the absolute case). This is independent of the earlier possible relation [F_Q]=n[F_H], including n=−1. It does NOT imply a single radius slice fails to lift.

If the smaller actual triple sublevel of diagonal≤√2r fails its relative lift, there is genuine exact-triple descent. Otherwise use that lift on unclamped contacts, which are actual exact triples, and paste it to the small principal chord lift on a sufficiently small closed radius collar ρ≤a (they agree on the overlap by uniform smallness at collapse). On the remaining cap a≤ρ≤r the genuine chord length is exactly ρ, hence its canonical forward phase lifts. Its integer difference from the prescribed lift on the overlap has finite image. If every connected cap component met at most one label, finite clopen separation would extend the integer labels and give a forbidden global lift. Hence a single connected physical cap bridge meets two different prescribed branches, without any integer-independence premise. Throughout the bridge V,X,Y are actual distinct genuine right-angle contacts with 0<a≤|VX|=ρ≤r and |VX|≤|VY|, retaining fixed true cyclic order and three actual winding labels. Attachments may be two smaller exact triples, one triple and one collar point, or two collar points with opposite canonical branches 0,−1. In the first case both exact-triple attachments share the actual winding labels, but need not be connected within the equal-leg space. The other cases do not establish two triple attachments. Longer leg VY need not be short. If collar-only bridges occur for arbitrarily small a, Hausdorff limits give an essential genuine SHORT CHORD family by opposite offset approaches at collapse, not an essential exact triple.

A simple rotating-circle model with a genuine contact at relative parameter 1/4 and a real contact argument −1/4+j shows that pasted loop degree can equal any integer j; it is not automatically the positive planar winding of the rotation. The model has squares and is not a counterexample to the square-free hypothesis or a realization of the original size cutoff. It rules out relying on planar rotation orientation alone to exclude n=−1.

**Closing criterion unchanged:** force essentiality on the equal-leg exact-triple attachments, exclude the mixed/collar escapes by actual winding geometry, or obtain a genuine fourth vertex. The radius sweep removes reliance on the fixed-loop integer relation but does not remove unequal-leg bridges or prove descent. No redundant scalar lemma or auxiliary scale added. Topology remains paper-level; C4/ROOT OPEN.

## C4-G — Two genuine boundary cuts force actual collapse excursions

[Two-cut collapse excursion](../research/2026-12-14-c4-two-cut-collapse-excursion.md) retains both other genuine original vertices H,B on the physical straight missing-edge contact relation R of X on VQ. The original missing phase implies G=α(X)/α(V) has no relative lift zero on ORIGINAL collapse (absolute version also applies). Away from original collapse H,B are distinct from V,X, including noncollapsed X=V contacts. Both cut lifts l_H=τ(H,X)−τ(H,V), l_B=τ(B,X)−τ(B,V) are continuous real arguments of G in (−1,1), zero at X=V. A remote genuine cut point thus cannot by itself cause a relative lifting obstruction. With fixed original cyclic type let U,W be H,B in their forward order from V. Split R off original collapse into the relatively clopen middle sector X on the positive arc U→W avoiding V, and outside sector including X=V. The corresponding phase factors equal G on their own sectors and 1 elsewhere; at least one remains relatively nonliftable.

If the middle factor is essential, compact component extraction yields one connected component of its closure carrying the obstruction. On that same component the canonical forward offset u of X from V must approach BOTH 0 and 1 at original collapse (otherwise u or u−1 extends by zero). The fixed cyclic order V,U,X,W then forces U onto the shrinking arc V→X in the first sequence and W onto the shrinking arc X→V in the second. Thus opposite original cut vertices are actual overshoots on the shrinking arcs, each farther from V than the shorter contact X. If the outside factor is essential, the two cut lifts agree there. Their common value must fail to tend to zero along a sequence at original collapse; after a subsequence it tends to +1 or −1. The canonical cut formula then places BOTH H and B on one shrinking parameter arc between V,X. Its diameter is at least √2|VQ|>√2|VX|. These are actual prescribed arc orders and genuine excursions, not abstract integer lift mismatches; no conclusion of unbounded diameter ratio, comparable collapse scales or winding contradiction.

On the full variable-radius right-angle relation, cutting at the longer genuine leg point Y similarly gives a continuous real argument even at X=V whenever Y≠V. If the full relative lift is impossible, a sequence with both legs collapsing and Y on the shrinking parameter arc between V,X is necessary (otherwise the cut lift extends by zero at full collapse). This excludes attributing the obstruction solely to a remote third point, but does not remove every mixed/collar bridge label of the previously prescribed smaller exact-triple lift. No equal-leg inheritance follows yet.

**Closing criterion unchanged:** apply the actual paired-cap/winding constraints to these prescribed shrinking excursions and prove smaller essential exact-triple descent or fourth genuine square contact. The finite diameter ratio and explicit order alone are not a contradiction. Earlier branches preserved; no new auxiliary scale or scalar-only Lean lemma added. Topology remains paper-level; C4/ROOT OPEN.

## C4-G — Middle-sector actual shrinking winding and crossed-return parity

[Middle-sector forced genuine winding](../research/2026-12-14-c4-middle-sector-forced-genuine-winding.md) checks the actual winding hypotheses of the preceding two-cut overshoot result. Normalize V=(0,0), H=(1,0), B=(1,κ), Q=(0,κ), X=(0,κt) with 0<t<1. In the essential middle sector the actual cyclic order is V,U,X,W with {U,W}={H,B}. The oriented determinants of the genuine subtriangles (V,U,X) and (V,X,W) have opposite signs κt and −κt. One is therefore geometrically reversed relative to its positive boundary order, and its true three arc-plus-chord indices sum to one. Finite phase-factor refinement by its winding vector preserves essentiality on one compact connected contact continuum, with the same reversed triangle and fixed nonzero index label. The canonical offset u of X from V approaches both 0 and 1 at original collapse. In these two sequences the selected retained vertex U or W is the local parameter middle vertex in one and is not the middle in the other. Thus any fixed nonzero index of the selected subtriangle must occur on a genuinely shrinking opposite arc on at least one sequence, about an actual nearby genuine anchor. This gives the genuine winding premise even when the ORIGINAL square triple and missing-vertex index vectors vanish. It does not prove a paired winding at common comparable scales or the final C4-A matching implication.

For J_0=(V,U,W), J_1=(V,U,X), J_2=(V,X,W), the genuine indices at V obey n_V^0=n_V^1+n_V^2, because splitting the original arc U→W at X changes the closing 1-cycle by a triangle whose convex hull avoids V. If n_V^0=0 and one new index at V is nonzero, the two genuine arcs U→X and X→W have opposite nonzero winding about the SAME genuine anchor V. Slight trimming at their common X gives disjoint compact actual supports preserving the indices. Both shrink on a collapse sequence if its long complementary gap is neither of these two arcs, which is not automatic. A nonzero new index at V is also not automatic (the reversed triangle's index may occur at another anchor).

Independently, for disjoint compact genuine return arcs I=A→B and J=C→D whose straight closing chords cross transversely, the actual index differences satisfy (ind(I+[B,A],D)−ind(I+[B,A],C))+(ind(J+[D,C],B)−ind(J+[D,C],A))≡1 mod 2. Approximate the two arcs in disjoint neighborhoods by transverse polygonal paths preserving the four indices. Their closed-loop mod-two intersection is zero, so if their two arc/other-chord intersection parities are x,y, then x+y+1=0. The two winding differences are x+1 and y+1, giving the identity. This forces an odd winding difference about actual opposite endpoints whenever crossed returns occur, and a shrinking genuine winding witness if both return arcs shrink. It does not guarantee both wound arcs or crossed short returns in every collapse order.

**Closing criterion unchanged:** use these certified actual winding labels in the earlier paired-cap geometry, or eliminate the outside-sector pure overshoot (which can follow the geometric convex order). Neither the new reversed triangle nor the paired winding is an essential smaller exact square triple; the equal-leg and fourth-contact implications remain open. No new extremal scale or scalar-only Lean lemma added. Topology remains paper-level. C4/ROOT OPEN.

## C4-G — Exact ellipse countermodel blocks the local outside-sector shortcut

[Outside-sector ellipse countermodel](../research/2026-12-14-c4-outside-sector-ellipse-countermodel.md) rules out a local implication rather than claiming a new global proof. The ellipse x²−xy/2+y²−x−y/2=0, restricted to its connected arc x≥0, contains V=(0,0), H=(1,0), B=(1,1), Z=(1/2,1), Y=(1/5,4/5), X=(0,1/2) in that positive order. The missing square vertex Q=(0,1) is exterior to the full ellipse. Both strict missing-edge returns X,Z and the perpendicular-diagonal return Y are present. All six original genuine-anchor and missing-vertex winding indices are zero for the full ellipse, by convexity. The retained excursion contains both H,B between V,X, with diameter/chord ratio≥2√2. Nevertheless the entire retained ARC is square-free: in centered coordinates the quadratic matrix is positive definite; the opposite-square-vertex equations force the square center to coincide with the ellipse center (3/5,2/5), and the quarter-turn equations force the half-diagonal coordinates a,b to satisfy ab=0 and a²+b²=2/5. The unique full-ellipse square has a vertex at x=3/5−√(2/5)<0, which is excluded. Submitted the exact algebraic exclusion as c4g_ellipse_excursion_no_square in ConstraintSpace.lean; CI status not yet verified.

**Failed local shortcut:** outside-sector convex order + finite overshoot + zero winding + actual returns on BOTH missing edges and the missing diagonal do NOT force a square within the excursion. The full ellipse has a square, and the example does not realize the global essential phase or a fixed globally square-free Jordan curve. Therefore it is not a counterexample to the conjecture or to the full inherited C4 premises. The actual global essential phase and complementary boundary must be used to go beyond the local constraints. Middle-sector forced genuine winding remains intact. Do not repeatedly try this false local implication. Next target: transfer the obstruction through the actual complementary arc or the globally connected phase family, rather than local finite contact matching alone. C4/ROOT OPEN.

## R4 — User's moving-center / moving-curve four-pin route

[Moving-center four-pin degree](../research/2026-12-14-moving-center-four-pin-degree.md) is a separate route, preserving the C4 branches. Fix the square vertices at ±(1,0), ±(0,1) and normalize Γ'=R_{−θ}(Γ−O)/r, or equivalently move/rotate/expand the four equal pins O±ru,O±rJu with r>0. The center O is free in the plane; no fixed intrinsic center or interior-center restriction. Choose a continuous defining f equal to −|z|² far outside, positive in Ω, negative outside, zero exactly on Γ. For a_j=f(P_j) use A=a1−a3, B=a2−a4, physical vector D=Au+BJu, C=a1+a3−a2−a4, common mean m. Balance D=C=0 means all four values equal. The square requires additionally m=0.

Under the quarter-turn D is invariant and C reverses sign. Thus (D,C) is a section of the rank-three bundle over the center disk times orientation circle modulo π/2, with two trivial coordinates and one sign-twisted line. At sufficiently large center radius D=−4rO on the boundary. Homotope f to −|z|² and then perturb the reference third coordinate to cos(2θ), a section with one simple orientation zero. The reference has exactly one transverse zero; standard relative mod-two section index gives total balance index ONE for every positive r. A direct alternative existence proof splits the odd plane D-zero degree by sign C and uses the quarter-turn exchange. On any finite positive radius interval, localized indices of clopen pieces of the compact balance relation are constant; nested odd clopen chain blocks extract a single compact connected balance family projecting onto the entire interval. At r>diam Γ/2 all balanced common values m are negative. A positive value on the same connected family would force an actual square by continuity, but positivity on that component is not established.

For the interior defining function f=1−|φ|² with a Riemann map φ:Ω→unit disk, p=φ^{-1}(0) is the sole critical point and its Hessian is negative scalar. On a small fixed interior center disk around p, D/(2r)→∇f uniformly and D is strictly inward on its boundary for small r. Homotope locally to (−4r|φ'(p)|²(O−p),cos(2θ)); the local positive balance index is ONE. If Γ is square-free, positive/negative balance subsets are clopen on every positive radius interval, their indices constant. Since sufficiently large r has no positive balance, the TOTAL positive index is ZERO for every r. The local odd positive index at small r must be canceled by another odd positive subset outside the center disk. As r→0 its centers necessarily approach Γ (otherwise D/(2r)→∇f≠0 at an interior limiting center), with common positive level tending zero. This is the exact remaining near-boundary compensation/noncollapse obstacle. Balance existence and finite-interval continuation are unconditional paper-level results; no square or Lean verification of the topology asserted.

**R4 next target:** exclude the compensating positive index near Γ, or force a connected balance component to cross m=0 at positive r. The existing C4 winding/clearance work may help control that degeneration; no bridge yet proved. Preserve C4 and all earlier branches. ROOT OPEN.

## R4 — Quarter-turn group algebra and actual adjacent contacts

[Quarter-turn group algebra](../research/2026-12-14-r4-quarter-turn-group-algebra.md) formalizes the user's abstract-algebra suggestion. Every nondegenerate unordered square is the C4 orbit O+{v,iv,−v,−iv}, equivalently the four roots of (z−O)^4=w with w=v^4≠0. The invariant w removes equivalent quarter-turn orientations; its zero is precisely collapse. A distinguished fourth root cannot be selected globally around w=0. The four defining-function values decompose into the trivial mean m, two-dimensional opposite imbalance (A,B), and alternating imbalance C. A quarter-turn sends (A,B)→(B,−A), C→−C, leaving m and v(A+iB) invariant. This recovers the twisted bundle underlying the earlier odd balance index; the mean m=0 remains the missing equation.

For EVERY prescribed O∈Ω, the actual boundaries Γ and O+i(Γ−O) intersect. Their interiors both contain O and have equal area. Disjoint boundaries would imply strict nesting and a positive-area open difference, contradiction (no assumption of boundary area zero). Thus an adjacent pair O+v,O+iv of genuine pins exists at radius≥dist(O,Γ)>0. If Γ has half-turn symmetry about O, the other two pins are genuine as well, proving square existence for all centrally symmetric Jordan curves without star-shapedness. Its symmetry center is interior by Brouwer on the closed Jordan disk and the fact that an orientation-preserving circle involution with a fixed point is identity. This is a special case, not a general proof or novelty claim. For quadratic ellipse f=1−(z−c)^T T(z−c), T=[[a,b],[b,d]] positive definite, balance forces O=c, rotation solves (a−d)cos2θ+2b sin2θ=0, and radius squared is 2/tr(T). No such quadratic assumption on Γ in general.

**R4 next target:** on the actual adjacent-contact relation force simultaneous vanishing of the two opposite contact defects, or exclude the compensating positive near-boundary index from the earlier R4 theorem. Symmetry averaging changes the boundary and cannot establish exact contacts on Γ. All results paper-level, earlier C4 branches preserved. ROOT OPEN.

## R4 — Contradiction forces a connected central-to-boundary collapse bridge

[Central-to-boundary bridge](../research/2026-12-14-r4-contradiction-central-boundary-bridge.md) develops the user's existential contradiction formulation. Assume no nondegenerate square. Compactify the positive balanced zero relation of the R4 defining function f=1−|φ|² in Ω by taking its closure at r=0, retaining the orientation circle. Any zero-radius limiting center is either the unique interior critical point p=φ⁻¹(0) or a point of Γ, by uniform D/(2r)→∇f on compact interior subsets. The two compact collapse types are disjoint. If no connected component met both, compact clopen separation would isolate the central collapse subset from the boundary collapse subset. The localized index of that clopen piece is ONE at small positive r (by the previous isolated central positive index) and ZERO at r>diam Γ/2, where no positive balanced square exists. Index constancy at all positive radii contradicts this. Hence one compact connected positive balance continuum joins central collapse to boundary collapse. For any 0<a<b<dist(p,Γ) it contains a connected crossing of the center-distance band a≤|O−p|≤b, protected from r=0 and m=0 by compactness. This is an actual positive-radius interior portion, not merely separate odd index contributions at unrelated centers. The entire bridge can nevertheless return to r=0; it need not be a path or graph over radius.

A conformal estimate restricts the boundary end. For interior center O with |φ(O)|≥1/2, d=dist(O,Γ), normalize h(ζ)=[φ(O+dζ)−φ(O)]/[dφ'(O)]. Koebe growth and Cauchy estimates give |h(ζ)−ζ|≤9|ζ|² for |ζ|≤1/128, and Schwarz-Pick gives |dφ'(O)|≤1. If 0<r≤d/128, one of the two opposite pin pairs has squared-modulus difference with leading magnitude ≥√2|dφ'(O)|(r/d), while the total error is ≤40|dφ'(O)|(r/d)². Thus balance is impossible. Properness gives |φ(O)|≥1/2 near Γ; an exterior center with interior pins already has distance≤r. Consequently the boundary-collapse end satisfies dist(O,Γ)≤128r and all four pin distances≤129r. This is scale comparability in one direction, not o(r) clearance or a positive lower bound for r at the boundary.

**Exact R4 contradiction target:** rule out the connected positive central-to-boundary bridge or its scale-controlled collapse on the actual Γ. No enumeration of centers/angles, no new extremal scale, and no auxiliary scalar-only Lean result. The connected bridge is forced by square-freeness, but its impossibility has not been established. Topology and conformal argument paper-level. All C4 work preserved; ROOT OPEN.

## R4 — Interface to the existing nested-cap theorem

[Nested-cap bridge interface](../research/2026-12-14-r4-nested-cap-bridge-interface.md) reopens the actual nested-caps, relative-caps, paired-winding and cap-depth sources in response to the user's nesting suggestion. The old theorem requires nonvanishing signed-action concentration and high common winding on paired genuine flanks; it has angular and nested-cap alternatives. The cap disks have genuine boundary arcs outside a common seam and trap an actual flank endpoint. They are not known to surround the R4 boundary end. NestedCap.lean checks finite estimates, not global noncollapse.

In the R4 compact connected central-to-boundary bridge K under square-freeness, take a component K0 of K minus the boundary-collapse set containing a central collapsed point. Boundary bumping gives an actual limit in the boundary-collapse set, with center P and positive-radius configurations of K0 whose four pins converge to P. This avoids following a zero-radius boundary component to an unrelated point. K0 is connected and its pins lie strictly in Ω, also at central collapse. For any sufficiently small conformal crosscut J cutting off a cap U attached to P and excluding p, signed distance to J (positive on the cap side) has four continuous permutation-invariant ordered pin values. All are negative at central collapse, positive near P, hence each crosses zero at positive radius. At a zero of the mean of the two middle ordered values, either two distinct pins hit J simultaneously, giving r≤diam(J)/√2≤length(J)/√2 for finite length, or exactly two pins are strictly inside and two strictly outside, giving r≤diam(U)/√2. Orthogonal circular crosscuts in the disk chart meet each concentric level in at most two points; the two inside pins are consecutive on the actual level arc. If they are opposite square vertices, the level cyclic order is nonconvex and a reversed subtriangle has nonzero genuine level winding. Transfer of this witness to the original Γ is not automatic.

Conditionally align an actual old nested-cap stack U_1⊃...⊃U_N with p outside U_1 and P strictly inside U_N. The same ordered-value argument applies to signed distances to each full cap boundary. Positive pins cannot touch its genuine Γ part, so every occupancy threshold is attained through the common seam E=B(q,δ) at positive radius. Each disk has either a two-pin seam contact with r≤√2δ, or a strict 2/2 split. At a cutoff r0>√2δ, each threshold has exactly one seam pin; the four distinct occupancy types occur, without asserting a chronological path. Multiplicity cannot be converted into variation by simply counting caps, since one pin in the seam can meet several bases. No application of the old genuine chord cap-depth theorem to interior pins.

**Remaining nesting obligation:** localize an actual high-winding nested stack at a boundary end of K0 and exclude sequential entry / simultaneous small-radius seam occupation using the common-level square constraint. Alternatively derive a protected lower radius at a forced double seam crossing. The unconditional conformal-cap crossing theorem and conditional old-cap interface sharpen the test, but the old nesting theorem does not yet contradict the bridge. No extra extremal scale or scalar-only Lean lemma; topology paper-level. C4 and ROOT OPEN.

## R4 — Audit of previous constraints on the actual collapse family

[Existing constraint compatibility](../research/2026-12-14-r4-existing-constraint-compatibility.md) identifies K05 as exactly the fourth-power square invariant in R4, with collision of two different original unordered chords equivalent to a square. K06 and uniform conformal approximation give μΓ(√2r0)≤ε(s)=max|F(se^{it})−F(e^{it})| for any balanced level square of radius r≥r0; hence sufficiently high levels exclude all protected radii under square-freeness. Existing MovingCurveExtraction.lean is conditional on noncollapse. K03 null area does not exclude a thin balance relation.

The previous good-scale-window bounded-turning proof applies directly to the SAME actual R4 boundary-collapse sequence, since all four conformal arguments lie in a shrinking interval. In any linear order of four square vertices a contiguous block has geometrically adjacent endpoints and contains a diagonal pair. Its genuine level arc has diameter/chord ratio≥√2. Consequently every R4 boundary end has arbitrarily small genuine interior-level arcs violating every local uniform turning bound K<√2. A uniform bound K<√2 on actual conformal levels near an endpoint excludes collapse there; if available locally at every boundary point it proves existence by the bridge contradiction. This is a conditional criterion, not a general property. For the corresponding original boundary arc with turning bound K<√2 the estimate (2−√2K)r≤2(K+1)ε(s) shows the relative approximation error cannot be o(r) on that sequence. Finite overshoot is not high winding.

K08–K11 use the right conformal framework and allow concentration along prescribed depths but not necessarily at the R4 collapse point. K12/K16 and K13 require actual high-winding and common-scale hypotheses; K07/K14/K15 supply constraints at protected cutoffs, not an uncontrolled shrinking radius. **Priority:** use K05/K06, the forced connected bridge and this actual level-turning obstruction, seeking exclusion of every possible boundary end or a protected chord-map collision. The old nesting witnesses must be matched spatially and at compatible scales; sequential entry remains open. No full contradiction, no new scalar-only Lean result. Paper-level, C4 and ROOT OPEN.

## C4-G — Main route resumed: physical opposite degree and signed midpoint half-incidence

[Physical opposite degree and half-diagonal alternative](../research/2026-12-14-c4-physical-opposite-degree-and-half-diagonal.md) returns to C4-G, with R4 preserved as an aside at the user's request. In the selected-interior/opposite-exterior proper odd-degree component U, choose the exterior disk chart ψ sending infinity to zero. For the two finite exterior completions C,D on S=closure U, ψ(C)+ψ(D) has the same nonzero odd INTEGER index I as the hyperbolic midpoint at infinity (interpolate its strictly increasing radial Klein weights; compact zero fiber). It never vanishes on L=S\U: one term has unit modulus, the other strictly smaller, or both coincide at collapse. For any p∈Ω, homotope its unit directions to β_p^ε, β_p(Z)=(Z−p)/|Z−p|, with ε the degree sign of ψ on Γ, using the jointly continuous lift of their quotient. Simultaneously replace the weights |ψ(Z)| by w(Z)=1/(1+dist(Z,Γ)). The genuine H term on L always has weight one versus the strictly smaller Q term, so no boundary zero. Thus the physical sum G_p=w(C)β_p(C)^ε+w(D)β_p(D)^ε has the SAME integer index I. Its zeros are precisely p∈(C,D) and dist(C,Γ)=dist(D,Γ)>0, at one fixed odd-π real completion-phase level of U. Compact clopen degree transport yields a connected component over every compact connected interior target region; exhaustion yields a compact connected relation over the closed Jordan disk, with actual protected interior witnesses. The earlier selected gate and opposite gate now both have physical segment incidence, although the opposite segment endpoints are not genuine.

For p outside M(L), M=(C+D)/2, let J_p be the ordinary integer midpoint index of M-p on U. Homotope the physical weights separately to |Z−p| and 1/|Z−p|, keeping the same unit directions. The two final zero fibers are M=p and their integer indices are εJ_p and −εJ_p, respectively (the inverse weight sum is the conjugate of (C+D−2p)/((C−p)(D−p)) for ε=+1). Nonzero complex multiplication preserves degree; conjugation reverses. As I≠0, at least one homotopy must acquire a boundary zero. If J_p is even, BOTH must. On L a boundary zero is a genuine exact triple, and opposite directions place p in (H,Q). The plus weight equality forces |H−p|<|Q−p|, hence p∈(H,M); inverse forces p∈(M,Q). At p∈M(L) an exact triple is already centered there. Consequently every interior p is on the missing diagonal of an actual triple in the SAME proper boundary, with two distinct open half witnesses if J_p is even and no boundary triple is centered there. If J_p is odd there is a centered opposite-exterior two-contact configuration in U as well as at least one boundary half witness. At the Q-side witness |AB|>2(dist(p,Γ)+dist(Q,Γ)), a protected positive scale. These witnesses need not coincide in center, scale or winding labels.

**Main C4 priority:** exploit these physical gate and signed midpoint alternatives to force a fourth genuine contact or an essential smaller exact triple, or contradict the original proper degree. Do not infer J_p=0 without proof, or count an odd midpoint index as an actual square. The opposite-interior branch remains separate. This is paper-level topology, no redundant scalar Lean lemma, no C4/ROOT closure. R4 remains separate and all earlier branches are preserved.

## C4-G — Global fourth-contact charge and connected crossed-diagonal transport

[Global fourth-contact degree](../research/2026-12-14-c4-global-fourth-contact-degree.md) resumes the user's principal objective using actual extra contacts. On the SAME full opposite-exterior proper boundary L, the genuine H phase relative to A has total boundary winding I, and missing Q phase relative to A has −I. Their quotient α_e(Q)/α(H) has charge −2I≠0 and no absolute lift. Contact pasting along the full missing diagonal H→Q transfers this to the genuine contact phase α(X)/α(H) on the full compact relation. Take the closure R* of actual X≠H contacts; a relative lift zero at X=H there would paste with zero on the trivial H section to give a forbidden full lift. Component extraction therefore yields ONE compact connected essential K4 of actual four-distinct-genuine-contact configurations off its coincidence subset, with HX perpendicular to AB and max|HX|<max_L|AB| by compact strict clearance. Unlike the earlier four-contact result this uses no all-zero winding premise. The cut at A supplies a lift off original triple collapse, so K4 must contain original collapse, though its own trivial-contact subset can also include noncollapsed original triples. The HX phase is essential relative to its own coincidence, not merely an obstruction on a prescribed noncollapsed bad set.

Apply existing relative phase localization to H,X on K4. For EVERY compact connected interior region P, one compact connected actual four-contact incidence component covers P with p∈(H,X), X∈(H,Q), 2dist(P,Γ)≤|HX|<|AB|, and |AB|−|HX|=|XQ|≥μΓ(√2dist(P,Γ))>0. This is genuine perpendicular shorter-diagonal coverage on the original curve, not coverage by a missing segment. It does not force X beyond the original center.

Upgrade the physical signed midpoint half-incidence theorem: on compact connected P disjoint from M(L), J_p is constant. For either of the two weight homotopies whose integer endpoint indices differ, its boundary zero relation on L×P×[0,1] has a single connected component projecting onto all P. To prove this without assuming L a manifold, localize signed two-dimensional zero degree on the cylinders ∂W×[0,1] for large compact oriented exhaustion subsurfaces W of U. Clopen pieces of the boundary zero relation isolate all sufficiently near-boundary zeros by compactness. The localized degrees are independent of sufficiently large W by the oriented zero-set cobordism in (W_b\int W_a)×[0,1] (generic transverse approximation, selected compact one-dimensional zero set, no end-time zeros). They are locally constant in p, additive on clopen partitions, and vanish for a piece missing a fiber. Total equals the nonzero difference of the endpoint indices; nested clopen refinement gives a connected universal component. For even J_p both homotopies have nonzero mismatch. Whenever the inverse-weight mismatch is nonzero, its component lies on the actual Q-side half p∈(M,Q). Apply the existing odd scalar contact degree on p→Q over that SAME connected component; get one connected genuine four-contact relation covering P, with M∈(H,X), p∈(M,X), AB and HX genuinely crossing perpendicularly, |HX|<|AB|, |AX|=|BX|<|AH|. This is protected at positive scale. It is not asserted essential relative to collapse or identical with K4. The H-side component and Q-side component may differ; no continuation through M(L) claimed.

**Main closing target:** on the actual K4 the shorter square has diagonal HX and homothetic completions A'=H+t(A−H), B'=H+t(B−H), t=|HX|/|AB|∈(0,1). If both become genuine at a nontrivial configuration, this is an actual square. If the locus where either is genuine retains the HX relative obstruction, the previous smaller-triple lift subtraction gives an essential actual triple of smaller cap than max_L|AB|. This is not automatically descent below the global M_* (which need not equal the full L cap). Need force completion inheritance using the nonzero global charge and connected crossed-contact relation, or contradict the original proper degree. The local ellipse/polygon countermodels remain valid; no conclusion from mere local fourth contact. Opposite-interior branch separate. Topology paper-level; no redundant scalar Lean lemma or C4/ROOT closure. R4 kept as aside.

## C4-G — Homothetic completion branch bridge and separator exclusion

[Homothetic completion branch bridge](../research/2026-12-14-c4-homothetic-completion-branch-bridge.md) tackles the actual missing completions P=A', R=B' of HX on the essential K4. Put b=max|HX|<M=max_L|AB|. Failure of the relative leg lift on the whole exact-triple sublevel <=b is already strict essential triple descent below M. Otherwise its lift ell gives a SINGLE normalized phase lift ell_E=ell(H,X,Y)−ell(X,H,Y) on E={P or R genuine}, with unique genuine Y off X=H and continuous coalescence there. Extend/principal-correct to ell_N on a neighborhood of E; let g=min(dist(P,Γ),dist(R,Γ)). For every sufficiently small c>0 the set g<=c carries ell_N. Each of the four fixed sign sectors with g>=c is compact and |HX|>=√2c. On its overlap g=c, q=ell_N−u(H,X) is a bounded integer label. If every component met at most one label, finite clopen extension would paste u+j to ell_N and lift all K4, contradiction. Hence a SINGLE compact connected four-contact bridge B_c with both homothetic completions at clearance>=c in one fixed sign sector meets two different prescribed labels. Taking c→0, fixed signs and fixed two labels, gives a compact connected limit with two attachments on E. Either both are actual noncollapsed smaller exact triples, one is such a triple and the other HX coincidence, or both are HX coincidences with opposite forward-offset approaches and labels 0,−1. Only the last case directly gives an essential limiting CHORD continuum (via principal-corrected lift and endpoint difference); the other cases do not yet give essential exact triples. HX coincidence need not be original triple collapse.

In the earlier no-exact-triple minimum-exchange branch, the actual compact ordered separator K_ex has both perpendicular completions strictly interior. Any B_c with at least one strictly exterior homothetic completion avoids K_ex under the genuine projection (H,X). In the two-coincidence limit its connected images would meet both end collars, impossible by separation. Thus the two-collapse escape is excluded in (+,−),(−,+),(−,−) **conditional on that separator**. The both-interior case and mixed/exact attachment bridges remain. This narrows the actual completion-inheritance obstruction, not a proof of it. No fourth square vertex or essential smaller exact triple obtained; no inference that b<M_*. R4 independent, no new scalar-only Lean, topology paper-level. C4/ROOT OPEN.

## C4-G — Connected interior-missing exact triple ladder from the both-interior bridge

[Interior triple ladder](../research/2026-12-14-c4-interior-triple-ladder-from-homothetic-bridge.md) attacks the remaining both-interior two-coincidence sector of the homothetic completion bridge. Under the earlier no-exact-triple exchange-separator premise, the connected projected bridges must meet K_ex, so their global completion phase is in the CENTRAL both-interior interval |h|<π/4; the noncentral both-interior intervals are excluded too. At least one of the two marked HX-collapse approaches is original-triple collapse: the constant indicator of A on the open forward H→X arc places A on the shrinking arc at one mark, hence |AH|=|AB|/√2→0.

At that mark choose the order (A0,B0) of the original diagonal with offset v approaching the same cylinder end as u=τ(H,X), and δ=τ(H,A0)+n→0 for a fixed n∈{0,−1}. On each connected protected bridge B_j interpolate genuine chord parameters by first endpoint phase α(H)exp(2πisδ) and forward displacement (1−s)u+sv. These are actual noncoincident genuine pairs on Γ, from HX (both completions inside) to A0B0 (one genuine and one exterior completion). The scalar min of the two signed completion distances has endpoint signs +,−, so a connected odd zero-degree transport gives one compact connected genuine exact interior-missing triple family T_j covering B_j. In the central sector one can instead use π/4−|h| for the first central phase boundary. At the selected original-collapse mark the entire interpolation collapses uniformly; at a middle fiber u=1/2 the original diagonal length is bounded below, so both endpoint offsets u,v and every interpolated offset stay in a fixed compact subinterval of (0,1). Hence T_j also has a protected positive diagonal ≥λ0. Hausdorff extraction yields one compact connected actual interior-missing triple ladder from the SAME original collapse point to protected scale, containing every intervening length. Every interior-missing triple has global diagonal cap D_int=max(D/2,D−μΓ(D/(2√2)))<D=diam Γ: for length ≥D/2 extend the genuine-completion→interior-missing-completion ray past the latter to a genuine boundary exit. This is below D, NOT necessarily below the original M or M_*; intermediate genuine boundary pairs may exceed b.

If both marked endpoints are original collapse, do the interpolation twice to shrink at the two respective offset ends. This gives two ordered actual interior-missing triple banks with respective collapse offsets 0 and 1. If their Hausdorff limits share a noncollapsed ORDERED triple, their union has no relative diagonal lift: a hypothetical lift extends/principal-corrects near the union, differs from the canonical offset by constants 0 and −1 on the two connected approximating banks, impossible at a common protected limit. The standard two-leg lift subtraction then gives a genuinely essential exact-triple family at cap ≤D_int. Matching and a cap below M or M_* have NOT been proved. If only one mark is original collapse the second bank is not assured. The new connected ladder is not itself claimed essential. **Priority:** match actual ordered triples across the two banks or compare the single available bank with the exterior proper-boundary family, retaining a strict physical length cap. Mixed/exact attachment branches remain. C4/ROOT OPEN, topology paper-level; R4 separate.

## C4-G — Opposed contracting rotations and protected triples at every anchor

[Anchored opposed-contraction obstruction](../research/2026-12-14-c4-anchored-opposed-contraction-obstruction.md) gives a new unconditional Jordan-domain lemma. At any P∈Γ the square completion similarities S_±(z)=P+(1±i)(z−P)/2 cannot BOTH send all Γ into the closed Jordan interior. Otherwise Jordan separation implies S_±(Ω)⊂Ω. A continuous real argument a of z−P on simply connected Ω then has constant increments 1/8+m and −1/8+n under the two similarities (turns, m,n∈ℤ). But S_+^4=S_-^4, forcing 4(n−m)=1, impossible. Hence every P admits an actual anchored chord with a STRICTLY exterior completion; compactness gives one uniform positive exterior clearance ε on this fixed Γ. The finite function-iterate/cocycle contradiction is now in Lean as c4g_opposed_contractions_no_lift, pending CI. Jordan-domain inclusion and argument lift remain paper-level.

In the existing no-exact-triple exchange-separator branch, K_ex meets every anchor fiber and has both completions at uniform interior clearance δ>0. Interpolate the other genuine endpoint at fixed P between its interior witness and the new exterior witness. Both offsets are uniformly separated from 0,1, so the entire interpolation has length≥λ>0, uniform on Γ. The signed minimum completion residual crosses zero, forcing an actual interior-missing exact triple incident to EVERY P with diagonal in [λ,D_int] and missing clearance ≥μΓ(λ/√2), where D_int<D as previously established. Local odd-degree transport on small boundary arcs gives connected protected ordered triple banks covering each such arc; a finite cover of Γ follows, not one globally connected bank or matching on overlaps. Using π/4−|h| localizes to actual central exit levels.

For the previous two-original-collapse bridge with same original diagonal offset end at both marks, use a two-stage genuine interpolation: first keep H fixed and interpolate the other endpoint's offset u→v, then move H→A0 keeping v fixed. At the matching mark all chords shrink uniformly in length. At the mismatched mark the first stage sweeps the whole anchored fiber at its collapse point P. The contraction lemma plus K_ex now forces a protected actual interior-missing triple in a fixed interior subinterval of that sweep, persisting on nearby anchor/offset-range configurations. The globally extracted odd exit component may still select another near-collapse zero, so matching the two banks is not automatic. **Priority:** transfer this protected local exit degree to the same global branch with opposite attachments, and retain a cap below M or M_*. No strict essential triple descent or square claimed. R4 separate; ROOT/C4 OPEN.

## C4-G — Essential interior-missing exact triples by full phase-band charge transfer

[Signed phase-band transfer](../research/2026-12-14-c4-signed-phase-band-essential-interior-transfer.md) bypasses individual bank matching. In the selected-interior/opposite-exterior branch, the full h>0 ordered exterior region is the disjoint union of bands a<h<b, with a=(2k+1)π−π/4, b=(2k+1)π+π/4. The inherited proper midpoint map has odd total mod-two degree; the compact infinity fiber meets only finitely many bands, so one COMPLETE band has odd integer degree. Retaining the entire band is important; selecting just one component could introduce uncontrolled cancellation terms. Set c=a−π/2,d=b+π/2. At c the completion C is genuine and D interior, at a D genuine and C exterior, at b C genuine and D exterior, at d D genuine and C interior. On c≤h≤b the phase F_C=α_e(C)/α(A) exists, and on a≤h≤d F_D=α_e(D)/α(A) exists. They uniformly approach 1 at both diagonal ends. Extend them over small phase margins using the exterior phase's physical boundary collar extension, and flatten to 1 on sufficiently small diagonal collars.

Truncate to a compact ordered cylinder N containing the full infinity fiber, approximate h smoothly there, and choose regular cuts c',a',b',d' close to the indicated thresholds (a',b' strictly inside the true exterior band). Let W_q(F) denote total signed winding on the oriented regular cut, with cut arcs having phase 1 at cylinder-edge endpoints. The continuous phases on the compact strips give W_b'(Fbar_C)=W_c'(Fbar_C) and W_a'(Fbar_D)=W_d'(Fbar_D) by the boundary winding formula. On the exterior strip the proper midpoint radial boundary phase relative to α(A) approaches F_D at a, F_C at b, and 1 near collapse, uniformly by compactness of the ordered closure and the existing midpoint boundary extension. Compare to the continuous piecewise flattened boundary phase; the two are homotopic by principal correction. The exact index relation is I=W_b'(Fbar_C)−W_a'(Fbar_D)=W_c'(Fbar_C)−W_d'(Fbar_D)≠0 odd. No smoothness of Γ or h-level sets assumed, and cylinder-edge contributions vanish by flattening.

If both actual interior-missing triple level closures h=c and h=d admitted real leg lifts zero on collapse, pull back to the compact cylinder (zero on both diagonal circles), extend by Tietze, and principal-correct to lifts on sufficiently accurate approximating cuts. At arc endpoints the corrected real lifts are zero because the phase is 1 and the extensions uniformly small. Therefore both W_c' and W_d' vanish, contradiction. Thus one actual interior-missing triple level has nonliftable leg phase relative to collapse, and compact component extraction gives a SINGLE genuinely essential exact-triple continuum K_int. It has all the previous essential-leg incidence properties, not just a scale ladder or a projected anchor cover. Every interior-missing triple satisfies L≤D_int=max(D_G/2,D_G−μΓ(D_G/(2√2)))<D_G=diam Γ, by extending the genuine-to-interior-missing diagonal beyond the missing point to a genuine exit. Consequently M_*≤D_int<D_G. This establishes essential actual triple continua of BOTH missing signs within the selected-interior branch, without the exchange separator, two-collapse matching assumption or zero-winding restriction.

**Remaining priority:** force the charge transport below the critical minimum or exploit the coexistence of essential interior/exterior triple phases to force a fourth genuine square contact. The cap D_int need not be below the source exterior family's cap or M_*. Restricting by chord length creates an additional length-boundary winding term which needs control; do not discard it. No claim of strict descent below M_*, or of proof of C4/ROOT. Selected-exterior case separate; topology paper-level; R4 remains aside.

## C4-G — Two-ended support-corridor exclusion

[Support-corridor exclusion](../research/2026-12-14-c4-corridor-obstruction.md) gives a concrete sufficient separator for the connected genuine leg incidence, independent of handedness. The third genuine vertex B satisfies sqrt(5) r(p) <= |B-p| <= M, where r(p)=dist(p,Gamma) and M is the maximum diagonal of the essential family. If the relevant boundary shell in a continuous frame has transverse extent h(p) with h(p)^2<5r(p)^2, the longitudinal displacement of B has fixed nonzero sign on the connected incidence. Opposite strict endpoint support bounds force opposite signs, contradiction. In particular a thick centerline in a horizontal strip, terminating sufficiently near its two ends, excludes the essential family even at arbitrarily large aspect ratio (stadiums illustrate the sufficient criterion). The local shell version uses M=M_* at critical scale. This is conditional paper-level geometry, not a proof that such a corridor exists on every hypothetical square-free Jordan domain. C4/ROOT OPEN.

**Current next obligation:** use actual winding/nested-cap geometry to force a shell separator on a connected interior region in the general case, or force essential shorter completion contact descent. Keep all prior branches. No new Lean declaration or check claimed.

## C4-G — Tree-valued incidence coincidence and class conservation

[Tree incidence charge](../research/2026-12-14-c4-tree-incidence-charge.md) applies the earlier pinch localization class in the relative phase group G, with a=[F] nonzero, to any finite interior tree P and any continuous assignment q:I->P on the genuine antipodal incidence itself (allowed to depend on p). For any clopen piece V disjoint from the coincidence locus q=p, partition its vertex fibers by tree branches. At every vertex the branch classes sum to c(V); along every edge the two endpoint classes toward one another sum to c(V) by localization constancy and the complementary branch partition. Summation and |V_graph|-|E_graph|=1 imply c(V)=0. Thus every clopen neighborhood of the coincidence locus carries the entire original class a; nested nonzero clopen refinements produce a connected component projecting onto P and containing a coincidence. No continuous triple selection or coefficient torsion restriction. For assignments independent of p, mere coincidence follows already from moving-center phase transfer; the new result concerns general assignments and localized classes. A 45-degree triangular wedge has a fixed genuine B at the tip and actual right-isosceles legs covering every interior point while |B-p|>sqrt(5)r(p) throughout; the associated one-parameter family itself has a relative lift. This explicitly rules out a universal radial assignment based on all triples alone, not the essential-family theorem. The tree argument remains conditional paper-level, not Lean verified.

**Current next obligation:** use fixed winding and minimum-scale constraints to prove the localized class of an unavoidable coincidence locus vanishes (e.g. in a clopen neighborhood), rather than trying to exclude every unrestricted incidence. Keep the shorter-contact descent and prior geometric alternatives. C4/ROOT OPEN.

## C4-G — Small-scale collar incidence and genuine nested short-leg caps

[Small-leg nested crosscuts](../research/2026-12-14-c4-small-leg-nested-crosscuts.md) uses the moving-center phase on K with an arbitrary continuous assignment q:K->Omega. In particular a Schoenflies inward collar within delta of B forces an antipodal incidence on AH with L<sqrt(2)delta, because |B-q|^2=s^2+|H-q|^2 for leg length s. This does not transfer essentiality to the small sublevel (explicit abstract relative-phase countermodel). The connected phase-band crossing and boundary bumping supply both local orders (B inside/outside the short A-H parameter arc) at every sufficiently small prescribed positive L. At such a scale the short arc closed by HA has index zero at a fixed interior point p0, and index n_B at a sufficiently close interior collar of B in the outside order, 1-n_B in the inside order. A transverse polygonal path inside Omega converts this difference into at least |n_B| or |1-n_B| separating genuine straight crosscuts in the original leg AH, respectively. Each crosscut bounds a small cap whose short boundary arc contains B; the arcs are nested by crosscut nonalternation. In the outside order n_B!=0 forces an extra genuine contact X in open AH on the opposite local parameter side of B from both A,H. In the inside order n_B=0 forces a cap but not an additional contact. This is conditional paper-level geometry, no Lean check. No essential shorter triple or matched perpendicular contact yet.

**Current next obligation:** use these actual nested caps and extra leg contacts to obtain a matched perpendicular boundary return or an essential exact shorter-completion locus. Small-scale localization alone is insufficient; keep the corridor, tree and other previous branches. C4/ROOT OPEN.

## C4 dependency audit — Essential triple existence from the original contradiction hypothesis

[Essential triple degree audit](../research/2026-12-14-c4-essential-triple-degree-audit.md) expands the existing global completion-phase, proper midpoint degree and essential boundary-phase argument into one paper proof. On the ambient unordered finite pair manifold use the rank-four section (swapped two residuals, two midpoint coordinates), localize its mod-two Thom-class index at the compact fiber, and compute in two explicit product charts. In midpoint coordinates freeze the residual at the target midpoint (zeros cannot move); in the Schoenflies genuine-pair collar use the two signed normal coordinates and freeze the midpoint map at zero normals (again zeros cannot move). Excision and the product rule identify the odd annular sweep index with the proper map degree without finite multiplicity or smoothness. The h-ordering gives an orientable odd-degree component; boundary winding on compact subsurface exhaustions contradicts a real phase lift on its actual boundary. Clopen component extraction yields an absolute nonliftable phase on a compact connected actual triple family. This is a paper proof from square exclusion and standard topology, not an added geometric hypothesis or machine verification. Earlier notes and branches retained.

**Current indispensable obligation:** contradict essential triple existence on the original hypothetical square-free curve, rather than adding another conditional sufficient geometric premise. Minimum-scale/relative-lift descent remains the existing priority. C4/ROOT OPEN. No new Lean declarations or verified test runs.

## C4 priority audit — Both essential legs and a countermodel to automatic descent

[Exact essential-descent countermodel](../research/2026-12-14-c4-essential-descent-countermodel.md) records two facts. On the same ordered compactified continuum from the proper-degree proof, F_A/F_B=exp(2 pi i t) with continuous real t, so both genuine leg phases are absolutely nonliftable (not a claim for arbitrary relative minimizers). An exact rational simple polygon and explicit piecewise linear connected triple family, closed by a collapsed diagonal arc, has both essential leg phases, fixed winding labels and strictly exterior fourth vertex at every noncollapsed configuration. Nevertheless the union of the two shorter completion-contact loci has a relative lift, because an interior configuration misses all three shorter completions. The polygon has an explicit actual square elsewhere, so this refutes only the shortcut from local family data, not an inference using global square exclusion. Exact coordinate arithmetic checked; no new Lean theorem or test-suite claim.

**Current indispensable obligation:** use the global completion-phase lift on the entire ordered genuine chord cylinder to transfer the essential obstruction to actual shorter triple contacts or obtain a square directly. Do not infer descent from local triple-family data even when both legs are essential. Preserve existing branches. C4/ROOT OPEN.


## 2026-12-14 — Current C4-G checkpoint: signed anchored straddling

[Complete research ledger](../research/2026-12-14-c4-essential-descent-countermodel.md), sections 8–19; [Lean supporting algebra](../SquarePeg/AnchoredChargeTransfer.lean). **C4/ROOT OPEN.** The following is a paper-level dependency branch under square exclusion, with the stated literature input. The new Lean module formalizes only the algebraic implications of the signed degree identities, not their topological derivation. Exact-head CI must pass before labeling the new declarations machine-checked.

```text
C4-G  Global side/diagonal signed degree route
├── G1  Odd side degree (Hugelmeyer, Lemma 1); zero diagonal degree [literature / paper]
├── G2  Essential triples of both missing signs; exact-length transfer [paper]
│   ├── Local acute-middle charges D_R=δm, D_C=−δm [paper; integer algebra in Lean]
│   └── Aggregate signed charges alone force intersection [FAILED: consistent marginals]
├── G3  Collapse localization [paper]
│   ├── Persistent mixed-sign arc [excluded by first-exit crosscut]
│   ├── Common opposite-sign collapse point [paper]
│   ├── Common scale + shared genuine side/anchor alone [FAILED: two-ray wedge]
│   └── One nonzero-charge collapse component; four synchronized acute-middle types [paper]
├── G4  Contact-free boundary conditions [paper]
│   ├── Forward/reverse side signs (+,+)/(−,−)
│   ├── Forward/reverse diagonal signs (−,+)/(+,−)
│   └── Angular contraction without intermediate contact [excluded; scalar algebra in Lean]
├── G5  Charged component geometry [OPEN]
│   ├── Isolated charged point with distinct nonzero one-sided first-order expansions
│   │   ├── Nonzero vertical charge on a fixed arm; subscale escape [paper]
│   │   ├── Divergent dyadic turning and positive length deficit [paper]
│   │   ├── Two unit-speed one-sided arclength derivatives [excluded in this subcase]
│   │   ├── Equal forward/backward side charge, zero diagonal charge [paper; algebra in Lean]
│   │   └── Four acute-anchor straddling types at every anchor [paper; algebra in Lean]
│   │       └── ACTIVE: force protected contact or incompatible actual crossing [OPEN]
│   ├── Isolated point without distinct nonzero first-order expansions [OPEN]
│   ├── Nonisolated singleton charged component [OPEN]
│   └── Nonsingleton charged collapse arc, possibly all Γ [OPEN]
└── G6  Exact nondegenerate square on the original Γ [NOT REACHED]
```

**Current concrete target.** In the isolated first-order-ray subcase of G5, fix an anchor P on the selected punctured arm. The nonzero side winding is m on both outward parameter arms, the opposite-side winding is −m, and diagonal winding vanishes. Localized crossing indices for exact side-to-diagonal straddling satisfy X_{+,-}−X_{-,+}=δm for each missing sign δ, and the opposite quarter-turn gives −δm. All four acute-anchor straddling types are forced, with genuine neighbors on opposite sides of P in parameter order. Their scales may differ and are o(distance to the isolated point). Prove an actual protected contact or a contradiction to these signed crossings using genuine Jordan geometry; do not infer a square from equal scales, a shared side, unsigned counts, or algebraic charge conservation. The integer marginals are consistent. In particular a homotopy through nonsquare completion maps cannot assume the missing sign remains fixed. The other G5 cases require their own argument: the all-anchor theorem is not established for them. Retain C4-A/B/C and the minimum-essential-scale route as alternatives, with their open extraction steps.

**Formalization scope:** `AnchoredChargeTransfer.lean` contains 13 supporting declarations for strip charge equality, zero diagonal counts, middle-label marginals, anchored chart charge algebra, nonzero straddling and consistency witness, linear coordinate identities, clearance, angular contraction, and covering deficit. Jordan topology, the global/literature degree input, excision and orientation of the actual intersection charts, component selection, signed-distance convergence, and arclength interval covering remain paper-level and require independent audit. No full proof or new machine-checked topology is claimed.


### C4-G checkpoint extension: full anchored charge and remote contacts

[Section 20](../research/2026-12-14-c4-essential-descent-countermodel.md) derives full anchored angular changes (pi*b,-pi*b,pi*b) for L/R/D at every anchor outside the collapse set, where b is Hugelmeyer's odd global side generator winding. This is paper-level via the section 19 compact signed chart transfer and the universal-cover endpoint shear. On the selected isolated conical arm the two local subscale windings cancel from the full sweep ray counts, forcing both missing signs outside the subscale window, with chord length at least a fixed positive multiple of distance to the charged point. For limiting cone aperture in (pi/2,3*pi/2), the two-ray graph has Lipschitz constant <1; uniform scale-normalized clearance excludes all intermediate local contacts outside the subscale window. Hence the required remote triples have a positive absolute length lower bound and survive at the isolated point itself (one right-angle-at-anchor, one acute-at-anchor, opposite missing signs). This is a protected triple result in that subcase, not a joint square. No new Lean declaration; prior algebra compilation passed at d01ec2d, axiom audit and declaration replay were not yet complete at check. **Next:** link the remote protected families to actual acute-middle straddling contacts, or use their signed interaction to force one joint protected configuration; handle the other singular cases separately. C4/ROOT OPEN.


### C4-G — Unrestricted protected common-anchor abundance (active priority)

[Section 21](../research/2026-12-14-c4-essential-descent-countermodel.md) returns to square exclusion alone, using the published odd side winding. For every protected parameter band [epsilon,1-epsilon], each specified residual ray admits a compact connected crossing (lift to a real phase on a wide rectangle, PL level-set separation, Hausdorff limit). Each sign family can omit at most two marks in any set with minimum cyclic gap >epsilon: three omitted marks confine the two genuine endpoint projections to fixed complementary arcs, incompatible with both extreme directed separations. Hence any n>=5 separated marks contain at least n-4 common anchors of both missing signs at a common positive physical lower bound c_epsilon. Globally at most four points lack this opposite-sign anchor property; for fixed epsilon exceptions lie in at most four parameter arcs of length 2epsilon. No local regularity, S proper, or isolated-cone premise. The full configurations and angle roles may differ; projection overlap is not intersection. **Active unrestricted target:** use the two protected genuine families and the exact chart transformations to force a joint contact, not just shared anchors. Keep the earlier restricted conical route as a separate subcase rather than a necessary step. No new Lean topology or C4 closure.


### C4-G — Unrestricted two-edge interior coverage (current)

[Section 22](../research/2026-12-14-c4-essential-descent-countermodel.md) strengthens the protected connected crossing for EACH missing sign independently of the local conical branches. The three genuine vertices have a fixed cyclic parameter order along a protected crossing. At its two ends different cyclic gaps are nearly the whole circle; one is the chosen side PR (possibly reversed). For every prescribed compact interior region, uniform short-arc angular control about every interior target and connected IVT force both selected gap labels to reach angular increment pi. Hence the same protected sign-specific continuum covers that region by genuine sides PR and by one other fixed genuine edge (PH or RH), producing at least two distinct triangles of each missing sign through every interior target. Three-arc weak interlacing follows using three atomless mass clusters and the switch of dominant gap: for every three boundary marks, each sign has an actual nondegenerate triple meeting all three closed marked arcs. Coincident marked vertices can count twice; no distinct allocation asserted. These conclusions require square exclusion and the published odd side degree only. **Current target:** couple the two opposite-sign edge-incidence relations in the full configuration space; spatial overlap, independent coverage and common anchors do not suffice. No new Lean certification of the topology, no C4 closure.


### C4-G — Strict triangle-interior coverage and connected two-edge transitions

[Section 23](../research/2026-12-14-c4-essential-descent-countermodel.md) strengthens Section 22 without additional regularity. For each interior target z, the three boundary angular increments sum to 2pi. On the exterior-inclusive triangle locus the straight-edge angular increments extend continuously at contacts with the exterior-side sign, sum to zero, and define a discrete integer vector n of sum 1. The protected crossing end witnesses have different n, forcing strict triangle-interior incidence for each missing sign. On a prescribed compact interior M the same sign-specific protected families cover M by triangle interiors with uniform positive clearance rho (each z lies in a ball of radius rho contained in a triangle of each sign). The interior-inclusive locus has its own continuous integer label m of sum 1 minus geometric orientation. Clopen component separation forces a connected compact triangle-incidence component meeting two distinct exterior labels, hence two distinct genuine edge contacts, and a strict-interior configuration. Positive scale is preserved. **Current target:** exploit the connected two-edge transition and orientation labels to couple opposite signs in full configuration space; spatial overlap alone still does not force equality. No additional local regularity assumptions, no new Lean topology, C4/ROOT OPEN. Earlier Lean run 49393972338 at d01ec2d passed all stages, including axiom audit and declaration replay; Sections 20–23 are subsequent paper-level arguments.


### C4-G — Shared protected interior-incidence component (current priority)

[Section 24](../research/2026-12-14-c4-essential-descent-countermodel.md) couples the opposite signs in a single connected protected CHORD family, using square exclusion and the published odd side winding alone. For arbitrary compact connected M inside Omega, the directed radial angular increment Phi_z from the first to second genuine endpoint has end values 0 and 2pi. On a uniform compact chord band the joint map (e,Phi_z) has signed degree b at each target (xi,pi), by homotopy to a product map. The antipodal incidence Phi_z=pi places z on the actual genuine side and gives length >=2 dist(M,Gamma). For each clopen subset C of the joint incidence space, localized phase degree n(C) and direction degree j(C) are constant over M and their respective circular targets, with n(C)=b*j(C), j(K)=1. Nested clopen selection of nonzero j yields one connected compact component K_* projecting onto all M x S^1 in phase and separately all M x S^1 in chord direction. Each of its four axis-phase fibers contains a connected compact exact-triple subfamily covering M (extract in nested clopen neighborhoods then Hausdorff limit). This gives actual positive-scale connectedness linking the sign families through genuine chords, not just spatial overlap. The connecting configurations need not be exact triples; simultaneous direction/phase surjectivity or coincidence of opposite signs is NOT proved. **Active target:** use the actual completion geometry to force a simultaneous residual zero on the shared incidence relation or elsewhere on Gamma. No additional regularity hypotheses, no new Lean certification of the degree topology, C4/ROOT OPEN.


### C4-G — Same-chord weighted residual cancellation (current priority)

[Section 25](../research/2026-12-14-c4-essential-descent-countermodel.md) gives a joint same-chord constraint under square exclusion and the published odd side winding b alone. For each interior target z, the actual phase quotient e/a_z^b admits a real lift h. Both phi=Phi_z-pi and eta=h(z,Sx)-h(z,x) are antisymmetric under endpoint exchange S. Multiplying phi+i eta by exp(-2pi i(s+t/2)) makes an invariant map on the protected unordered-chord Möbius band. Its relative mod-two degree at zero is one, via equivariant homotopy to (2pi(t-1/2),cos(2pi(s+t/2))) with nonzero boundary values and a single quotient root. Clopen degree localization gives one compact connected root family projecting onto any compact connected interior M, with |A-B|>=2 dist(M,Gamma). Odd b and antipodal endpoint incidence imply e(Sx)=-e(x). Thus the actual unnormalized side residuals satisfy V(x)+lambda V(Sx)=0, lambda=|V(x)|/|V(Sx)|>0. These are two squares sharing one genuine side on opposite sides, not a zero of either individual residual. Centrally opposite rectangle vertices have opposite signs or simultaneous contact, and both cross-rectangle diagonals meet Gamma. **Active target:** transport these genuine rectangle contacts, or use another actual square-preserving constraint, to force V(x)=0 at positive length. Weighted cancellation alone is insufficient. No extra regularity assumptions, no new Lean topology, C4/ROOT OPEN.


### C4-G — Protected coefficient barrier and exact four-contact rectangles (current priority)

[Section 26](../research/2026-12-14-c4-essential-descent-countermodel.md) shows the local rectangle-contact shortcut is false: an explicit polygon has exact unweighted cancellation V_++V_-=0, distinct genuine crossed-diagonal contacts, and an interior base midpoint, but no square anywhere in that rectangle. It has a square elsewhere and is not a global counterexample. Independently, under square exclusion and Hugelmeyer's odd side degree alone, define P_z of actual parallelogram coefficients k with A,B,A+k(B-A),B+k(B-A) genuine and directed radial increment Phi_z=pi. On the complement of this compact coefficient set the protected signed degree N_z is locally constant, with N_z(i)=b, N_z(-i)=-b, and N_z(k)=0 at large modulus. Hence P_z separates both square coefficients from infinity and from each other. The three-dimensional relative degree along ANY coefficient path from i to -i or to a sufficiently large coefficient is nonzero; clopen localization extracts a compact connected exact four-contact family covering arbitrary compact connected interior M, with genuine base length >=2 dist(M,Gamma). Imaginary outward paths yield actual tall rectangles, and horizontal paths separately yield both shear signs. Square exclusion supplies a uniform positive coefficient gap mu/diam(Gamma) around i. **Active target:** transfer the actual signed incidence across adjacent-side recharting k -> -1/k (or another genuine square-preserving mechanism), not merely across parameterized deformations. The marked interior target need not lie on the new side, so the transfer is not established. No implication from coefficient separation to inclusion of i, no additional regularity assumptions, no new Lean topology, C4/ROOT OPEN.


### C4-G — Single universal protected coefficient-barrier component

[Section 27](../research/2026-12-14-c4-essential-descent-countermodel.md) strengthens the separate Section 26 path families. In the convex coefficient cap D={Im(k)>=1, |k|<=R}, each path from i to the outer arc E has relative signed degree -b. For any clopen portion of the joint actual root space over compact connected interior M, its localized degree is constant across z and across all admissible coefficient paths by isolation, homotopy and excision. Nested clopen extraction gives ONE compact connected actual four-contact family K meeting every such coefficient path at every target z. It contains tall rectangles and both signs of height-equals-base shears, with genuine base covering M, and has connected subfamilies for the three fixed paths. Exact adjacent-side rechart k'=-1/k preserves the physical vertices and the squared side-size |v|²(1+|k|²), with both side lengths >=2 dist(M,Gamma), and transports K continuously to a reciprocal coefficient family without collapse. The reciprocal image lies in |k'-i/2|<=1/2. The mark z need not lie on the recharted side; no transfer of its incidence degree is claimed. In Cayley coordinates w=(k-i)/(k+i), rechart is w->-w, so a symmetric surrounding circle can miss the fixed point. **Current target:** force i into the actual coefficient root set by geometry beyond abstract inversion and separation, using the original and adjacent genuine-side incidence relations. No extra regularity assumptions, no Lean certification of topology, C4/ROOT OPEN.


### C4-G — Exact adjacent-side signed transfer and collapse-spanning charge (current)

[Section 28](../research/2026-12-14-c4-essential-descent-countermodel.md) establishes the actual adjacent-side degree transfer, under square exclusion and the published odd side winding alone. For any coefficient path from i to -i avoiding 0 and +/-1, introduce an auxiliary segment parameter h and all four boundary equations in ambient (A,B,u,h) coordinates. The base geometric-incidence degree is -2b, summing ALL odd directed radial angular levels (only pi contributes). The adjacent rechart (A,B,k)->(B,B+k(B-A),-1/k) preserves ambient orientation, permutes the four defining equations oddly, and retains the exact physical marker by changing its edge label. The resulting four side degrees alternate (-2b,+2b,-2b,+2b); their cancellation, and zero diagonal marker degree, are consistent rather than a contradiction. In the compactified unmarked root space T, homotoping the straight base marker to the forward or backward genuine boundary arc shows any clopen part missing either total-collapse face has zero base charge. Hence a unique connected component contains both collapsed faces and supplies every interior marker on the base. On any clopen part missing both collapse faces the same arc-marker homotopy gives zero charge for every edge, so the same component supplies all four nonzero side degrees. This is a precise collapse escape despite individually protected interior-marker roots. The coefficient path crosses the real axis and may contain collinear four-contact roots, not necessarily nondegenerate parallelograms there. **Current target:** control the collapse-face contribution under the actual adjacent-side action; alternating signed degrees and protected marked roots alone cannot force i. No additional regularity hypotheses or new Lean certification of topology; C4/ROOT OPEN.
