# Crosscut action ranges and the obstruction to adaptive refinement

## 1. Setting

This is a paper-level refinement of the synchronized two-sided concentration argument in PR111. Consider a shrinking sequence of rectifiable Jordan sectors between interior and exterior conformal levels of a fixed Jordan curve. Each sector is bounded by two ordered short straight bridges and two positively oriented horizontal level arcs. The sector boundaries and their bounded interiors lie in disks B(p_n,r_n) with r_n->0, by the collar continuity and grid-mesh hypotheses of PR111 and convexity of the disks. No uniform smoothness, angular welding estimate, or bound on horizontal lengths is assumed.

We address the hidden-oscillation alternative: both horizontal arcs have nonvanishing primitive oscillation while all the complete matched grid-block increments over shrinking spans tend to zero. In particular the two complete horizontal increments of each chosen sector tend to zero. The original bridges have lengths tending to zero. We do not assert that such sectors cannot exist.

Use the centered signed-area form
 lambda_p=((x-p_x)dy-(y-p_y)dx)/2.
On a shrinking disk, its integral differs from minus the y dx integral by an endpoint term tending uniformly to zero: lambda_p+y dx=d(xy/2)-p_x dy/2+p_y dx/2. All endpoints are uniformly bounded and their separation tends to zero. Hence after reducing a positive concentration constant if necessary, both horizontal primitive oscillations for lambda_p are at least c>0, whereas both complete horizontal increments tend to zero.

Write U(x) for the integral of lambda_p along the inner horizontal arc from its left endpoint to x, and V(y) for the corresponding outer primitive. Their parameter intervals have the same positive boundary order. They are continuous, start at zero, and end at values of magnitude <c/4 for all sufficiently large n. By oscillation we mean max-min of the primitive on its interval. Set J0 equal to the lambda_p integral of the left bridge from the inner to the outer level. Its absolute value is bounded by r_n times its length divided by two, so J0->0.

## 2. Crosscuts with prescribed endpoints

For any x,y in the relative interiors of the two horizontal arcs, there exists a simple rectifiable crosscut J from x to y with interior entirely in the open Jordan sector. Indeed each horizontal arc is a regular smooth geometric level arc, and at its relative interior point the sector lies locally on one side. Short inward normal segments therefore reach interior points. Join these points by a polygonal path in the connected open sector. Concatenating and erasing loops gives a simple piecewise linear arc with the prescribed endpoints and interior in the sector. The same assertion follows from the elementary accessibility of regular boundary segments.

For any such crosscut, the left bridge, the two initial horizontal portions ending at x,y and J bound a rectifiable Jordan loop in the closed sector. Apply Green's theorem to that loop, oriented by traversing the inner portion, J from inner to outer, the reverse outer portion, and reverse left bridge. With a signed area error E (either sign is harmless),
  U(x)+integral_J lambda_p-V(y)-J0=E,
  |E|<=Area(sector)<=pi*r_n².
Therefore
  integral_J lambda_p=V(y)-U(x)+J0+E.                       (1)

In particular for fixed endpoints the net action of *every* confined simple crosscut is determined up to the sector-area error, even though its length may be very large. This observation does not control the actions of partial subarcs of J.

Set e_n=|J0|+pi*r_n²; then e_n->0.

## 3. Shared signed excursion: refinement with small net action

Suppose that both primitive ranges contain c/4, or that both contain -c/4. Since the primitives start at zero and are continuous, points x,y with that common value exist. They can be chosen in the relative interiors because the terminal values have magnitude strictly less than c/4. Any crosscut between those points as in Section 2 then satisfies
  |integral_J lambda_p|<=e_n.
Inserting this single crosscut gives two matched horizontal increments from the old left bridge to the new bridge, with the same sign, each of magnitude c/4. Thus a hidden oscillation is exposed as matched signed concentration, if grids are allowed bridges with small *net action* and small spatial diameter rather than short length. The new bridge has diameter <=2*r_n, but may have unbounded length and may have large partial primitive oscillations. It must not automatically be substituted into the short-bridge mixed-approximation theorem of PR111.

This conclusion does not need the actual interior and exterior parameter coordinates of x,y to coincide. Both are in the same shrinking sector, and hence converge to the same boundary parameter along a subsequence.

## 4. Incompatible signed excursions: mandatory two-sided action detours

Suppose neither c/4 nor -c/4 belongs to both primitive ranges. Each range is an interval containing zero and of length at least c, so each contains either a value >=c/2 or a value <=-c/2. Choose such an extreme value on the inner side. If U(x)>=c/2, the other range cannot contain c/4, hence V(y)<c/4 for every y. The oscillation hypothesis for the outer side then implies its minimum is <=-c/2 (indeed less than -3c/4). Consequently the inner range cannot contain -c/4 either. The opposite case follows by changing both signs. Thus one range has a large positive excursion absent on the other side, while the other has a large negative excursion absent on the first.

The extreme points can be taken in the relative interiors because both complete horizontal increments have magnitude <c/4. Fix the selected inner extreme x. For EVERY simple rectifiable crosscut J from x to ANY relative interior point of the outer arc, (1) gives
  |integral_J lambda_p|>=c/4-e_n>=c/8
for all sufficiently large n. The same conclusion holds for every confined crosscut from the selected outer extreme to any relative interior point of the inner arc, using the corresponding opposite excursion and the same identity. One may include the two endpoints by comparing directly to the existing bridge or by continuity, but the stated interior version suffices.

Since |lambda_p| along a path in the disk is bounded by r_n/2 times its speed, every such confined crosscut has length at least
  c/(4*r_n).
These are mandatory detours *between* the two level curves at selected high-action points, not just long paths joining the endpoints of an entire winding arc on one complementary side. The signs and sizes arise from incompatible primitive ranges. The length bound is confined to the chosen annular sector; no lower bound is asserted for paths allowed to leave it.

If one of the two alternatives occurs infinitely often, take the corresponding subsequence. The first exposes matched concentration using small-net-action bridges; the second forces compulsory inverse-radius annular detours on both sides. More precisely these alternatives need not be exclusive in a geometric sense (other points can still have costly bridges in the first case); they are a dichotomy of the specified range tests.

## 5. Further proof obligations

This removes the possibility that hidden concentration is merely a harmless discrete sampling artifact: either it can be matched in the action sense or certain refined crosscuts necessarily carry nonvanishing signed action. It does not eliminate hidden concentration entirely. It does not rule out the incompatible-range geometry on a Jordan curve, or guarantee that a small-net-action crosscut has small primitive oscillation along all its subarcs. Repeated adaptive refinement must account for this additional bridge-oscillation issue.

A useful next target is to examine whether compulsory inter-level detours can be forced to contain a nondegenerate inscribed square on the original boundary, or whether annular topology and area budgets forbid incompatible ranges for some carefully chosen depth sequence. Neither conclusion is proved here. In particular a shrinking relative square-size estimate is not an absolute noncollapse theorem.

The supporting Lean additions in ConformalSignedArea.lean verify the equal-value action budget, missing-excursion lower bound, inverse-radius path-length inequality, and the elementary excursion-from-oscillation estimate. Crosscut existence, Green's theorem, range selection, the limit argument, and the earlier synchronized concentration deduction remain paper-level and require independent review. No general Square Peg proof or literature-priority claim is made.
