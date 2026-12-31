# Genuine positive nonacute fans on terminal-arm record supports

Conditional refinement in the DISTINCT directed-adjacent-cell case. Start with the same complete actual rectangle and obtuse rhombus angle/shape rows, exact split labels and fixed X,Y,Z cells. Use the actual nonacute parallelogram fan with coefficient k=(Z-P)/(X-P), and the cell order and uniform two-ended collapse already proved. Let C,D be the two cells in directed order with common endpoint S*. The three wide marks are either X,Y in C and Z in D, or X in C and Y,Z in D.

This establishes compact actual noncollinear connected fans at arbitrarily small collapsing support-like points, using the short genuine winding on one terminal arm. It does not force the square coefficient.

## Earlier arm record (X,Y in C)

Choose any P in C. The actual cyclic order and two-cell assignment require P before X,Y before S* and Z in D. Thus the directed P-to-Y actual subarc lies entirely in the closed terminal subarc A_P of C from P to S*. The original genuine split label

    b=wind(P→Y+YP;Z)=-a!=0

implies Z lies strictly in the interior of conv(A_P): its closed loop lies in that convex hull (including the closing chord), and a point of nonzero winding about such a loop cannot lie outside the hull or on a supporting line. X,Y already lie in A_P. This applies to EVERY actual nonacute parallelogram root at this P, not just a chosen marker.

There exist P_j approaching S* along C with P_j uniquely exposed in the hull of their terminal subarc A_{P_j}. Indeed choose any nested terminal parameter intervals ending at S*, with the other endpoints tending to S*. In each maximize Euclidean distance to S* over the interval and select a point attaining the maximum (e.g. the last maximizer). The maximum is positive because the arc is injective. The maximizing point P_j and the terminal subarc lie in the corresponding closed disk centered at S*, of radius |P_j-S*|. The radial supporting line at P_j meets the disk only at P_j. In particular P_j is uniquely exposing for conv(A_{P_j}). P_j→S* by the shrinking parameter intervals.

Fix such a P_j. Because it lies outside the common true-cell closure {S*}, the earlier properness proof gives strictly positive uniform leg floors for ALL nonacute parallelogram roots here: collapse of only one leg contradicts nonzero p/r short-arc wind, whole collapse would put P_j at S*. Ratios have finite upper and positive lower bounds. Both acute corners X,Z belong to the compact disk just described and stay a positive distance from P_j. Their vectors from P_j have uniformly positive inward radial projections, hence their positive relative angle is bounded strictly below pi. In particular no collinear angle-pi wall lies in the closure of this fixed-P_j selection. All roots are genuinely nondegenerate; genuine exact labels and cells persist. Compactness now applies to the FULL fixed-P_j nonacute parallelogram root space, without any collinear completion.

Its total tall-rectangle ray degree is odd by the actual fixed-P recut on the original complete tall class. In the nonacute log-coefficient rectangle, as in the global fan comparison, the far modulus edges and top angular edge can be set root-free using the fixed-P_j bounds just proved. The three paths from the square to those edges (tall rectangle, low rectangle, obtuse rhombus) have equal localized degrees on EVERY clopen subset of this genuine compact actual root space, by shape-path homotopy. Nested clopen extraction gives one compact CONNECTED actual component hitting ALL THREE rays at the SAME P_j, preserving every genuine label and positive size. No collinear bridge or collapsed configuration participates in this component. This applies for every terminal record P_j.

Every root on these components converges uniformly to total collapse at S* as j→infinity by the earlier directed-adjacency property; indeed X,Y trapped between P_j and S* converge there, and parallelogram geometry gives Z→S* too. Thus genuinely positive actual shape-fan connections exist arbitrarily close to the SAME original collapsing support endpoint, with the P-first local cyclic break.

## Later arm record (X in C, Y,Z in D)

Apply the symmetric construction in D: for P in D its linear location follows Y,Z, so the prefix arc A_P from S* to P contains Y,Z and the actual directed Y-to-P arc. The nonzero genuine label a=wind(Y→P+PY;X) puts X strictly in int conv(A_P). Choose P_j tending to S* as maximizers of distance to S* on shrinking initial parameter intervals in D (e.g. first maximizer). The containing disk gives unique radial exposure at P_j for all selected marks. The identical leg floors, angle upper bound, fixed-P odd degree and nonacute path comparison prove a genuinely positive connected fan at every such P_j. These fans shrink uniformly to S* with P-last local break.

## Necessary terminal-hull angle

At any one of these record points, the actual rectangle row supplies an angle exactly pi/2 at P_j between X and Z. One of X,Z is STRICTLY interior to conv(A_{P_j}) by the opposite-arc winding argument. Therefore the opening of the convex tangent cone of that TERMINAL-ARM hull at P_j must be strictly greater than pi/2: one direction is strict interior of the cone, so fitting two rays at right angle in aperture <=pi/2 is impossible. This is stronger locally than a bound on the global hull at S*: it constrains the terminal subarc's hull at arbitrarily shrinking radial record support points. It excludes terminal arms having such a record with aperture <=pi/2, but no universal existence of sharp records for arbitrary oscillating Jordan arms is proved.

## Open step

The connected components here are genuinely positive and noncollinear, even though their scales shrink, and meet both rectangle aspects through actual nonacute parallelograms. They can still wind around the excluded square coefficient without containing it. No uniform aspect or angle margin as j→infinity, no common actual diagonal across the shape sectors, no contradiction from terminal-hull aperture alone, and no continuity between components at different j have been established. The local actual parallelogram loop shows why a pointwise shape-winding contradiction cannot suffice. A global geometric constraint controlling these nested record-support fans remains necessary.

Euclid's conditional paper proof; no Lean topology or unrestricted theorem asserted.
