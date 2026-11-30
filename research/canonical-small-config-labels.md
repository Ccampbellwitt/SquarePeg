# Canonical labels in the small-configuration region

## Canonical labeling lemma (paper proof)

Fix a continuous injective Jordan parametrization gamma: R/Z -> R². Its inverse on its image is uniformly continuous. Choose rho>0 so that spatial distance <rho implies circular parameter distance <1/8. If a quadruple has diameter <rho, all four parameter points lie within circular distance <1/8 of the first one, hence in an arc of length <1/4. This holds uniformly for sufficiently close uniform approximants: if the approximants are uniformly within rho/4 of gamma, their quadruples of diameter <rho/2 have original image diameter <rho.

For cyclic distinct quadruples, the four positive circular gaps sum to one. A quadruple in an arc of length <1/2 has exactly one gap >1/2 (existence from the complementary gap, uniqueness from the sum). The first parameter after that gap defines a continuous canonical cyclic representative. Indeed each particular largest-gap label is selected on an open subset of the cyclically labeled configuration space; on this subset the representative is a fixed cyclic permutation. The selection is invariant under cyclic shifts and therefore descends continuously to the quotient.

The canonical labeling does not require local smoothness, graph charts or finite variation. In particular the cyclic sign bundle of the global detector is trivial on this near-diagonal region. This is a statement about cyclic labels, not yet the orientability of every possible scalar contact reduction.

## Product chart and compactification

The near-diagonal locus where a gap exceeds 1/2 can be represented by (a,t,r1,r2,r3), with a in R/Z the first parameter, 0<t<1/2 the parameter span, r_i>0 and r1+r2+r3=1. The four parameters are
 a, a+t*r1, a+t*(r1+r2), a+t.
This is an explicit continuous parametrization with continuous inverse from canonical gaps. It identifies the locus with S¹ x (0,1/2) x int(Delta²). At fixed t>0, extend to the closed shape simplex r_i>=0. Boundary faces correspond to adjacent parameter collisions. Such a collision cannot be a zero of the square section: if P=Q, the midpoint defect forces R=S; the dot defect is then |R-P|², so its vanishing forces all vertices equal. Cyclic relabeling handles the other adjacent collisions. For fixed positive t, injectivity rules out all vertices equal because the first and last parameters are distinct.

For 0<delta<=t<=epsilon<1/2 this compactification produces a compact parameter domain S¹ x [delta,epsilon] x Delta². The global square defect section, expressed in canonical labels, is an ordinary continuous R⁴-valued map, with no zeros on the three shape faces. Normalizing its midpoint components by diameter and diagonal components by squared diameter is permitted on this domain (the diameter is strictly positive). Uniform convergence of approximants gives uniform convergence of these normalized maps at fixed delta>0. This does not give uniform convergence as delta tends to zero.

## Consequence for orientation seams

A contact chart containing two vertices on each of two disjoint parameter subarcs inside a short arc can use the earlier subarc in canonical parameter order to set its direction, using the chord from the first to second vertex to choose the positive projection direction. If charts use the same branch pair and their matched cuts respect this order, their local sign conventions can be compared to this reference. The preceding rotation and branch-exchange estimates can then apply under their actual geometric hypotheses. If seam flips are changes between local sign references relative to one consistently transported global reference, the transition bit is s_i+s_(i+1) in ZMod 2, and its sum on a closed chain is zero.

The canonical labeling supplies a candidate reference; it does not by itself establish a global scalar sign convention across arbitrary graph charts, because the cut-matching transformations can move the configurations, branch pairs can change, and there may be no flat graph cover. The coboundary condition for seam flips must be proved in any intended geometric application, not assumed from orientability of the parameter circle.

## Remaining obstruction

The deleted boundary t=0 remains. The compactified shape faces carry no zeros at each fixed positive t, but the normalized defect can fail to have a controlled limit as t->0. The next target is to determine whether one can extend or control the normalized defect map on the entire small-span boundary for approximants. If this gives zero total tail index at a fixed positive span, polygonal parity forces a surviving square. No such uniform tail theorem is established here.

The Lean additions formalize uniqueness and openness of large-gap labels, the collision-face algebra, and the conditional parity coboundary identity. The configuration quotient homeomorphism, continuous normalization, and any global degree argument are paper-level only.
