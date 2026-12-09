# Exact completion propagation: finite rank and the missing geometric implication

Status: paper-level geometric deductions, supporting Lean scalar/abstract-relation certificates, and an explicit open problem. No proof of the unrestricted square peg conjecture.

## Starting point

Schwartz, A Trichotomy for Rectangles Inscribed in Jordan Loops (2019), https://arxiv.org/html/1804.00740v4, equation (2), Lemmas 2.4, 2.6, 2.7, and section 2.6. In the square-free case the proof gives an extensive connected labeled rectangle family. Relabel so that sides AB and CD are shorter. The alternating parameter mass g0+g2 ranges over (0,1). As it approaches 1, both odd gaps tend to zero, both long geometric sides collapse, and hence all four vertices collapse. Along a subsequence one even gap tends to 1; a single half-turn relabeling if needed makes this g0. As the alternating mass tends to zero g0 also tends to zero. Thus designated AB chords form a connected set approaching both ends of the annulus of directed chords. Every essential closed loop in the annulus intersects this set, by winding number about points on opposite ends. Connectedness suffices, not path-connectedness.

## Exact completion relation

Use a positive Jordan parametrization gamma of period 1. A chord x=(A,B) has nonzero vector v=B-A, length d, forward arc parameter gap h in (0,1). Write x -> y when a graceful rectangle in positive boundary order A,B,C,D satisfies C=B+t Jv, D=A+t Jv, t>1 and y=(D,C). The square-free hypothesis excludes equality t=1. The opposite chord has exactly the same vector, and its starting point moves by t Jv. If g0,g1,g2,g3 are the four cyclic gaps, h(x)=g0, h(y)=1-g2, hence h(y)-h(x)=g1+g3>0.

Let r reverse a directed chord. The relation has the precise symmetry x -> y iff r(y) -> r(x). Indeed the half-turn relabeling C,D,A,B preserves the cyclic order and short-side length, but its initial vector is -v. A two-step chain therefore requires an intermediate chord which is a short side of two graceful rectangles on opposite sides of its supporting line. In particular, forward reach and backward reach are not the same as existence of a single rectangle.

## Uniform finite rank and two-sided budget

For a chain of N positive steps with common vector v, each step moves its initial endpoint parallel to Jv by distance strictly greater than d. For N>=1 the net distance is greater than Nd, and at most D=diam(gamma). Hence N<D/d.

Define delta(d) to be the minimum circular parameter distance among boundary pairs of Euclidean distance at least d. It is positive by compactness and injectivity/continuity. Each odd gap of each rectangle is at least delta(d). Consequently the forward gap increases by at least 2 delta(d) in every step. The sharper bound using the original gap h is
 N*2 delta(d) < 1-h.
Both estimates also hold for N=0 when d>0. Termination needs no regularity beyond the Jordan hypotheses.

Let rank(x) be the greatest finite chain length starting at x, including zero. Since reversal sends a chain to a backward chain, concatenate a maximum backward chain and maximum forward chain at x. All endpoints move in the same perpendicular direction, with fixed vector v. It follows that
 rank(x)+rank(r(x)) < D/d,
 rank(x)*2 delta(d)<1-h, rank(r(x))*2 delta(d)<h.
(The zero-total-length case is immediate.) These are joint budgets, not merely separate bounds.

On any compact subset of nondegenerate chords, the sets C_n={rank>=n} are closed relative to the subset, assuming the curve has no square. Indeed each completion has length t*d<=D, and each chain has the same d bounded below; compactness extracts all endpoints and t values. A limit t=1 would be a square, excluded; positive side lengths keep all four vertices distinct and preserve graceful order. Thus rank is upper semicontinuous on the open annulus. The terminal set C_0 minus C_1 is open. Finite rank and semicontinuity do not supply an essential loop in this terminal set.

## Abstract countermodel to the proposed propagation step

It is not valid to conclude from an essential first completion set and a strictly increasing gap relation that the second completion set is essential. Even imposing the actual parameter ordering, reversal symmetry, and the expected degeneracy patterns does not suffice.

Represent the circle by [0,1) with endpoints identified. For 0<h<1 put
 A=0, B=h, C=(1+h)/2, D=C+h(1-h)/4.
Then 0<B<C<D<1. Use an abstract relation with exactly the edges
 (A,B) -> (D,C), (C,D) -> (B,A)
 for all such h. Here symbols denote parameter pairs, not planar coordinates. These edges have the required cyclic order, preserve the short-side designation in the combinatorial sense, have the correct reversal symmetry, and strictly increase the forward gap. Indeed the first edge goes from gap h to 1-h(1-h)/4; the reversed edge from gap h(1-h)/4 to 1-h. Both increases equal (C-B)+(1-D)>0.

The source set contains the entire spanning arc {(0,h): 0<h<1}, and hence intersects every essential loop in the annulus. But every source has its first endpoint representative strictly smaller than its second, whereas every target has its first endpoint representative strictly greater than its second. Therefore no target can be a source, and C_2 is empty. The model even has the following compatible *parameter* degeneration patterns: as h tends to 0, the two short gaps tend to zero, and A,B coalesce at 0 while C,D coalesce at 1/2; as h tends to 1 all four parameters coalesce modulo 1, with the first gap tending to 1. The opposite-side image of the spanning family approaches the upper annulus end at both limits, not the lower end.

This is NOT a counterexample among actual Jordan curves. No injective planar gamma realizing these abstract quadruples is supplied or claimed. In fact the fixed anchor A in the model is incompatible with an extensive family of genuine short sides on a single compact Jordan curve: choose a farthest point from A; the exact sweepout at fixed anchor would force chords of length approaching that eccentricity, but their diagonals must exceed sqrt(2) times that length. The model isolates precisely why using just gap ordering, reversal and abstract finite rank cannot prove propagation.

## Focused remaining problem

The target is to prove, for the exact Euclidean completion relation of a single fixed arbitrary square-free Jordan curve, that C_n meeting every essential loop implies C_{n+1} meets every essential loop, or to establish the weaker conclusion that rank is unbounded on some fixed compact noncollapsing chord set. Either would contradict the finite bound. The abstract model does not disprove the implication with genuine geometric hypotheses.

The missing hypothesis must use the *same* planar embedding at shared parameters, including the exact constraints
 gamma(B)-gamma(A)=gamma(C)-gamma(D),
 gamma(D)-gamma(A)=t J(gamma(B)-gamma(A)), t>1.
A useful concrete necessary event is bilateral short-side completion (the intermediate chord of a two-step chain). If an unordered chord loop has an odd reversal monodromy and every chord on it has at least one completable orientation, the closed sets of completable orientations must overlap somewhere: lift the loop to a path of directed chords from x to r(x); if only one orientation completes at each point, its choice is locally constant by closedness and covering, contradicting the exchanged endpoints. This gives a two-step chain but does not force C_2 to cross the annulus. Neither existence of that odd loop nor iteration of this argument has been proved from extensiveness.

The Lean file verifies scalar gap and displacement bounds and the abstract no-composition countermodel. It does not formalize the Jordan-plane topology, Schwartz's theorem, or the open propagation implication.
