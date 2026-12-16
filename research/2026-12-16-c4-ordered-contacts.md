# Simultaneous ordered contacts across the whole open cylinder

Under the [half-turn theorem](2026-12-16-c4-diagonal-word.md) suppose the cyclically reduced word is
nonempty of length n=2m. Use the alphabet GI,GO,HI,HO with the
other residual sign retained. One may refine by the full cyclic
winding vector, provided only finitely many letters are needed,
or by a finite partition of it respected by τ. We do not require
isolated singular parameters or a finite set of collapse positions
for all contacts.

There exists a connected family of n-tuples of genuine contacts
straddling every gap 0<h<1 simultaneously. More precisely each tuple
has a common h and strictly ordered lifted starts

    x₁ < … < xₙ < x₁+1,      x_{j+n}=x_j+1.

The corresponding ends are x_j+h. The prescribed letters are
those of the cyclically reduced word in order, ignoring the
exponents for individual contacts. The family is invariant under

    h ↦ 1−h,       x_j ↦ x_{j−m}+h.

It includes a fixed tuple at h=1/2, where paired letters have the
same physical diagonal with reversed endpoints. In particular they
test the **same physical right vertex**, not the two opposite
completions of one diagonal. The family has nested connected tails
approaching zero gap with each coordinate tending to one fixed
lifted parameter. The other tails obtained by the involution have
the same positions modulo one with index shift m. We do not assert
uniqueness of the tails. The limiting positions need not be distinct.

## The tree labels

Use the band map of the half-turn proof on the full open cylinder.
We can take a positive continuous band width depending on h, the
same at 1−h. Indeed the disjoint relatively closed letter sets
admit disjoint open neighborhoods, made equivariant by intersection
with the images of the corresponding partner neighborhoods.
On each compact subslab there is a positive allowable width by
compactness. Interpolate smaller bounds on a locally finite
exhaustion and take the minimum with the reflected width. The
band map is equivariant for S(x,h)=(x+h,1−h) and τ. Lift it from
the universal cover of the cylinder to the tree of the bouquet.
The domain deck shift x↦x+1 acts on the image by a deck
transformation w representing the nonempty cyclic word. S acts
by a tree isometry R lifting τ. Choose the lift matching the
images at one point and use uniqueness of lifts. Thus R²=w,
since S² is the deck shift and the two deck transformations
agree at a point.

The axis of w is the periodic reduced edge path in the tree.
R preserves this axis since it commutes with w. Its restriction
is a translation by m edges, since its square translates by n
in the positive direction. Index the axis edges e_j accordingly.
Prescribe for coordinate j that the lifted band map at (x_j,h)
is the midpoint of e_j. This is a genuine contact. The assignment
is clopen among roots of its equation, and the prescribed x_j
range is bounded on any compact gap slab because the image of a
fundamental rectangle is compact, and the translates of e_j
go to infinity in the two directions. Thus ordered tuple roots
are compact on such slabs. The only possible order equalities
would require simultaneous membership in two distinct tree edges,
including at the seam eₙ and e₁₊ₙ. The formulas in the statement
now give an involution of the tuple roots, using x_{j+n}=x_j+1.

## Odd ordered degree

On a fixed row take the degree modulo two of the n residuals in
the n start variables on this ordered selection. Each equation
is G or H in its own coordinate, with the other sign and tree
mark imposed by clopen localization. The degree is one. Here are
details of the reduction in the presence of the seam.

On the infinite lifted row use periodic isolating intervals for
the crossings, each carrying the midpoint of just one edge. A
finite pattern on a fundamental interval suffices, by cutting
away from the midpoints and using compactness, local constancy
of the edge and translation by w. A cut exists since a whole row
of midpoints would give a constant lift, impossible for w nontrivial.
The lifted tree path traverses the midpoint edge of an isolator
if its endpoint signs differ and otherwise has zero net traversal.
This can also be read by splitting the tree along the midpoint.
Between consecutive isolators the path stays in a single open
vertex star obtained by removing all midpoints. After discarding
zero traversals the resulting doubly infinite edge walk is periodic
up to w.

The product rule and excision count, modulo two, choices of one
traversal of each e₁,…,eₙ in that order within a period starting
at the chosen first traversal. Indeed every contributing product
of isolators is wholly inside or wholly outside the order region,
as the intervals and their translates are disjoint for the
distinct prescribed edge types modulo w. Only finitely many
choices contribute by the compactness bound. Equivalently regard
them as periodic choices of one traversal per axis edge, with
the order and periodicity constraints on the full integer line.

Delete a consecutive backtrack in the walk and all its period
translates. The two traversals of that same edge cannot both
be selected. Choices using one or the other pair off by exchanging
them and their translates. Order is unchanged because the
traversals are adjacent. No backtrack overlaps a period translate
of itself since w moves every edge. After finitely many such
deletions per fundamental period the walk is the axis, with one
traversal of each required edge. This proves the degree assertion.

## Invariant crossing and fixed points

Take a closed slab [a,1−a], 0<a<1/2. Each clopen piece of its
tuple roots has a mod-two degree constant in the gap by excision
and continuation. The degree of a piece and its image under the
involution agree by the coordinate and equation permutations at
the central fiber. Any invariant clopen piece of odd degree
therefore meets the fixed locus. To see this last assertion,
if its central roots avoid fixed points use a small invariant
isolating open neighborhood of those roots in the central start
space with compact closure disjoint from the affine fixed locus.
The central equations are equivariant for the affine involution
of the variables and the corresponding permutation of equations,
since evaluating at the opposite endpoint swaps the residuals.
A small equivariant perturbation transverse to zero on this
free neighborhood has its roots in pairs, giving even degree.
For detail first approximate smoothly and average equivariantly.
On a compact neighborhood of the possible roots use finitely many
pairs of disjoint partner balls, with smaller interiors still
covering. Bump functions on one ball in each pair times arbitrary
target vectors, extended by equivariance to its partner, give
a submersion in the perturbation parameters at every possible
root. An arbitrarily small regular choice exists by Sard's theorem.
The perturbations can preserve the isolating boundary.

An invariant clopen piece of odd degree contains an invariant
component meeting the fixed locus and every gap of the slab.
Indeed enumerate the countable clopen sets of this compact metric
space. Refine successively by each set and its partner. Paired
pieces cancel, so retain an invariant odd piece at each step.
The intersection meets every gap and the fixed locus by compactness.
It is one component. If a clopen separation remained, the point
in the fixed locus lies in one of the atoms of the corresponding
finite partition, and the retained invariant atom at that step
cannot meet its complement. Use compact quasicomponent separation.

To ensure compatibility as the slabs grow, first take any finite
nested list of symmetric slabs. In the largest slab use an invariant
odd component obtained as above, retaining the nested invariant odd
clopen neighborhoods that define it. Restrict each such neighborhood
to the next smaller slab. The degree remains odd by the common
central fiber. Inside each restriction choose an invariant spanning
component with a fixed point. Taking a Hausdorff limit gives an
invariant spanning continuum in the larger component, still with
a fixed point. To iterate without losing oddness, do the finite
induction before taking the limit. Inside each restriction construct
the whole shorter chain by induction on the number of slabs,
then pass to a common Hausdorff subsequence of the finite chains.
Containment, connectedness, invariance, coverage and intersection
with the compact fixed locus all persist. Thus a nested chain of
such continua exists for every finite list. On a countable nested
exhaustion take a diagonal Hausdorff subsequence. The union of the
resulting nested continua lies in an invariant connected component
of the open-slab roots meeting every gap and the fixed locus.
Call this component C.

## Tails

Compactify the lifted start coordinates by arctangents and the gap
by [0,1]. Every point of the closure of C at an interior gap lies
in C by properness over compact slabs and relative closedness of
a component. The [open strip crossing theorem](../SquarePeg/OpenCrossing.lean) applied to this
compact connected closure gives a connected subset with gap
image (0,b₁) for any small b₁. Take its closure and repeat with
b₂<b₁ and then b₃, and so on with b_j tending to zero. All
positive-gap portions of these nested compact connected closures
remain in C. Use the connected crossing subsets for gaps strictly
below b_j.

In each coordinate the three parameters lie on one short interval
at sufficiently small gap by uniform inverse continuity. Their
linear order in that interval and the middle winding integer are
locally constant, hence fixed on the first sufficiently small
connected tail. By local constancy these labels persist on its
closure at positive gaps, hence on all later nested tails. The middle may be a
right or an acute vertex. The corresponding angle is nonobtuse,
so the [support barriers](2026-12-15-c4-actual-sign-parity.md#3-coordinates-and-barriers)
apply by the [disk test](2026-12-15-c4-paired-level.md). For
each finite list of prescribed supports of the appropriate kind,
on late enough tails the middle parameter misses the whole list
modulo one. Lift that parameter close to the real start coordinate.
Its image on the connected tail stays within one complementary
interval of the periodically lifted list. The same closed bound
persists on subsequent nested tails, first giving a bounded
lift and then arbitrarily small diameter by taking finer lists.
All three parameters in each coordinate therefore tend to one
finite real limit. Applying the involution gives companion tails
at the other end of the cylinder.

This conclusion isolates a finite ordered list of limiting positions
for one choice of tails. It does not bound the total number of
other contacts. If the cyclic word is empty, no axis or selected
tuple is supplied by this argument.
