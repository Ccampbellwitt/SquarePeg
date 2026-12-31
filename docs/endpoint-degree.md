# Exact endpoint comparison for the original marked gap degree

**Paper theorem.** This identifies the fixed-gap geometric degree with
the angular-grid charge. It applies to nonisolated roots and to a
clopen selection with unselected roots on the lateral boundary.
The full Lean degree comparison is not yet established.

## 1. One mask and an isolating union of mesh cells

Let F:[0,1]^2→C and h:[0,1]^2→R be continuous. Suppose h is
nonzero on F=0, and the selected roots Z_-={F=0,h<0} are
interior to the square. Rejected roots Z_+ may meet its boundary.
Both are compact. For n subdivisions in each direction, give a cell
weight 1 when the value of h at its lower-left vertex is negative
and 0 otherwise. This is exactly the mask convention in
[MaskedFlux](../SquarePeg/MaskedFlux.lean).

For all sufficiently fine meshes,
\[
 \operatorname{maskedFaceFlux}(F,h,n)
     = 2\pi\,\deg(F,U,0),
\]
where U is ANY relatively compact planar open isolator of Z_-,
containing all Z_- and no Z_+. The orientation is the increasing
first, then second coordinate. If Z_- is empty, the degree is zero.

**Proof.** Compactness gives uniform neighborhoods of Z_- where
h is negative, of Z_+ where h is positive, and a positive distance
from Z_- to the box boundary. Let D_n be the union of all closed
negative-mask cells and let U_n be its ordinary planar interior.
For fine mesh, all cells meeting a fixed smaller neighborhood of
Z_- are included and those meeting a fixed smaller neighborhood
of Z_+ are excluded. Thus U_n isolates exactly Z_-, even when some
roots are on mesh edges or vertices. The oriented boundary 1-chain
of D_n is obtained by canceling pairs of shared edges, using the
same *forward* endpoint delta with opposite coefficients on each
shared edge. This cancellation is algebraic, including at zero
vertices (it does NOT require that the principal delta be odd under
edge reversal at such vertices).

Every surviving edge lies uniformly away from both zero sets.
Consequently |F| there is bounded below by a positive constant,
independent of all sufficiently fine n. Uniform continuity makes
the image of each such entire edge lie in a disk of radius less
than half this constant about its initial image point. The
principal endpoint delta is then exactly its continuous argument
change along that edge. The surviving reversed edges have the
negative argument change of the forward path. Hence the
masked sum is the actual oriented boundary circulation.

For rigor at diagonal-corner contacts and holes of D_n, one may
round all its finitely many boundary corners within disjoint
zero-free disks. Equivalently, triangulate the cells, approximate
F by its piecewise affine interpolation on the triangulation, and
perturb vertex values generically by a sufficiently small amount.
The latter preserves zero-free boundary homotopy, has no zeros
on triangle edges, and every zero in a triangle is regular with
its signed affine index. Thus its degree on U_n is the sum of
triangle windings; internal edges cancel. Boundary homotopy
preserves every oriented chain cycle's winding. This proves the
boundary-degree formula also for the original F. By excision
its degree on U_n is the degree on any original isolator U.
If U_n is empty, both sides are zero. The resulting identity
holds for EVERY sufficiently fine n, not just a nested sequence.

A useful fixed compact set controlling the surviving edges is
K={h=0} union (the outer boundary intersected with {h≤0}).
F is nonzero on K by precisely the separator and selected
side-clearance hypotheses. Each internal surviving edge has
two adjacent sampled corners of opposite mask; the intermediate
value theorem gives a point of K at distance at most one mesh
step (in the sup metric). At a surviving outer edge the analogous
normal segment either hits h=0 or has an endpoint in the boundary
part of K. A compact-cover argument yields the uniform path
comparison. This is also a route toward a fully formal proof.

## 2. Integer weights and the original odd marked seed

For a continuous integer mass m on the actual compact base zero
space, split it into its finitely many nonzero clopen level sets.
Give each a continuous mask with signs -1 on its level, +1 on
the other zeros. Summing the preceding identity multiplied by
the corresponding integer gives
\[
 \operatorname{integerFaceFlux}(F,S,h,n)/(2\pi)
    =\sum_{k\in S} k\,\deg(F,U_k,0).
\]
This proves eventual independence of mesh and of the chosen masks
on the fixed slice. Together with moving conservation, it proves
paper-level weighted degree transport on the gap cube wherever
the selected nonzero labels have lateral clearance. Unselected
zeros may reach the side.

For the model-free selected mark of
[observer-markers](observer-markers.md), a base point has the sum of
the signed one-dimensional marker degrees as its mass.
The fiber product/excision argument computes the joint degree
as the right-hand side. This holds also for a relatively clopen
restriction of marked roots: isolate the selected scalar zeros
using a continuous separator positive on selected, negative on
rejected; the complex path consisting of the scalar residual
plus i times separator is nonvanishing on the exact base zero
space times the interval. Its lift records the selected signed
one-dimensional degree. Split the base into its finitely many
endpoint-sign and degree classes. Interpolate the lifted path
and modulus to a fixed representative with those endpoint signs
and that degree; at the ends the scalar equation stays off zero,
and imaginary sign separates the selected roots. The product
rule multiplies the base degree by the fiber degree, including
the zero case. Summing the separate T/half-level copies is valid
by excision. No extension of the integer label to an entire
retained half-locus is required.

On a guarded gap cell the base coordinates are the increasing
middle t in g and increasing a/r (ordered as used for the grid);
the complex equation is F-c. The mark scalar coordinate increases
in its geometric opposite arc. This identifies the original odd
selected marked seed modulo two by the earlier chart comparison
in [matched-ends](matched-ends.md). The signed integer equality
holds in this specified chart orientation; we do not identify an
integer sign in a different coordinate chart without its Jacobian
orientation. A physical-side sweep rather than a fixed-gap sweep
still needs actual size/shape charts or the additional size equation.
This theorem does not provide lateral clearance for a new geometric
cut, or eliminate a collapsing end.

## 3. Why a global modified residual is not enough

For F(z)=z(|z|-1) with the unit circle selected and the origin
rejected, a localized residual agreeing with F on a neighborhood
of the selected circle cannot eliminate all rejected zeros in
its interior. A smaller circle still has winding +1. Thus
global gating of the complex residual, which works in some
special charts, cannot replace the polygonal isolator with holes
for arbitrary clopen selections.

## 4. Formal ingredients and exact regression

The [finite boundary coefficient identity](../SquarePeg/GridBoundary.lean)
rewrites the masked sum by summation by parts: internal edge
coefficients are differences of adjacent masks; the four outer
edge coefficients are the adjacent masks with their orientation.
[EndpointPaths](../SquarePeg/EndpointPaths.lean) states local
exact path-delta agreement and its compact uniform version.

For an alternative direct proof of mesh independence compare a
fine n mesh to its refinement nm. Every coarse cell is in either
a zero-free neighborhood where all sufficiently small curls
vanish, or a neighborhood of constant mask. Refined native and
inherited coarse masks therefore give identical refined sums.
Telescoping inherited masks to the subdivided coarse boundary
and exact path changes gives equality with the coarse flux.
Compare n,m through nm. The full refinement geometry, edge-chain
assembly and ordinary planar degree formula have not been
formalized in Lean here.

[An exact rational regression](../tests/test_endpoint_grid.py) uses
a selected closed zero disk and a rejected zero on the box
boundary. On four meshes it checks boundary coefficients, that
the surviving piecewise-linear image edges miss zero, and
winding +1 even with zero-valued interior vertices. Independent
integer replay passed; Python CI and the new Lean sources
are pending. The preceding paper theorem is not inferred from
this example.

Gauss developed the fixed-slice proof and formal algebra/analytic
ingredients; Erdős independently checked cancellation, units,
compact isolation, holes and generic PL approximation. Lead
integrated the proof, tests and source. The unrestricted conjecture
and full geometric Lean proof remain open.


## 5. Refinement formalization submitted

The repaired finite boundary and compact path modules built
at f9d0bdc. The new EndpointNeighborhood and GridRefinement
modules implement the compact uniform neighborhoods and common
refinement route of §4; their source states exact
sliceFlux_refinement, sliceFlux_stable and sliceFlux_boundary.
These new files await Lean CI. They do not yet formalize
identification with ordinary planar Brouwer degree.


## 6. Intrinsic angular index submitted

The [AngularMask](../SquarePeg/AngularMask.lean) and
[AngularIndex](../SquarePeg/AngularIndex.lean) source builds
mask independence, zero, additivity, germ excision and
normalization onto the refinement source. [AngularPhysical](../SquarePeg/AngularPhysical.lean)
compares special earlier gated layers by locality.
[AngularWeighted](../SquarePeg/AngularWeighted.lean) supplies
finite support independence and intrinsic moving integer
index transport. The Lean CI for these sources and the
preceding refinement is pending. The ordinary planar
Brouwer-degree theorem of §1 is still on paper; a verified
abstract angular index is not alone a full Jordan
physical-side construction.
