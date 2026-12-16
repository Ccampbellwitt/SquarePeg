# Odd side winding via a weighted finite grid

The proof works without smooth square parity, curve transversality
or a bound on the number of tiny squares. The input on the curve
is the Jordan–Schoenflies theorem. Other tools are ordinary mod-two
degree and finite piecewise-linear interpolation.

Let γ be a positive square-free Jordan parametrization, and let ρ
be signed distance positive inside. Write

    S(P,C)=(ρ(P+i(C−P)),ρ(C+i(C−P))).

Then the winding on ordered chord pairs is odd. The proof also
localizes the odd contribution to the geometric positive order,
keeping all four labels.

## One protected slice

Use a continuous isotopy γ_t through embeddings from the standard
parametrization of a noncircular axis-aligned ellipse to γ.
This follows by extending the boundary correspondence in a large
disk, fixed on the outer boundary (Jordan–Schoenflies and annulus
extension), then using the Alexander trick.

On the four-torus of curve parameters s_j in turns, j modulo 4,
set z_j=γ_t(s_j). Test the two complex equations

    F=(z₀+z₂−z₁−z₃, z₃−z₁−i(z₂−z₀)).

Their common zeros are positive geometric squares or total
collapse. A one-step relabeling acts on F by an invertible
constant real-linear transformation (multipliers −1 and −i).
On distinct parameters set

    g_j=(s_{j+1}−s_j mod 1) in (0,1).

At h=1/2 the degree modulo two of (F,g₀−h) on the isotopy,
using four parameters and time, is precisely the parity of the
side winding. Indeed its zeros are compact away from all
collisions and time ends. Eliminate g₀ by setting s₁=s₀+h.
On the remaining domain the complex residuals are equivalent
by a fixed invertible transformation to actual z₂,z₃ minus the
two predicted corners. Eliminate the two curve parameters by
positive Jordan charts to get the two signed distances, in
either order. Explicitly, in the moving plane chart taking
the curve to the parametrized unit circle, replace both actual
and predicted points by their chart images before subtraction.
The ambient isotopy to the chart preserves equality throughout.
At a contact the predicted
points have unique angular coordinates nearby. Subtract those
angles from their respective free curve parameters and eliminate
these two coordinates. The remaining radial differences change
to signed distances by interpolation with matching signs.
The mod-two boundary formula on (s₀,t) now gives the winding
difference at the time ends. At the ellipse the fixed-gap pair
is antipodal. Its two positive predictions cannot both lie on
the ellipse. In fact with z₀=Z and z₁=−Z the predictions
Z−2iZ and −Z−2iZ cannot both be in the closed ellipse, since
the sum of their squared elliptical norms exceeds two.
Thus its test misses the closed first quadrant and has winding
zero. At γ the winding is the desired one.

## The integer weight vanishing at collapse

On the distinct locus put

    N=Σ g_j,       w=N−#{j:g_j>1/2}.

Here N is a locally constant integer (one, two, or three).
The weight w is invariant under cyclic relabeling. To see that w vanishes whenever all four parameters lie in
an arc shorter than half a turn, lift them to this arc and sum
the consecutive differences.
Exactly the negative differences were corrected by adding one.
This observation is independent of their order.

At the ellipse there is exactly one square modulo cyclic
relabeling, with w=1. To see simplicity as well, write a
parallelogram as center O and half-diagonals U,V. For elliptical
quadratic form H, its four equations are equivalent to

    H(O,U)=H(O,V)=0, H(O)+H(U)=H(O)+H(V)=1,

using also H for the polarized form. With V=iU and U nonzero
the first two eliminate O invertibly. The other two give
H(U)=H(iU)=1, with four simple solutions on the bisectors
of the axes. This verifies simplicity in the parameter test
too, by eliminating the independent regular ellipse constraints
in the eight real vertex coordinates. The four vertices have
positive order and all consecutive parameter gaps below 1/2.

## Finite parity accounting

Work on the four-torus times the time interval. Delete only
a small open neighborhood of total collapse contained in the
short-arc region, taking its boundary there too. One can use
a permutation-invariant finite union of small grid boxes with
the diagonal in its interior and retain the exterior closed
grid subcomplex. On this retained compact set all actual zeros
are distinct. Take a relabeling-invariant open neighborhood
of them relative to the subcomplex with closure still in
distinct parameters. Away from it the residual norm has a
positive minimum. Thus no small perturbation has zeros there.
The artificial boundary lies where w vanishes identically.
All actual h-cut zeros are retained.

Approximate F on this neighborhood by a cyclically equivariant
piecewise affine test in general position, using a fine invariant
triangulation (subdivide the cubical grid by flags of faces).
Use linear interpolation of vertex values, perturbed by tiny
generic vectors at one vertex per orbit and transported by the
linear action elsewhere. All simplices near the zeros have
independent vertex choices within that simplex, since the
cyclic action is free on the compact distinct neighborhood and
the mesh is sufficiently fine. Elsewhere one may use unperturbed
values. Choose the perturbed orbits to include all vertices of
simplices meeting a smaller neighborhood of the zeros. Subdivide
also at the affine gap walls g_j=h before generic interpolation.
In the distinct locus these are ordinary affine cuts modulo
one. Distinct walls meet in codimension at least two. The
cyclic action permutes them. A common invariant subdivision
is obtained by including the periodic affine cuts on every
grid box and taking flags again.

For clarity, on each simplex generic affine values miss zero
in dimensions below four and have rank four on simplices of
dimension at least four, with isolated intersections in
dimension four. These are finitely many open dense conditions
by affine linear algebra. Thus the zeros in each five-simplex
are empty or a straight segment with ends in interiors of
four-faces. Count segment ends in the free cyclic quotient,
weighting each segment by w modulo two on its interior.
Each segment contributes zero in total. Ordinary internal
faces cancel between the two incident segments. A cut face
has precisely one g_j=h and leaves one contribution, since
the two weights differ by one. Each such face orbit has exactly
one representative with g₀=h. Their parity is the mod-two
degree of the protected slice by small-perturbation invariance.
The artificial boundary gives zero regardless of how segments
end there. At time one there are no retained roots. At time
zero the simple ellipse orbit contributes one modulo two by
local degree invariance on its four disjoint translates.
Thus the protected slice is odd.

The same accounting works for each cyclically invariant collection
of parameter orders because the order
cannot change on a segment or at a face in the distinct locus.
Consequently the positive order contributes odd degree and
every other orbit of orders contributes even degree. The localization concerns the four-mark isotopy test. The two
signed distances alone do not specify an order. The argument
does not exclude a collapse through arbitrarily short arcs.

## Signed version with extra balance cuts

Here is a signed refinement without any orientation convention on
a nonorientable quotient. Orient the ambient variables by s₀,s₁,s₂,s₃,t,
the residuals by F in the displayed order, and use the following
real scalar as last equation whenever a cut degree is taken. Put

    A = g₀−g₁+g₂−g₃.

For a cyclically invariant collection of orders let D be the signed
degree with last equation g₀−1/2. Write B for the sum of degrees with
last equation A−b at levels b halfway between successive possible
integers −N,−N+2,...,N, on each N piece separately. Thus for N=1
use zero. For N=2 use ±1. For N=3 only zero can occur since
|A|<2. In forming B count only two label choices per cyclic orbit
of balance contacts, identifying labels under the half-turn.
This is an integer since the half-turn preserves both orientations
and the scalar. A further single rotation preserves the combined
degree sign by reversing both variables and scalar, so B is even.
Equivalently take the full rooted sum and divide by two. These
degrees are protected at collapse because A approaches an integer
of parity N. Arrange by a slight increasing reparametrization that
the ellipse has no balance tie, keeping all gaps below a half.
Its winding at the half-gap stays zero by compactness.

Use the weight

    H(A) − Σ_j (−1)^j 1_{g_j>1/2},

where H rounds to the nearest integer in −N,−N+2,...,N.
It vanishes sufficiently near total collapse by the same lifted
difference argument and changes sign under a single rotation.
It is used only away from the walls. Refine the grid by all the
balance cuts as well. They are affine on distinct-order chambers
and their normals are not proportional to any one gap-wall normal.
Alternatively apply the oriented boundary formula separately to
each threshold. The final weighted endpoint count minus the initial
one equals twice the full rooted sum of the balance degrees minus
four times D. Indeed the orientation on a regular segment is chosen
so that its forward scalar change has the degree sign, since the
first four rows are the residual. The jump of H is two. Each next
gap contributes the same sign after multiplying by its alternating
coefficient, since a single rotation reverses the four variables
and preserves the complex residual orientation. This calculation
uses only oriented affine simplices glued across faces.

The final count is zero, and at the initial ellipse the weighted
count is four times a sign e for the positive order and zero for
the others. Here e is the rooted ellipse degree in the four curve
parameters times H(A) for that root. Rotation preserves this product.
Consequently

    D = B + e    on the positive order,
    D = B        on invariant collections of remaining orders.

The same formulas apply to an invariant clopen label on the genuine
isotopy zeros, with e present only for the label containing the
ellipse orbit. For instance the positive polygon comparison is
locally constant by moving-mark corrections in disjoint disks
and is invariant under cyclic relabeling. On each compact retained
grid region separate the clopen labels by disjoint neighborhoods
before perturbing. No extension to collapse is necessary.

An obstruction to a simpler signed refinement appears on the
positive order the alternating threshold sum tends to +1 or −1
according to the parity of the unique long gap. A single constant
correction cannot cancel both. The added balance degrees are on
intermediate embeddings, not automatically on the final curve.
