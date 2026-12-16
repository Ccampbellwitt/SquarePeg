# Signed window counts and the jump of the side angle

Paper theorem. The two orders of the [actual-sign count](2026-12-15-c4-actual-sign-parity.md)
give a signed version of the [side winding](2026-12-15-c4-shared-vertices.md)
in every window with regular ends. Here the signs of the missing vertex and
the signs of the Jacobians play separate roles. We sum over **all** arc
winding labels and include squares of all cyclic orders in the proof.

## 1. Window and conventions

Let γ be a positively oriented Jordan parametrization of period one.
Let ρ denote signed distance, positive inside. Take a lifted closed
interval W = [l,r] with l<r in an open parameter arc U of length less than one.
Assume the following.

* γ is regular C¹ on neighborhoods of l and r.
* For some η>0 there is no square whose four parameters lie in any
  subinterval of U of length less than η.

There is no smoothness hypothesis between the two end neighborhoods.
Squares meeting the rest of the curve are allowed.

At parameter span h>0 use (s,t) in W × [0,1] with its indicated
orientation. Put A=γ(a), B=γ(b), C=γ(c), where

    (a,b,c) = (s,s+th,s+h)    for ABC,
    (a,b,c) = (s+h,s+th,s)    for CBA.

Set F=C−A−i(B−A), Q=B+C−A and q=ρ(Q). For each order take the
integer Brouwer degree of F at zero restricted to q>0, using the
ordinary complex orientation. Write D₊ for their sum and D₋ for
the corresponding sum on q<0. These degrees use open isolating
neighborhoods of the indicated compact roots, so singular roots
and continua are allowed.

For X=γ(s), Y=γ(s+h), w=Y−X, α=(1+i)/2 and β=(1−i)/2, form

    S(s,h) = (ρ(X+iw), ρ(Y+iw)),
    T(s,h) = (ρ(X+αw), ρ(X+βw)).

Write J_S and J_T for their windings about zero in turns as s
**increases** from l to r, closing by the straight segment from the
final value back to the first. For all sufficiently small h>0 the
closing segments lie in the open first and fourth quadrants,
respectively. Equivalently, lift the angle continuously, starting
in the indicated quadrant, and count the integer shift of its
quadrant at the other end.

**Window identity.** All these integers are defined and independent
of h for h sufficiently small. In the displayed conventions,

    J_S = D₊ = −D₋,       J_T = 0.

The same assertions hold on the whole parameter circle if squares
of sufficiently small parameter span are excluded globally. In that
case the paths are already closed and there are no regularity
hypotheses.

To see the boundary protections, use uniform continuity of γ and
its inverse on the image. Every tested square at sufficiently small
span has four parameters in U in an interval shorter than η, even
if the test specifies only a side or a diagonal. Thus neither S
nor T vanishes, and q never vanishes on F=0. Injectivity excludes
F=0 at t=0,1. Near regular ends, in suitably rotated coordinates all
forward secants have angle in a cone of width less than π/4 about
the positive horizontal direction. Take the cone symmetric with
half-width less than π/8. This excludes middle triangles, since
the rays from B to the other two points then make an angle greater
than 3π/4. It also puts S and T in the stated quadrants. Indeed,
relative to X the shifts through ±π/4 lie strictly above and below
the graph, and translating either X or Y by iw goes above it.
No other portion of the curve enters a sufficiently small chart.
The same protections on compact positive span ranges give
constancy by homotopy and excision.

## 2. Controlled smooth approximation

Here are details to ensure that no extra counts enter through the
two ends when smoothing. They may be skipped for the circle version.

First straighten a smaller collar about each end. In graph coordinates
with origin at the end and tangent horizontal write y=f(x), with
f(0)=f′(0)=0. Replace f by

    (1−τ χ(x/a)) f(x),   0≤τ≤1,

where χ is a fixed smooth cutoff equal to one on [−1,1] and zero
outside (−2,2). Keep the x parametrization. As a decreases the
derivatives on the modified portions tend uniformly to zero, by
the bound on f′ and the mean value theorem. Work in disjoint
graph charts so this remains a family of positive embeddings.
All sufficiently short squares involving a modified parameter
would lie in one of the narrow graphs, uniformly in τ. This follows
either by parameter span or by compactness and injectivity for
the whole family. Such a graph contains no square, since it
admits no pair of perpendicular secants. Unchanged small squares
are excluded by hypothesis. Hence all the boundary protections
in §1 persist for common sufficiently small h throughout this
deformation. Signed distances vary continuously here. Away from
the moving curve this follows from winding invariance, and on
it from continuity of distance. Thus the integers are unchanged.

For the resulting curve choose smooth regular embeddings converging
uniformly everywhere and in C¹ on smaller fixed collars. One
construction uses a Riemann map φ of the disk to the interior,
extended homeomorphically to the boundary by Carathéodory's theorem.
Across the straight subarcs Schwarz reflection makes φ analytic
with nonzero derivative. In a small chart the two open halves map
to opposite sides of the line, so the extension is locally injective.
Write the parametrization as φ(exp(iθ(s))) for an increasing lift
θ with increment 2π. It is regular C¹ on the smaller collars.
Smooth θ by convolution, mixing in a vanishing positive fraction of
2πs to ensure positive speed. For these lifts θₙ and radii rₙ↑1
use φ(rₙ exp(iθₙ(s))). This gives the stated convergence. The same
construction without any collar condition works on the circle.

Take a further arbitrarily small smooth perturbation at each stage
so that all ordered squares are transverse in the four vertex
parameters. Independent motions near four distinct parameters
make the two complex square equations submersive. Ordinary
parametric transversality applies away from collisions, and
compact local graph exclusion for each regular embedding, stable
under sufficiently small C¹ perturbations, keeps squares away from
collisions. Thus there are only finitely many squares at each stage.
No triangle transversality on the top span slice is needed.

Fix h sufficiently small as in §1. Uniform convergence preserves
all integers there on this fixed slice. In particular the signed
distances converge uniformly on compact sets, by endpoint distance
convergence and constancy of winding away from the limit curve.
At the window ends all spans 0<h′≤h retain the graph protections
by C¹ convergence on the collars.

**Locality of the orbit count.** On these approximants consider
any square tested by a side, a diagonal, or a middle triangle with
s in W and 0<h′≤h. Its four parameters must cluster in an interval
of length tending uniformly to zero as the approximation improves.
Otherwise a subsequence would limit to a tested square of positive
span on the straightened curve, or to distinct parameters at a
single point. Both are excluded. The cluster cannot approach
either end, by the common narrow graphs. Thus eventually each
orbit that contributes at all has its entire cluster in the
interior of W, with span strictly less than h. On the circle use
the linear order following the unique gap longer than half a turn.
In particular every admissible representation of a given orbit
is counted in the same window.

## 3. Oriented counts

Fix such a late approximant and take ε₀>0 smaller than all relevant
parameter gaps, so small that the lower slice h′=ε₀ has no middle
triangles and S,T stay in their regular quadrants. This is possible
by smoothness and compactness. In coordinates (s,t,h′) on the
box with ε₀≤h′≤h, the degree of (Re F, Im F, q) is the degree of
its normalized boundary map to the unit sphere. At the north pole
only the top face contributes. Its orientation is (s,t), and
the first two coordinates orient the sphere there. Thus this
degree equals the q>0 top degree. At the south pole the same
calculation gives minus the q<0 top degree. This boundary argument
also follows by excision in a small hemisphere, without regularity
on the top. Sum over both orders. On the (s,h′) rectangle the top
face is traversed with s **decreasing**, so the degrees of S,T
are −J_S,−J_T. The other three edges for each map lie in a single
open quadrant. With periodic s the same boundary orientations apply.

For one unlabelled square write P₀,P₁,P₂,P₃ in geometric
counterclockwise order starting at the earliest parameter, and
write uⱼ for the four parameters in this labeling. Use cyclic
subscripts. Let e be the sign of the real determinant of

    R₂ = P₂−P₁−i(P₁−P₀),
    R₃ = P₃−P₀−i(P₁−P₀)

in variables (u₀,u₁,u₂,u₃). Moving the initial label to j changes
the sign to eⱼ=(−1)ʲe. Indeed the cyclic permutation acts on
the four real input coordinates with sign (−1)ʲ, and any two
of the complex-linear systems used here with the same kernel
are related by an invertible complex-linear output change of
positive real determinant.

For the next calculations relabel j as 0. At each eliminated
vertex use positively oriented target coordinates along its
tangent and left normal, in that order. Differentiation of ρ
there takes the left normal component, since the approximant is
smooth and positive.

* For the middle triangle take (A,B,C)=(P₀,P₁,P₃). Use the
  complex pair (F,P₂−Q)=(R₃,R₂−R₃). The change of inputs
  (s,t,h′,u₂) to (u₀,u₁,u₂,u₃) has determinant −h′ for ABC
  and +h′ for CBA. Eliminating u₂ by the tangent row of the
  second equation contributes the cofactor sign (−1)^(3+4)
  and a positive speed. The remaining normal differential is
  −dq, canceling this cofactor sign. Thus the contribution to
  D₊ is −eⱼ for ABC and +eⱼ for CBA.
* For the forward side (P₀,P₁) use (R₂,R₃) and variables
  (s,h′,u₂,u₃), an orientation preserving input choice. The
  eliminated tangent rows 1,3 and columns 3,4 give a minus sign.
  The two remaining normal differentials are the negatives
  of the two side residual differentials in **reverse** order.
  This cancels the minus sign. The contribution to the rectangle
  degree is eⱼ, hence to J_S it is −eⱼ.
* For the diagonal (P₁,P₃) take the equations
  (P₀−βP₁−αP₃, P₂−αP₁−βP₃). They have the same complex kernel
  as (R₂,R₃). The input change from (s,h′,u₀,u₂) has fixed
  permutation sign, and eliminating the two tangent rows leaves
  the two diagonal residuals with a fixed order and sign. Thus
  the contribution to J_T is a fixed sign times eⱼ. Exactly two
  j have uⱼ₊₁<uⱼ₋₁, one even and one odd. These cancel.

There is also a direct local check in [OrientedWindow](../SquarePeg/OrientedWindow.lean).
For the tangent velocities a,b,c,d at the four geometric labels,
use det(v,w) as the left normal functional at v applied to w, scaled
by the positive speed. Thus the scaled determinant for S is

    det(d,(1−i)a) det(c,(1+i)b) − det(d,ib) det(c,−ia).

It negates under cyclic rotation. The analogous determinant for T
on the ordered pair (1,3) is half of this one. In the triangle
equation the complex row in the parameters of (0,1,3) is
((i−1)a,−ib,d), and the real row for q is
(−det(c,a),det(c,b),det(c,d)). The determinant equals the negative
of the displayed side determinant. The changes to (s,t,h′) give
factors h′ and −h′ in the two orders. These statements include
arbitrary tangent speeds and do not use a numerical sign test.

For clarity, return to the original labels and sum (−1)ʲ over j
with uⱼ<uⱼ₊₁ for the side, uⱼ<uⱼ₊₁<uⱼ₋₁ for ABC, and
uⱼ>uⱼ₊₁>uⱼ₋₁ for CBA. Direct enumeration gives

| parameter order | side | ABC | CBA |
| --- | ---: | ---: | ---: |
| 0123 | 1 | 1 | 0 |
| 0132 | 0 | 1 | 1 |
| 0213 | 2 | 1 | −1 |
| 0231 | 2 | 1 | −1 |
| 0312 | 0 | 0 | 0 |
| 0321 | 1 | 0 | −1 |

The side column equals ABC minus CBA. This identity also follows
without enumeration. For distinct x,y,z the indicator of x<y<z
minus the indicator of x>y>z equals [x<y]+[y<z]−1. In the
alternating sum the diagonal comparisons cancel in opposite pairs.
This is the order argument formalized by `orbit_sum`. Multiplication by −e and
summation over orbits proves the identity on the fixed slice,
hence on the original window.

## 4. Isolated pivots and tests

Suppose γ is regular C¹ in a punctured open parameter interval
about p, and the local square exclusion in §1 holds there including
p. Every closed window around p strictly inside that interval,
with p in its interior, gives the same jump at sufficiently small
spans. The span cutoff may depend on the window. Indeed on compact
subintervals away from p the graph argument excludes middle
triangles uniformly, and the side angles stay in the first
quadrant. Thus one may also localize the middle parameter b
instead of s in any fixed such window. On comparing two windows,
all roots are eventually confined to their common interior, since
|b−s|≤h. After this common localization the coordinate change
from (s,t) to (s,b) at fixed h preserves degree, with determinant h>0.

Consequently an odd **combined** local degree for either missing
sign gives an odd jump of the side angle and zero diagonal jump.
An odd selection in just one order or one winding vector does
not imply this. The identities add across regular cuts by
concatenation with the closing segments in one quadrant. In
particular for a curve regular except at finitely many points
with global small-square exclusion, the sum of their jumps is
the side winding at small span. This gives no reason for the
individual jumps to vanish or to occur in canceling pairs.

For a regular graph window all four integers are zero. For a
nonzero test use the two spiral arms

    γ(s)=|s| exp(i(δ [s<0]−k log|s|)),    γ(0)=0,

completed by the increasing unit-circle arc from γ(1) to γ(−1).
In the [local spiral certificate](2026-12-16-c4-spiral-degrees.md) with δ=4π/5 and k log√2=−π,
the signed sums for the two orders together are D₋=1, D₊=−1.
The certificate also tests both orders at the opposite pitch
with the same δ. This excludes every square on the two arms.
Indeed take its earliest vertex A and list its two neighbors B,C
in increasing parameter order. If C=A+i(B−A) this is an ABC test.
Otherwise the reflection z ↦ exp(iδ) conj z sends γ_{k,δ}(s)
to γ_{−k,δ}(−s), giving a CBA test at the opposite pitch. In
both cases the fourth vertex would belong to the tested arms.
Thus J_S=−1 and J_T=0 for every window around the pivot with
closure in the open arms, at sufficiently small spans. This
application depends on the separate spiral certificate.

The integer equality alone does not give the two residuals a
common zero. The [word comparison](2026-12-16-c4-side-word.md)
retains the order in which the two axes were crossed. The
[relative label](2026-12-16-c4-side-index.md) also compares
the angles at the two sides of the very same triangle.
