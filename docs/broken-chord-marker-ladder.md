# Midpoint-free diagonal marker winding ladder

**Conditional paper-level degree extension under square exclusion
and the actual compact/clopen marker-product hypotheses.**
This removes the midpoint wall for a complete SUM of winding-label
fibers, not the odd designated half-fiber of the midpoint ladder.
It does not supply positive-size fourth contact.

## 1. Replace the diagonal chord by two true legs

Normalize Y=0, Z=1, X=i, W=1+i. The actual marker M on the
opposite boundary arc missing Y has coordinates lambda*(1+i),
0<lambda<1. Write sigma=+1 for positive boundary order X,Y,Z
and -1 for reverse. Use positive-boundary windings n_Y=N
and q_Y=q of the opposite arc closed by chord XZ, as in
[observer-markers](observer-markers.md). Denote the opposite
arc, positively oriented, by L_0, and its complementary arc
through Y by N_0.

The usual closed loops with diagonal closing chord have
indices k_L,l_N about a ray point off Gamma and chord. Put
delta=1 below lambda=1/2, 0 above. Instead define:

* L' follows L_0 on the boundary, returning along the two
  straight true legs through Y in the appropriate orientation.
* N' is the sum of the two closed paths obtained from the
  complementary boundary subarcs incident to Y, each closed
  by its own straight true leg, positively oriented.

Write k',l' for their windings. The straight leg paths cancel in
the sum, so k'+l'=w, the inside indicator of the ray point.
All straight legs are on the coordinate axes and miss the open
diagonal ray. For lambda>0 the replacement reading is therefore
regular even at lambda=1/2 except at actual boundary hits,
where the complementary loop reading remains regular.
Off the old chord,
    k'=k_L+sigma*delta,   l'=l_N-sigma*delta.
This follows from the difference of closing paths, the signed
straight triangle X,Y,Z, of index sigma inside and zero
outside. No old reading is presumed defined on the chord.

Use J'=2k'-w=w-2l'. For each integer ell the odd threshold
j=1-2ell selects exactly the L_0 hits with l'=ell: near such
hits l' is locally constant and J'=w-2ell, so its binary
indicator B_j=1[J'>=j] is exactly w at off-boundary points.
All other L_0 hits have locally constant B_j. At a
complementary N_0 hit k' is locally constant and 2k'-w can
change only at an even threshold, so B_j extends locally
constantly there as well. This includes the midpoint if
it is a genuine boundary hit.

The selected L-hit set for fixed ell is compact on each actual
positive base band: the opposite arc is away from Y, W is
off Gamma, and l' at an L-hit comes from closed paths avoiding
that mark. There are no simultaneous L/N hits on the open
ray, since their common endpoints X,Z are off it. Finite
clear-ended interval isolation and telescoping B_j give
the signed scalar ray degree of the complete selected class,
including nonisolated roots.

Near Y, k_L=N (L_0 and its diagonal closure avoid Y), hence
k'=N+sigma. Both possible off-boundary values J'=2(N+sigma)-w
give B_j=1 exactly when ell>=1-N-sigma. At W the triangle
closing-path correction vanishes, k'=q, and B_j=1 exactly
when ell>=1-q. Thus the complete L-hit fiber of reading ell
has signed ray-parameter degree
    D_ell = 1[ell>=1-q] - 1[ell>=1-N-sigma].
It is independent of the prediction sign, midpoint's membership
in Gamma/K, and old midpoint K reading. Only finitely many
ell have nonzero mass, whose sum q-N-sigma is -sigma times
the full diagonal marker count.

As in the midpoint ladder, eliminate the unique true boundary
parameter in the joint residual g(v)-lambda(W-Y)-Y, or eliminate
the affine lambda coordinate by division by W-Y. This gives
the same mod-two degree for the actual boundary-parameter
marker fiber. Both steps are ordinary local product/excision
on the complete compact clopen class; no transverse
intersections or unchecked signed convention are assumed.

For fixed original actual n,q,order, each ell class is a
globally clopen complete fiber on positive triangle bands
of constant parity D_ell. Marked joint degree is the base
degree multiplied by that parity. No artificial midpoint
exclusion is needed. Further splitting by half, K, or a
chosen marker does not retain this complete-fiber formula.

## 2. Kite labels and the narrow odd sum-zero fiber

The actual noncollinear subtriangles Y,M,X and Y,Z,M have
the same cyclic sign sigma as the original triangle for all
lambda>0, including lambda=1/2. Write a for X's opposite-arc
winding in the first, b for Z's in the second. Write p for
the Y winding in the first, so the second has Y winding N-p.
Indeed adding the closed opposite arcs at Y differs from
L_0 closed by XZ by the straight triangle Z,M,X. That
triangle excludes Y (all its marks have positive x+y),
also in the degenerate midpoint case.

The two M-observer windings are precisely the indices of the
closed subpaths making up N', hence sum to l'. Each new
subtriangle has total positive-boundary true winding
(1-sigma)/2 by the chord identity. Thus
    a+b = 1-sigma-N-l'.
This holds on actual marked roots including the midpoint.
The entire class of fixed a+b has the constant degree from
Section 1 with the corresponding ell=l'. Individual
a,b,p are locally constant actual geometric labels; a
degree of their sum does NOT specify individual degrees.

For the narrow exterior positive-order class with N=q=0,
sigma=+1, the only odd complete fiber is l'=0, equivalently
a+b=0. Its signed ray mass is -1; every other fixed sum has
zero signed mass. This gives a global proper odd marked
product from an original odd narrow exterior class even
across midpoint contacts. Where old K is defined, the
designated odd half-fiber of the midpoint ladder has a+b=K+delta.
For extreme K that sum is nonzero and its odd half mass is
canceled by the other half at the OTHER complementary index
giving the same a+b. Keeping only the designated half loses
this global midpoint-free cancellation.

On the narrow sum-zero fiber b=-a; the two Y windings are
p,-p, and the M windings are -(a+p),a+p. For a fixed complete
globally clopen marked refinement, nonzero a makes X,Z both
wide in their true kite subtriangles, nonzero p makes Y wide,
and nonzero a+p makes M wide. Width is a genuine observer-angle
condition in these noncollinear triangles even though the
subtriangles are generally not right isosceles. It implies
avoidance of all support cuts.

When a,p are both nonzero all three original true marks
X,Y,Z are protected and every TRUE-pair directed degree of
that refinement vanishes by the three-support theorem. Such
classes cannot contribute odd true-pair degree. If a is
nonzero and p=0, X,Z,M are protected and share the same gap
color: the two acute-middle true-pair degrees agree with
each other and with d_YM, and the true right-angle-middle
degree is zero. If a=0,p nonzero, Y,M are protected and
d_YM=0, while other true-pair degrees need their own
calculation. If both vanish, none of these four marks is
proved intrinsically wide by these labels alone. An individual
refinement need not inherit the full unrefined parity pattern.

## 3. A pure support lemma for every open diagonal marker

Given a genuine positive square triangle and marker
M=(1-lambda)Y+lambda W, 0<lambda<1, suppose M is a support
of H=conv(Gamma). Take a nonzero supporting affine functional
F with F(x)<=F(M) on H. If F(Y)=F(M), the marker relation
gives F(W)=F(M). The square relation X+Z=Y+W then gives
F(X)+F(Z)=2F(M), so both equal F(M). All three true
triangle vertices would lie on a supporting line, impossible.
Thus F(Y)<F(M), which forces F(W)>F(M). In particular W
lies outside H.

All three predicted q windings are then zero, since their
closed boundary-and-chord loops lie in the convex set H and
can contract there avoiding W. Therefore any fixed
nonzero original q vector forces the open diagonal marker M
to avoid EVERY support, even for exterior prediction and
lambda>1/2. If also n_Y is nonzero, Y and M are both
protected, so d_YM=0 in every globally clopen such marked
selection. This is a particular degree row constraint, not
immediate vanishing of all marked rows.

## 4. Exact arbitrary extreme midpoint K at a right-angle support

The old extreme K cannot be excluded by a local support/angle
argument. For any integer m take the positively oriented convex
quadrilateral
    Y=(0,0), Z=(1,0), D=(3/5,3/5), X=(0,1).
Its original triangle has n=q=(0,0,0), W=(1,1) exterior,
and C_0=(1/2,1/2) strictly inside the quadrilateral. The
opposite cap Z--D--X closed by chord XZ has winding zero
immediately below C_0 on the ray, so initial old K=0.

Let O=(1/4,3/4), and perform the exact radial twist centered
at O with rotation f(r) turns:
    f(r)=m                         for r<=2/5,
         m*(9/20-r)/(9/20-2/5)      in the annulus,
         0                         for r>=9/20.
The map is z -> O+exp(2*pi*i*f(|z-O|))*(z-O).
It is a plane homeomorphism (inverse uses -f, radius fixed),
identity inside the inner disk and outside the outer disk.
The inner disk contains X and C_0 at distance sqrt(1/8)
and D at distance sqrt(29/200), each <2/5.
The outer disk excludes Y,Z,W and lies strictly in x+y>0,
since its center has sum 1 and maximum sum deviation
(9/20)*sqrt(2)<1. Thus Y remains a hull support. Original
triangle vertices, W and C_0 are fixed by the homeomorphism.
W stays exterior, C_0 stays strictly inside.

The arc L_0=Z--D--X enters the inner disk once (straight
segment Z--D, then D--X entirely inside). Its winding
difference after twisting, with original/final straight
closing chord unchanged, is m about every point of the
inner disk: calculate the lifted polar angle increment
about O through the annulus, whose extra increment is
2*pi*m; the annulus difference loop stays outside the
inner disk, so its winding is constant about points inside.
Thus immediately below C_0 the new K is exactly m.

Windings n_Y,n_Z do not change since those observers are
outside the twist disk; n_X is unchanged because its opposite
arc Y--Z misses the disk. All q windings stay zero since
W is outside the disk. These arguments compare unchanged
original/final straight chords, with arc difference loops
supported in the disk. The new boundary is Jordan and
realizes the exact original narrow exterior labels at a
support right-angle vertex, with midpoint clearance and
arbitrary extreme K, hence its designated odd half-marker
fiber. There is no global square exclusion, global odd
continuation, or anchored triangle degree assertion for
these examples: they refute only a local impossibility of
extreme K from support geometry.

Independent Erdos paper audit; no numerical solver used.
