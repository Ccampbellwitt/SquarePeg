# Anchored square degree from a radial connector

## 1. Statement

This paper-level theorem complements PR126's annular contrast certificate. It does not require angular contrast reversal, radial graphs, differentiability, or explicit winding laws.

Translate the reference center to zero and rotate the reference anchor direction to angle zero. Let R>0, 0<e<=R/200, and b>=0 with b+20e/R<pi/4. For j=1,2,3 let C_j be a continuous embedded proper crosscut of the polar rectangle
  j*pi/2-b-20e/R <= arg z <= j*pi/2+b+20e/R,
  R-16e <= |z| <= R+16e.
A proper crosscut here joins the two angular edges, with its interior in the open rectangle. Each C_j lies in the thinner radial band R-e<=|z|<=R+e. Use the indicated real angle lifts. The three angular windows are disjoint.

Let P:[0,1]->C be a continuous connector in the remaining angular window |arg P(t)|<=b and radial band R-6e<=|P(t)|<=R+6e, with |P(0)|=R-6e and |P(1)|=R+6e. Its argument and radius may backtrack. Then the union of P([0,1]) and C_1,C_2,C_3 contains an exact square of circumradius at least R-2e and side at least sqrt(2)*(R-2e).

If a longer connector crosses these radial levels in either direction while remaining in the angular window, select a subinterval using a first hit of the destination level and the last preceding hit of the starting level; reverse orientation if needed. It is enough for the selected part to satisfy the hypotheses. In applications all four arcs must be subsets of the ORIGINAL curve to give an inscribed square on it. No such extraction from general winding concentration has yet been proved.

## 2. Signed distances

For each C_j define F_j(z) on its open polar rectangle as the Euclidean distance to the compact arc, positive in the component adjoining the outer radial edge, negative in the component adjoining the inner edge, and zero on the crosscut. Proper crosscut separation gives those two components. The function is continuous, including on the zero set, which is precisely C_j.

For r=|z|, the elementary bound from PR126 is
  |F_j(z)-(r-R)|<=e.                                         (1)
Indeed in the outer component the inward radial segment must hit the arc, at radius at least R-e. This gives the upper bound F_j<=r-R+e, and the reverse triangle inequality gives F_j>=r-R-e (trivial when the latter is negative). In the inner component the outward ray segment gives the analogous bounds for -F_j. At a contact the same estimate follows from the radial band. This uses no uniqueness of radial intersections. The proof is repeated here so the certificate is independent of the other new theorem's contrast hypothesis.

## 3. A square with one fixed anchor

Write P(t)=p(t) exp(i phi(t)) with the continuous angle lift in [-b,b], and a(t)=p(t)-R, so a lies in [-6e,6e]. Choose free parameters u,y in [-2e,2e]. Put x=a+u and
  C=exp(i phi)*(x+i*y).
This is the center of the square whose first vertex is P. Its remaining vertices are
  Q_j=C+i^j*(P-C), j=1,2,3.
The four points are always an exact geometric square. Its circumradius equals
  |P-C|=sqrt((R-u)^2+y^2)>=R-2e>0.
In the coordinates rotated by phi+j*pi/2, the parallel and perpendicular coordinates of Q_j are as follows:
  j=1: R-u+y, -(x+y);
  j=2: R-a-2u, -2y;
  j=3: R-u-y, x-y.
These follow directly by expanding (1-i^j)C+i^j P. The signs of the perpendicular coordinates do not matter for the radial estimates, but the displayed signs are the actual rotated coordinates.

Since |x|<=8e, the parallel coordinates differ from R by at most 10e and all perpendicular coordinates have absolute value at most 10e. Thus the parallel coordinate A_j is positive and >=R-10e. Writing B_j for the perpendicular coordinate, rationalization gives
  |Q_j|=A_j+b_j,
  b_j=B_j²/(sqrt(A_j²+B_j²)+A_j),
  0<=b_j<=100e²/(2(R-10e))<=60e²/R.
Hence R-10e<=|Q_j|<=R+10e+60e²/R<R+11e. The angle of Q_j differs from phi+j*pi/2 by at most atan(10e/(R-10e))<=11e/R. All vertices lie strictly in their respective open polar rectangles throughout the parameter box. In particular the signed distances are well defined even at the parameter faces.

## 4. Three-dimensional degree

Put f_j=F_j(Q_j), j=1,2,3. These are continuous on the box (u,y,t) in [-2e,2e]^2 x [0,1]. By (1) and the radial expansion, with E=e+60e²/R,
  |f_1-(-u+y)|<=E,
  |f_2-(-a-2u)|<=E,
  |f_3-(-u-y)|<=E.
Set
  U=-(f_1+f_3)/2,
  Y=(f_1-f_3)/2,
  Z=f_1+f_3-f_2.
The three transformed coordinates vanish simultaneously exactly when f_1=f_2=f_3=0. Their errors satisfy
  |U-u|<=E, |Y-y|<=E, |Z-a|<=3E.
Because 200e<=R, E<=1.3e. Thus U has strict opposite outward signs on the u faces, and Y has them on the y faces, uniformly in all other variables. On the t=0 face a=-6e, so Z<0; on the t=1 face a=6e, so Z>0. The bound 3E<6e supplies the strict margins. No monotonicity of a(t) or phi(t) is used.

The three-dimensional Poincare–Miranda theorem gives a zero of (U,Y,Z) on this compact box. It follows from Brouwer's fixed point theorem by considering the coordinatewise clipped map v -> clip(v-F(v)) after rescaling the box: the strict outward face signs forbid a fixed point on its boundary, and an interior fixed point has F(v)=0. At the zero each Q_j lies on its designated original crosscut, and P is already on the connector. The circumradius estimate in Section 3 proves the claimed nondegenerate side bound.

## 5. Relation to the global concentration program

The certificate requires three angular-crossing arcs with small radial variation in the same annulus and a fourth original-boundary connector with sufficiently large radial sweep in the remaining angular window. It works without the contrast reversal of PR126 and is more general in the form of each crossing arc than the explicit affine-track connector arguments in PR102-103. It is not asserted to include all geometries covered by those earlier lattice certificates: a connector spanning one pitch may be too short for the present radial margin, even if the tracks wind many times. The same conclusion does not follow from four isolated perpendicular-ray contacts.

For a fixed original Jordan curve any one instance yields an exact positive-size square even if the annulus is tiny. If such instances occur only on varying approximants, the relative size bound does not establish a positive absolute noncollapse scale. The alternating radial order and small within-pair gaps of PR125 do NOT by themselves give thin annular crossing arcs, a connector with the required sweep, or the angular padding. We still need to derive one of these Euclidean certificates from the global winding obstruction or find a different exact-square mechanism. The theorem does not force squares for arbitrary paired winding arcs or solve the general conjecture.

Supporting Lean declarations in SignedContact.lean verify the three-contact transform, error budget, strict thin-annulus inequalities and scalar radius bound. Crosscut separation, signed distances, Euclidean vertex estimates, and Poincare–Miranda remain paper-level and require independent verification. No full Lean proof or literature-priority claim is made.
