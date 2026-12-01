# Opposite-vertex index certificate without an exact phase field

## 1. Statement

This paper-level theorem replaces the auxiliary exact-membership spatial phase of PR133–134 with a direct geometric winding-index certificate. It requires the periodic two-contact face conditions; it does not derive them from arbitrary Jordan winding.

Let Gamma be a planar Jordan curve, X=[-d,d]^2 with d>0, and t in [0,1] with endpoints identified. Suppose there is a continuous periodic family of nondegenerate Euclidean squares on X x [0,1], with cyclic vertices P,Q,O,S, where O is opposite P. The anchor P is on Gamma throughout. Let g1,g2 be continuous real residuals on this box, periodic in t, with exact implications g1=0 => Q in Gamma and g2=0 => S in Gamma. Assume each residual is strictly negative on its corresponding lower spatial face and strictly positive on the opposite face, uniformly in t and the other coordinate.

Choose distinct p,q in Gamma. Suppose O avoids both p and q throughout the entire parameter box. Write O_*(t)=O(0,0,t). If
 ind_(O_*)(p)-ind_(O_*)(q) != 0,                             (1)
then at some parameter all four vertices belong to Gamma, giving an exact nondegenerate square.

The loops O(x,y,.) are all homotopic to O_* in the twice-punctured plane by contracting the spatial coordinates to zero inside X. Equivalently one can use another reference loop if the requisite homotopy avoiding the two points is known. The certificate is unchanged if the geometric family is rescaled by a similarity. If its square side is bounded below by a positive number throughout the compact box, the resulting square inherits that bound. In fact positivity everywhere and compactness automatically give such a lower bound.

## 2. A two-point phase that lifts on the complement of Gamma

Define the continuous circle-valued function on C minus {p,q}
 R(z)=((z-p)/|z-p|)*conj((z-q)/|z-q|).
Its degree along any closed path avoiding p,q is the winding-index difference about the two points, by additivity of argument changes.

Crucially, R has a single-valued continuous real lift on C minus Gamma, even though it need not have one on the twice-punctured plane. To see this, select a continuous path a(s) along Gamma joining q to p. For z outside Gamma the continuous map
 T(z,s)=((z-a(s))/|z-a(s)|)*conj((z-q)/|z-q|)
starts at 1 when s=0 and ends at R(z) when s=1. Lift this homotopy under the covering map exp(2*pi*i*L), using initial lift 0 for every z. The covering homotopy property gives a continuous lift on (C minus Gamma) x [0,1]; its terminal value is a continuous real function B(z) with exp(2*pi*i*B(z))=R(z). One may alternatively construct B locally by subdivision of the s interval into pieces with small argument change and use uniqueness of the normalized lift to glue the pieces. This works on both complementary domains, requires no differentiability or rectifiability of the joining arc, and uses only its connected path in Gamma. On any compact subset avoiding Gamma, B is bounded.

This construction differs from a spatial phase with exact boundary membership: R^(-1)(1) is not asserted to be contained in Gamma. We use the existence of a lift off Gamma, not exact membership of any phase level. Thus the global phase obstruction of PR134 does not invalidate this certificate.

## 3. Continuation over repeated periods

The common zero set Z of g1 and g2 in one period is compact. If no square occurs in the family, O(Z) avoids Gamma: all other vertices are on Gamma at every zero, so contact of O with Gamma would give a square. Hence |B(O)| is bounded by M on Z for some finite M, by Section 2 and compactness.

Repeat the entire periodic family over t in [0,N] for any positive integer N. Continuity follows from agreement of the physical family and residuals at the seam. The face signs are unchanged. Let Z_N denote the common zero set in the repeated box. The connected continuation argument of PR133 gives a compact connected subset K_N of Z_N meeting both t=0 and t=N. To make the dependence explicit, the argument only needs the endpoint-sign lemma: if a continuous function is strictly negative on the initial zeros and strictly positive on the terminal zeros, add a large multiple of (2t/N-1)(|g1|+|g2|) to obtain full time-face signs, then apply three-dimensional Poincare–Miranda. Thus the zero set cannot be separated into disjoint compact subsets containing the two end slices. Finite epsilon chains join the end slices for every epsilon>0; a Hausdorff limit of those chains is compact, connected and joins the end slices. No continuous solution selection or path-connectedness of K_N is assumed. On all of Z_N the bound |B(O)|<=M holds by periodicity.

Since O avoids p,q on the entire one-period box, R(O) has a continuous real lift L(x,y,t) there (the box is contractible). Its terminal-minus-initial difference at each spatial coordinate is an integer, continuous in the coordinates and hence constant on the connected spatial box. By the reference loop's winding-index difference, this constant is the nonzero integer m in (1). Repeat the lift with shifts:
 L_N(x,y,t+j)=L(x,y,t)+j*m,  0<=t<=1,  0<=j<N.
These formulas agree on every seam. At integer times 0,N the lift values are respectively L(x,y,0) and L(x,y,0)+N*m. Let A=max_X |L(x,y,0)|<infinity.

On K_N the continuous function L_N-B(O) takes integer values, because both terms are lifts of the same circle-valued quantity there. Connectedness makes this difference constant. Pick one point of K_N at t=0 and one at t=N. Denote their spatial coordinates x0 and x1. Then
 L(x1,0)+N*m-B(O(x1,N))=L(x0,0)-B(O(x0,0)).
It follows that |N*m|<=2*A+2*M. Since m is a nonzero integer, |N*m|>=N. Taking N>2*A+2*M is a contradiction. This proves the theorem.

Only a finite repeated box is needed, and no limiting square or scale-collapse argument enters. The use of connected continuation is precisely what forbids repeatedly switching among different real lift branches to avoid contact.

## 4. A practical sufficient geometry

One readily checkable version replaces the avoidance and reference homotopy condition by uniform displacement bounds. Suppose O_*(t) is a simple closed loop, p lies in its bounded complementary domain and q lies in its unbounded complementary domain, and both p,q are on Gamma. Set
 r=min(dist(p,O_*([0,1])),dist(q,O_*([0,1])))>0.
If throughout the parameter box |O(x,y,t)-O_*(t)|<r, then the straight-line homotopy from O to the reference avoids p,q. The reference index difference equals +1 or -1, according to its orientation. Thus the certificate applies whenever the two adjacent residuals also have their strict face signs. One may take the residuals to be signed Euclidean distances to Gamma (negative in its bounded complementary domain, positive in its unbounded domain, zero on Gamma), since these are continuous and have exact zeros. The required spatial face signs then become direct inside/outside tests for the two adjacent vertices. This gives an entirely geometric sufficient criterion: a periodic nondegenerate anchored square box, adjacent signed-distance face signs, and an opposite-vertex tube separating two points of Gamma.

The reference loop need not be simple for the general theorem. Nor must any auxiliary phase be defined on a neighborhood of all of Gamma. The two omitted points can lie on different omitted portions of an arbitrary winding region. If a point p or q is already hit by O at a common zero, there is directly a square; the general certificate above assumes the stronger avoidance throughout the full box so the repeated lift is unambiguously defined.

## 5. Relation to the remaining global problem

The new certificate is not a proof that high paired winding implies the required periodic anchored family. In particular an anchor moving along the entire Jordan curve need not admit uniformly nondegenerate adjacent-contact boxes with fixed spatial face signs, and an opposite-vertex reference loop need not separate two boundary points by a margin that survives the box variation. These are explicit geometric hypotheses, not conclusions of PR124–125 or the ordered phase construction. If the entire opposite-vertex tube meets every point of Gamma, the two-point avoidance test cannot be used as stated. A constant reference loop also has zero index difference.

The useful change in the research strategy is that a globally glued phase with exact level membership is no longer necessary. The only lift on the physical plane is the argument difference of two actual boundary points, with a canonical continuous lift on the complement of the connecting boundary. The next geometric task is to obtain the periodic adjacent-contact face signs and a robust separating opposite-vertex loop from the original connecting arcs, or to replace these strict sufficient conditions with a more general relative degree argument. This paper theorem does not resolve that extraction or the general conjecture.

Lean additions in SecantNoncollapse.lean verify the scalar endpoint lift budget, integer growth bound, and finite repetition contradiction. The covering homotopy construction, connected continuation, winding-index calculation and geometric application remain paper-level and require independent review. No complete formalization or literature-priority claim is made.
