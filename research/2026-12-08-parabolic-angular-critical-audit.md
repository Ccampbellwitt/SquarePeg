# Parabolic continuation: angular critical zeros and a robust noncollapse criterion

Status: conditional paper-level analysis and scalar Lean certificates. The unrestricted square peg conjecture is not proved. This note audits the angular-balance approach developed after PR183. It does not certify all exploratory arguments from the conversation.

## 1. Established global input

Schwartz, A Trichotomy for Rectangles Inscribed in Jordan Loops, arXiv:1804.00740v4, Lemmas 2.4, 2.6–2.7 and section 2.6, https://arxiv.org/html/1804.00740v4. In the remaining (square-free) case there is an extensive connected family of gracefully inscribed labeled rectangles, a nested union of compact connected sets of nondegenerate rectangles. The circular invariant spans (0,infinity). As verified directly from equation (2) of the 2019 revision, for normalized consecutive parameter gaps g_j>0 with sum 1 it is Lambda=(g0+g2)/(g1+g3). Thus the actual alternating arc-mass lambda=g0+g2=Lambda/(1+Lambda) spans (0,1). This is not the circular chord cross-ratio. On a square-free connected family we may cyclically relabel once so that a<b throughout, where 2a are the even side lengths. Relabeling reciprocates Lambda and preserves extensiveness. For any compact interior set, uniform continuity of the lifted angular argument on parameter arcs gives F uniformly tending to -pi as lambda->0 and +pi as lambda->1; the latter follows by subtracting the two shrinking odd-arc contributions from the full angle 2pi. Thus the sign transition is genuinely established, not an extra hypothesis. Connectedness must not be replaced by path-connectedness of the limiting family. Use arbitrarily fine chains in a compact connected subfamily and uniformly continuous residuals if a path parameter is needed.

## 2. Exact angular residual and critical zero

For a positively oriented rectangle with vertices A=(-a,-b), B=(a,-b), C=(a,b), D=(-a,b), a,b>0, in its own centered coordinates, define
 H(z)=((B-z)(D-z))/((A-z)(C-z))
      =(z^2+c+i*k)/(z^2+c-i*k), c=b^2-a^2, k=2ab.
Here complex coordinates are rotated with the rectangle. For p in the Jordan interior, let F(R,p)=Theta_p(A,B)+Theta_p(C,D)-pi, where Theta denotes the continuous argument change along the two actual forward boundary arcs. Then exp(i(F+pi))=H/|H|. H is holomorphic, nonvanishing and has no poles in the interior since the four vertices are boundary points; hence F is harmonic there. Its local derivative is determined by the logarithmic derivative of H. The real and imaginary parts of z^2+c are X=x^2-y^2+c and Y=2xy. Multiplying numerator and conjugate denominator gives real numerator X^2+Y^2-k^2 and imaginary numerator 2*k*X.

F=0 implies H is strictly negative real, so X=0 and |Y|<k. In the nonsquare case b>a, this means y^2-x^2=c and |x|<a, |y|<b, two separated hyperbola arcs inside the rectangle. The reverse implication requires the correct lifted phase, not merely the negative-real cross-ratio. Differentiation gives H'/H=-4*i*k*z/((z^2+c)^2+k^2). Therefore the only possible interior critical point of F is the rectangle center. At the center, H=(c+i*k)/(c-i*k). It is negative real iff c=0. Thus an interior critical zero implies an exact nondegenerate square. This implication is sufficient, not necessary: an inscribed square can have its center outside the Jordan interior (e.g. a square boundary indented by a notch from its top edge to below its center, keeping the original square vertices). Even if its center is interior, the lifted residual may differ from zero by 2pi times an integer.

## 3. New quantitative approximate critical-zero criterion

Let D0=diam(Gamma)>0, z in the interior, R a genuine rectangle and a,b its positive half-side lengths. All distances from z to the vertices are at most D0, since z belongs to the convex hull. Put N=z^2+c+i*k and E=z^2+c-i*k. Then |N E| is the product of the four vertex distances and is at most D0^4. The exact cross-ratio gives
 |X|=|N E|*|sin F|/(4ab) <= D0^4*|F|/(4ab).
The logarithmic derivative gives
 |grad F|=8ab*|z|/|N E| >= 8ab*|z|/D0^4.
Consequently, when b>=a,
 0<=b^2-a^2<=D0^4*|F|/(4ab)+D0^8*|grad F|^2/(64*a^2*b^2).
This estimate does not assume a smooth boundary. For a fixed positive lower bound on a, a sequence of approximate critical zeros (F->0, grad F->0) gives a nondegenerate square by compactness.

One can even deduce noncollapse from interior clearance alone: if dist(z,Gamma)>=r>0 and |F|<=pi/2, then Re H<=0, so Re(N conj E)<=0. Since |N-E|=4ab and |N|,|E|>=r^2,
 16a^2 b^2=|N-E|^2>=|N|^2+|E|^2>=2r^4.
Thus ab>=r^2/(2 sqrt(2)), and since b<=D0/2, a>=r^2/(sqrt(2)D0). In particular,
 b^2-a^2 <= D0^4*|F|/(sqrt(2)*r^2) + D0^8*|grad F|^2/(8*r^4).
For a square-free fixed Jordan curve, on any compact interior region with clearance r, exact balanced rectangles have a uniform positive lower bound on |grad F|, by compactness (or the estimate and positive minimum side defect). No global regularity is involved.

This is a robust fixed-curve criterion. What remains unproved is a sequence of approximate critical zeros with positive side length or positive interior clearance. Merely knowing F changes sign is not enough.

## 4. A center-contact index that genuinely uses the boundary arcs

For a rectangle with b>a, denote its actual short-side arcs by I_AB and I_CD. If its center m is not on either of those arcs, the sum S(R) of their lifted angular changes around m is defined, regardless of whether m lies inside or outside the Jordan curve. The phase identity gives
 S(R)=2*atan(k/c)+2*pi*j(R), j(R) integer, c>0.
The integer j is locally constant wherever the center avoids the two genuine short-side arcs; continuity follows from compactness of the arcs, continuous variation of their endpoints in cyclic parameter order, and the homotopy invariance of a lifted angle avoiding the center. Thus two rectangles in a connected nonsquare family with distinct j force a center contact on one of the actual short-side boundary arcs. Center contact on a long-side boundary arc alone cannot change j. This is a genuine boundary-order obstruction, but not a square theorem: the index change has not been proved, and center contact does not itself force equal sides.

## 5. Audit of the previous continuation proposals

A two-point balance on one hyperbola branch supplies noncollapse since the branch diameter is at most 2a. For two points on that branch with midpoint M, the exact midpoint identity is
 X(M)=-((xP-xQ)^2-(yP-yQ)^2)/4.
It is strictly negative for distinct points of a nonsquare branch. If the joining segment is in the Jordan interior, continuity of the lifted phase from the balanced endpoints fixes F(M) in (0,pi). A nearly straight long crossing similarly forces side defect to zero. The missing simultaneous midpoint/area/antipodal balance is not a consequence of connectedness alone. Only use the necessary algebraic hyperbola condition at limits approaching boundary vertices; the lifted residual is not defined at a vertex.

A countermodel to the full scalar sign transition: keep b=2a; expand a from zero to 1 at center (3,0), translate the center horizontally to (0,0), then vertically to (0,-3), then shrink a to zero. On a small disk centered at the origin (e.g. radius .05), no vertex is encountered. At the origin, z is real during the horizontal motion and purely imaginary during the vertical motion; X moves from positive to negative while Y=0 during the translations. The argument of H goes from near 0 through pi and ends near 2pi. As the endpoint rectangles shrink, the sign transition F=-pi to +pi is uniform on the disk by continuity. All nondegenerate rectangles have aspect ratio 2. Their vertex traces are not asserted to lie on a single Jordan curve. The example rules out an argument using just the scalar transition and hyperbola shape, not one incorporating all genuine vertex constraints. It does not rule out the square peg conjecture.

An attempted final step would have to use the cyclic order and injectivity of a single fixed Jordan curve to force a noncollapsed approximate critical zero (or an alternative square-forcing event). That step is open. A union of connected vertex traces lying in a Jordan curve can have overlapping arcs, so a branching-junction contradiction cannot be inferred from the mere existence of an abstract moving-rectangle countermodel. Do not claim this has been resolved.

## 6. Research priorities

The transfer from Schwartz's circular invariant to parameter-gap balance is verified in Section 1. Retain genuine vertex parameter data throughout continuation. Then study the angular-critical criterion with actual short-arc index and center contacts. Neither the critical-zero criterion nor the center-contact index is necessary for the existence of a square. A full proof must establish a sufficient forcing event for every fixed arbitrary Jordan curve, not just for one compact subfamily or a class of regular curves. Scalar Lean certificates check algebraic identities/inequalities, not the topological and holomorphic arguments.
