# A robust annular contrast certificate for exact squares

## 1. Statement

This paper-level sufficient condition is motivated by the alternating winding tracks in PR125. It does not assume monotone angular parametrization, radial graphs, differentiability, or an affine winding law. The existence of the required four arcs with the stated radial envelopes and contrast has NOT been deduced from PR125 or from general winding concentration.

Translate the reference winding center to zero. Fix R>0, 0<e<=R/200, and two real angles theta_-<theta_+ with theta_+-theta_-+40e/R<pi/2. Put a=20e/R. For j=0,1,2,3 let C_j be an embedded continuous proper crosscut of the polar rectangle
 theta_- - a + j*pi/2 <= arg z <= theta_+ + a + j*pi/2,
 R-10e <= |z| <= R+10e.
Here proper means that its endpoints lie on the two angular sides, respectively, and its interior lies in the open rectangle. Assume C_j lies entirely in R-e<=|z|<=R+e. The angular lift is taken in the specified rectangle; the four rectangles have disjoint interiors and are separated in angle.

For each of the two face angles theta_l, l in {-,+}, suppose there are four numbers g_j^l in [-e,e] and a tolerance eta>=0 such that every point of C_j with |arg z-(theta_l+j*pi/2)|<=a satisfies
 ||z|-(R+g_j^l)|<=eta.
Define H_l=g_0^l-g_1^l+g_2^l-g_3^l. If
 H_->4*eta+32*e²/R,    H_+<-(4*eta+32*e²/R),
or the reversed signs hold, then the union of the four arcs contains an exact square with circumradius in [R-2e,R+2e]. In particular its side is at least sqrt(2)*(R-2e)>0. The center is allowed to move by at most 2*sqrt(2)*e from the reference center.

## 2. Signed distance to a nonmonotone angular crosscut

In the open polar rectangle for C_j, Jordan separation for proper crosscuts gives two components of its complement, one adjacent to the outer radial edge and one to the inner radial edge. Let F_j(z) be the Euclidean distance from z to the compact arc C_j with positive sign in the outer component and negative sign in the inner component, and zero on the arc. This is continuous (away from the arc the sign is locally constant, and at the arc the unsigned distance tends to zero). It vanishes exactly on C_j.

For every z in the open rectangle, with r=|z|, we claim
 |F_j(z)-(r-R)|<=e.                                           (1)
If z belongs to the outer component, the inward segment of its radial ray from z to the inner radial edge must meet the arc. Its first such contact has radius at least R-e, so F_j(z)<=r-(R-e). The reverse triangle inequality gives F_j(z)>=r-(R+e) if r>=R+e, and this lower bound is trivial if r<R+e. If z belongs to the inner component the outward radial segment similarly gives -F_j(z)<=R+e-r, and the lower bound for unsigned distance is R-e-r whenever positive. If z lies on the arc the inequality follows from its radial bounds. This argument does not require a unique ray intersection.

There is an improved estimate near either face angle. Suppose |arg z-(theta_l+j*pi/2)|<=4e/R and R-5e<=r<=R+5e. Write R_j=R+g_j^l. All arc contacts on the ray of z lie within eta of R_j by the local envelope assumption. The same radial segment arguments therefore give the appropriate upper bound on the unsigned distance in each signed component. To get the lower bound, arc points within the angular window of width a satisfy |z-w|>=||z|-|w||>=|r-R_j|-eta. Arc points outside that window are angularly separated from z by at least 16e/R. The rectangle's angular width is less than pi/2, so the shorter angular separation is the one used in the lift. For such points the identity
 |z-w|²=(r-|w|)²+4r|w|sin²((arg z-arg w)/2)
and sin(s)>=2s/pi for 0<=s<=pi/2 give
 |z-w| >= (2/pi)*(R-5e)*(16e/R)>6e>=|r-R_j|.
Consequently for the whole arc the same lower bound |r-R_j|-eta holds whenever positive. Combining with the radial crossing arguments in the signed components gives
 |F_j(z)-(r-R_j)|<=eta.                                       (2)
This estimate is valid also for z on the arc. It is the reason for using padded angular windows, rather than merely checking four isolated radial contacts.

## 3. Four-parameter family of exact geometric squares

On the compact parameter box
 -2e<=s,x,y<=2e, theta_-<=theta<=theta_+
consider the four vertices
 P_j=e^(i theta)*(x+i*y+(R+s)*i^j).
These are always the vertices of a nondegenerate square, with circumradius R+s and center e^(i theta)*(x+i*y). In coordinates aligned with each reference ray, set p_j=(x,y,-x,-y)_j for the parallel projection and q_j=(y,-x,-y,x)_j for the perpendicular projection. Thus
 |P_j|=sqrt((R+s+p_j)²+q_j²)
       =R+s+p_j+b_j,
 0<=b_j<=8e²/R.
In fact rationalizing the difference gives b_j=q_j²/(|P_j|+R+s+p_j), with |q_j|<=2e and R+s+p_j>=R-4e>0, so the stated bound is conservative. Also
 R-5e<=|P_j|<=R+5e,
 |arg P_j-(theta+j*pi/2)|<=4e/R
by the triangle inequality (norm of the center displacement is at most 2sqrt(2)e) and the arctangent bound using the same positive parallel coordinate. All vertices lie strictly inside their respective polar rectangles, so their signed contacts f_j=F_j(P_j) are continuous on the box.

Define the transformed contact map
 U=(f_0+f_1+f_2+f_3)/4,
 X=(f_0-f_2)/2,
 Y=(f_1-f_3)/2,
 Z=(f_0-f_1+f_2-f_3)/4.
Its zero is equivalent to f_0=f_1=f_2=f_3=0 by elementary linear algebra. The important feature is that the mean and the two first harmonics control s,x,y respectively, while the alternating contrast cancels their leading linear terms.

## 4. Face signs and Poincare–Miranda

By (1) and the radial expansion,
 |f_j-(s+p_j)|<=e+8e²/R.
The absolute errors of U relative to s, X relative to x, and Y relative to y are therefore each at most e+8e²/R<2e. Hence U has the strict sign of s on the two s faces; X has the strict sign of x on the x faces; Y has the strict sign of y on the y faces. These statements hold for all values of the other three parameters, including at their endpoints.

On the theta=theta_l face use (2) instead:
 |f_j-(s+p_j-g_j^l)|<=eta+8e²/R.
It follows that |4Z+H_l|<=4eta+32e²/R. The assumed opposite contrast signs thus give Z<0 on the lower theta face and Z>0 on the upper theta face (or negate Z if the contrast signs are reversed).

Apply the standard four-dimensional Poincare–Miranda theorem to (U,X,Y,Z) in the parameter coordinates (s,x,y,theta). It has a zero in the box, since each component has opposite signs on the corresponding opposite faces. For clarity the theorem follows directly from Brouwer's fixed-point theorem by considering the coordinatewise clipped map v -> clip(v-F(v)): a fixed point on a face is incompatible with the strict outward component sign there, and an interior fixed point has F(v)=0. Rescaling the parameter box to a cube is harmless. At the zero all four f_j vanish, so all four exact square vertices lie on their designated arcs. This proves the stated size estimate without finding continuous solution branches for three of the contacts.

## 5. Interpretation and use in the global program

This supplies a degree certificate for nonmonotone angular crosscuts with controlled radial envelopes, not just for smooth or monotone polar graphs. The radial contrast condition is a Euclidean constraint that cannot be replaced by the fact that the four arcs meet perpendicular rays, or that two neighboring tracks have small within-pair radial gaps. For example the disconnected affine tracks of PR101 are a warning that angular spanning and dense winding alone do not force squares. Our new proof does not assert that those tracks satisfy the contrast signs.

The arcs may be chosen as subarcs of the two actual boundary flanks extracted in PR125 whenever they traverse the necessary four padded angular windows inside a common thin annulus and satisfy the robust contrast. Since the theorem uses only these local arcs and exact zero conditions, the square it gives lies on the original curve, not merely on a limiting approximation. A physical annulus radius R may be very small; this is not a universal positive square-size bound across curves. For a fixed original curve one exact square with positive R is enough.

A useful contrapositive is that a hypothetical square-free curve cannot have any such four crosscuts whose alternating contrasts reverse with margins exceeding the explicit error budget. The main remaining task is to extract such a contrast reversal or a different certificate from the common-center winding and radial ordering. In particular PR125's O(rho³) within-pair gaps alone give neither a common thin annular band nor angle-window control. The two face contrasts could keep the same sign or vanish, so a simple intermediate-value claim for equal radii would be unjustified.

Lean additions in QuantitativeStability.lean formalize the linear contact transform, the first-three-coordinate error budget, the alternating-contrast error bound, and its strict opposite face signs. The signed-distance geometry, estimates for square vertices and Poincare–Miranda application are paper-level arguments requiring independent review. No claim of full formalization, literature priority, or a general Square Peg proof is made.
