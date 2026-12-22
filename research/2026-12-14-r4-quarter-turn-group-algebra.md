# R4 — Quarter-turn group algebra and genuine rotation intersections

2026-12-14. PAPER LEVEL, new step in the user's moving-center/moving-curve route. The algebra is exact, and the two-contact theorem holds for every Jordan curve and every interior center. The half-turn-symmetric case is solved by this elementary argument, without star-shapedness or regularity. The arbitrary asymmetric four-contact step remains OPEN. No priority claim.

## 1. The square as a cyclic orbit and invariant polynomial

Identify the plane with C. Let i act by multiplication, the positive quarter-turn. A noncollapsed square is exactly the orbit
    {O+v, O+i v, O-v, O-i v},   v!=0.
The group C4 of fourth roots of unity acts freely on nonzero v. The quotient of the oriented half-diagonal parameter is represented by the complex invariant w=v^4, since two nonzero vectors have the same fourth power exactly when they differ by a quarter-turn. The unordered square is exactly the four roots of
    (z-O)^4-w=0.
The invariant parameters (O,w) belong to C x (C minus {0}); the radius is |w|^(1/4), and the angle is arg(w)/4 modulo pi/2. Collapse is precisely w=0. No global continuous choice of one of the four roots of w over C minus {0} exists: on a loop winding once around zero a root would have winding one quarter, impossible for a closed nonzero loop. Thus using a single global real angle or distinguished pin across this quotient requires care.

This describes the exact moving-curve normalization Gamma'=R_{-theta}(Gamma-O)/r in the previous R4 note. It is NOT a polynomial equation for the arbitrary continuous Gamma itself; polynomial root geometry removes the square-shape constraints but not boundary contact.

## 2. Discrete Fourier decomposition of the four contact values

For a continuous real defining function f (zero exactly on Gamma), write a_j=f(O+i^j v) for j=0,1,2,3. Put
    m=(a0+a1+a2+a3)/4,
    A=a0-a2, B=a1-a3, C=a0+a2-a1-a3.
These are the real cyclic Fourier modes: trivial mean, a two-dimensional quarter-turn mode (A,B), and the alternating mode C. The inverse equations are
    a0=m+C/4+A/2,   a2=m+C/4-A/2,
    a1=m-C/4+B/2,   a3=m-C/4-B/2.
Thus all four contacts hold iff m=A=B=C=0.

Under v->iv, (A,B)->(B,-A), C->-C, m->m. The complex product v(A+i B) is invariant, since v->iv and A+i B->-i(A+i B). Its vanishing is equivalent to A=B=0 away from collapse. The alternating mode belongs to the real sign representation over the orientation circle w!=0: it changes sign under the quarter-turn seam. This is exactly the twisted line used in the earlier odd balance-degree proof (the physical vector D uses v/|v| rather than v). Squaring C gives a single-valued invariant but loses its sign, so it is not a replacement for the twisted degree argument. The mean mode m is invariant; this is the part that the odd balance index has not forced to zero.

## 3. Actual adjacent contacts for every interior center

Fix any O in the bounded Jordan interior Omega, without imposing star-shapedness. Let R(z)=O+i(z-O). The rotated Jordan domain R(Omega) contains O, has the same finite positive planar area as Omega, and has boundary R(Gamma). Claim Gamma and R(Gamma) intersect.

If their boundaries were disjoint, the Jordan separation theorem and their common interior point imply that one closed Jordan domain is contained strictly in the other's interior. (Disjoint Jordan boundaries yield disjoint interiors or strict nesting; this follows by applying the two complementary components of one boundary to the connected other boundary.) Strict nesting of the compact inner closure in the outer open domain leaves a nonempty open set of the larger interior outside the smaller closure, for instance near any point of the outer boundary. Hence the larger domain has strictly greater area. But R is area preserving, contradiction. The argument also works when Gamma has positive planar area: it compares areas of the OPEN interiors and uses a positive-area open difference, not an assumption that the boundary has measure zero.

Choose X in Gamma intersect R(Gamma) and put Y=R^{-1}(X). Then Y and X are both genuine, and
    X-O=i(Y-O), |X-O|=|Y-O|>=dist(O,Gamma)>0.
They are adjacent vertices of a nondegenerate exact square centered at the PRESCRIBED O. Thus every interior center admits two adjacent equal-length perpendicular genuine pins. No selection of the first intersection of a radial ray is needed. No assertion that the other two pins are genuine, that these pairs form a connected family over all O, or that their intersection has odd degree is made. The two rotated curves can have an infinite or tangent intersection.

## 4. Complete the square for any half-turn-symmetric Jordan curve

Assume the actual curve has half-turn symmetry S(z)=2O-z, i.e. S(Gamma)=Gamma. This automatically preserves Omega because the bounded complementary component is unique. Its center O lies in Omega: the induced map S on the closed Jordan disk has a fixed point by the Brouwer fixed point theorem after a Schoenflies disk coordinate; the only fixed point is O. If O were on Gamma, the half-turn would be an orientation-preserving circle homeomorphism of order two with a fixed point. Such a homeomorphism is the identity (cut the circle at a fixed point, then an increasing involution of an interval is the identity); this is impossible for a nontrivial plane half-turn acting on a nondegenerate curve. The action on Gamma is orientation preserving because the half-turn is an orientation-preserving plane isometry taking Omega to itself.

Apply section 3 at this center. The adjacent contacts Y=O+v and X=O+iv are genuine, v!=0. Half-turn symmetry then implies O-v and O-iv are genuine. All four form a square of radius |v|>=dist(O,Gamma). This proves the conjecture for all centrally symmetric Jordan curves, including nonconvex or non-star-shaped ones. It is an elementary known-type special case, not a general proof or a priority claim.

Group-theoretically, the subgroup C2={1,-1} makes genuine membership constant on each pair of opposite pins. A single intersection with the quarter-turn of the curve then forces the full C4 orbit. Without half-turn symmetry, that membership implication is missing. Averaging f with f(2O-z) creates a symmetric function but generally changes its zero set, so a square on the averaged zero set need not lie on Gamma. Do not treat artificial symmetrization as a proof.

## 5. Explicit rotation determination for a quadratic ellipse

As a concrete example of the algebra solving the rotation and scale, let
    f(z)=1-(z-c)^T T (z-c)
on R^2, with real symmetric positive definite T=[[a,b],[b,d]]. Use physical pin radius r and unit u=(cos theta,sin theta), Ju. The opposite difference physical vector from the previous R4 note is D=-4r T(O-c). Balance forces O=c, since T invertible and r>0. At O=c the alternating residual is
    C=-2r²( u^T T u - (Ju)^T T Ju )
     =-2r²[(a-d)cos(2theta)+2b sin(2theta)].
A rotation always solves the bracket=0; when T is a scalar matrix every angle works, otherwise the solutions are unique modulo pi/2. On this balanced rotation both quadratic values equal tr(T)/2. The remaining mean condition gives
    r²=2/tr(T).
Thus these group modes solve translation, rotation and scale exactly in this family. The general continuous defining function is not quadratic; no such linear formula for O is implied.

## 6. Remaining target for the moving-center route

We now have an algebraic quotient of rotations, an exact decomposition of the contact residual into representations, and a genuine geometric two-contact theorem at every interior center. The prior R4 odd balance-degree and near-boundary compensating-index problem remain. The new concrete target is to find a center and a quarter-turn intersection pair for which the opposite membership defects both vanish, OR to show that the compensating positive balanced index near collapse cannot exist. The pair-intersection relation alone does not supply this simultaneous vanishing, and the four-dimensional count of equations does not establish existence. In particular no conclusion that a general inscribed square must have an interior center is assumed. Preserve all C4 work. ROOT OPEN.