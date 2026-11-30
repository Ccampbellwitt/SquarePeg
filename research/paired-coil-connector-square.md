# Paired affine coils: track-only obstruction and a connector square

## 1. The union of half-turn-separated tracks is square-free

Let a,b>0. Consider any two portions of the positive-radius polar tracks s_in(theta)=a-b*theta and s_out(theta)=a-b*theta-b*pi, where s denotes squared radius. Every point z on their union obeys
 arg z = (a-|z|²)/b modulo pi.
In particular a fixed positive radius has at most two points on the union, and if there are two then they are antipodal about the polar origin.

Suppose a nondegenerate square P,Q,R,S lies in this union, labeled consecutively. Write P=C+v, Q=C+i*v, R=C-v, S=C-i*v for C,v complex and v!=0. The opposite squared-radius sums agree:
 |P|²+|R|²=|Q|²+|S|².
The angular congruence implies arg(P)+arg(R)-arg(Q)-arg(S)=0 modulo pi, so Im(PR*conj(QS))=0. Since PR=C²-v² and QS=C²+v², direct expansion gives
 Im(PR*conj(QS))=4*(Re(C*conj v))*(Im(C*conj v)).
Thus one center projection vanishes, and either P,R or Q,S have equal squared radii. The pair is distinct and hence antipodal about zero by the track congruence. Its midpoint C is zero. But then all four vertices have equal radius, impossible since only two distinct points at that radius belong to the union. Contradiction.

This rules out a square supported exclusively on the two tracks, even though their winding areas can be arbitrarily large. It extends the one-track affine obstruction of PR82. The radial connector in PR100 therefore cannot be ignored.

## 2. A local exact square using the inner radial connector

Consider the specific paired coil of PR100. At its inner positive-ray endpoints the incoming radius is r0>0 and the outgoing radius is sqrt(r0²-b*pi)>0. The radial connector is the interval between them. The two tracks each continue to angles slightly below the inner endpoint angle, which is an integer multiple of 2pi. Assume the dimensionless pitch tau=b/r0² is positive and sufficiently small and the tracks contain a fixed small angular interval just below that endpoint.

Normalize lengths by r0 and use Cartesian coordinates (x,y) with y pointing downward from the positive real ray. Put a0=pi/2 and r_-=sqrt(1-pi*tau). The local incoming and outgoing track graphs, x=X_+(y,tau), x=X_-(y,tau), are characterized by
 x²+y² = A + tau*atan(y/x),
 A=1 for X_+, A=1-pi*tau for X_-.
Near (x,y,tau)=(1,0,0) the derivative in x of the defining equation equals 2. The analytic implicit function theorem gives both graph functions for y and tau sufficiently small, with x positive, X_+(0,tau)=1 and X_-(0,tau)=r_-. The part y>=0 small corresponds to original angular parameters just below the inner endpoint, since the relative angle is -atan(y/x). The analytic extensions to negative y used for implicit calculus do not have to belong to the physical arc.

Seek a square with one vertex P=(X,0) on the connector, and the other three
 Q=(X+d,y), R=(X+d-y,y+d), S=(X-y,d)
where d>0, y>=0. Impose Q,R on the incoming track and S on the outgoing track. These conditions are equivalent to
 X=X_-(d,tau)+y,
 F1=d+X_-(d,tau)+y-X_+(y,tau)=0,
 F2=y+X_+(y+d,tau)-X_+(y,tau)=0.
At (d,y,tau)=(0,0,0) both residuals vanish and the derivative in (d,y) is [[1,1],[0,1]], since X_± have zero y derivative there. Hence there are analytic functions d(tau),y(tau) solving both equations near zero, with d(0)=y(0)=0. Differentiating at zero, X_-(0,tau)=sqrt(1-pi*tau) and X_+(0,tau)=1 give d'(0)=a0 and y'(0)=0. Thus d=a0*tau+O(tau²) and y=O(tau²).

The delicate issue is whether X lies inside the connector, not outside it. We calculate the first nonzero term.

For r=1 or r=r_-, let X_r(Y,tau) denote the graph with A=r². Uniformly for Y=O(tau), we have
 X_r(Y,tau)=r+tau*Y/(2*r²)-Y²/(2*r)+O(tau^4).
To verify the remainder, the implicit equation first gives X_r-r=O(tau²) since x is bounded away from zero and Y=O(tau). Then atan(Y/X_r)=Y/r+O(tau³) and X_r²=r²+2*r*(X_r-r)+O(tau^4). Substituting yields the claimed uniform expansion. The dependence of r_- on tau is allowed because it is bounded above and away from zero.

Apply the expansion to F2:
 y=d²/2-tau*d/2+y*d+O(tau^4).
Consequently y=((a0²-a0)/2)*tau²+O(tau³), which is positive for small positive tau because a0>1.

Now the connector residual is
 X-r_- = X_-(d,tau)-r_-+y
 = tau*d/(2*r_-²)-d²/(2*r_-)+y+O(tau^4)
 = (tau*d/2)*(1/r_-²-1) -(d²/2)*(1/r_--1)+y*d+O(tau^4).
Since 1/r_-²-1=2*a0*tau+O(tau²) and 1/r_--1=a0*tau+O(tau²), this equals
 [a0²-a0³/2+a0*(a0²-a0)/2]*tau³+O(tau^4)
 = (a0²/2)*tau³+O(tau^4).
The cubic coefficient is strictly positive. Thus X>r_- for small positive tau. Also X=r_-+O(tau³)=1-a0*tau+O(tau²)<1. All physical constraints hold: P is strictly inside the connector, Q,R,S lie on the correct positive-radius track portions with positive small downward coordinates, and d>0 makes the square nondegenerate. All four vertices are actual points on the fixed paired coil.

## 3. Scale of the square and limitations

The physical side length of the square is
 r0*sqrt(d²+y²) ~ a0*r0*tau = pi*b/(2*r0)
as tau->0. Its diameter is sqrt(2) times that length. In the PR100 example r0=R_n/2 and b=3*R_n²/(8*pi*N_n), so the constructed square has side asymptotic to 3*R_n/(8*N_n). In particular its side divided by the coil radius tends to zero as N_n increases.

This establishes square existence inside the actual paired coil for sufficiently many turns, even though neither its individual tracks nor their union contain a square. It does not exclude other, larger connector-supported squares. The example demonstrates that the return connection can supply an essential fourth constraint, and that this particular construction operates at the inter-track spacing scale, not a scale comparable to the whole concentration disk. It therefore does not establish a uniform noncollapse bound for approximating Jordan curves.

The next problem is to replace the exact half-turn affine structure and radial connector by controlled geometric information for general paired winding arcs, or to identify another global noncollapse mechanism. Merely establishing that winding tracks coexist is insufficient by Section 1.

Supporting Lean additions certify center-projection radius equality, the antipodal center identity, and the positive cubic coefficient after cancellation. Complex congruences, analytic implicit function arguments, Taylor estimates and physical membership remain paper-level and require independent review. No arbitrary Jordan theorem, full formalization, or literature priority claim is made.
