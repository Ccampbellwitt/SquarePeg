# Affine paired coils: a stitched phase barrier for escaping outer connectors

## Status and statement

Paper-level proof, not a formalized geometric theorem or an independently reviewed result. This note is independent of the continuous-rigidity claims in PR106. It uses the exact finite affine tracks of the earlier paired-coil notes.

Normalize the outer radius to 2 (one normalized unit represents physical R/2). Set lambda=3/(2*pi*N), where N is a positive integer. On the open annulus 1<|Z|^2<4 the union of the two finite tracks is exactly the set
Phi(Z)=arg Z+(|Z|^2-1)/lambda in pi*Z.
Indeed for even lattice parity use alpha=(1-|Z|^2)/lambda in (-2*pi*N,0); for odd parity use alpha=(1-|Z|^2)/lambda-pi in (-2*pi*N-pi,0). These are the actual finite angle intervals of the paired tracks.

Fix m in (0,1]. For all sufficiently large N (depending on m), every continuous outer connector P(t) with squared radius p(t) in [m,4] joining the antipodal outer endpoints supplies, together with the two tracks, an exact square of physical diameter greater than R/sqrt(2). The connector may be different for each N. Neither simplicity nor a bound on the connector's angular variation is required. No claim is made for connectors through the center, outside radius 2, or arbitrary Jordan curves.

## Geometry

In coordinates rotated so P=sqrt(p), write Q=P+v, S=P+i*v, W=P+(1+i)*v. Set q=p+d+e, s=p+d-e, r=p+2*d for the squared radii of Q,S,W. The identity p+r=q+s is automatic. With h=|v|^2, the radius equations give
2*h^2-4*(p+d)*h+2*(d^2+e^2)=0.
Use the larger root h=p+d+sqrt(p*(p+2*d)-e^2), and take
Re(v)=(d+e-h)/(2*sqrt(p)), Im(v)=(h-d+e)/(2*sqrt(p)).
The quadratic guarantees |v|^2=h and hence the specified radii. In the domains below the discriminant and h are strictly positive.

Write P=D+z, Q=D+i*z, W=D-z, S=D-i*z, where |z|^2=h/2. Then Re(D/z)=-d/h and Im(D/z)=e/h. The lifted angle defect L=arg(PW/(QS)) can be chosen near pi for e near zero: at e=0 the ratio is negative real since |d|<h. Directly,
PW/(QS) = ((D/z)^2-1)/((D/z)^2+1).
Differentiating at e=0, with h even in e, yields
L-pi = d*e/((p+d)*sqrt(p*(p+2*d))) + O(e^2).
For clarity, the derivative is 4*d/(h^2*(1-d^4/h^4)), which equals the stated coefficient by h^2+d^2=2*(p+d)*h and h^2-d^2=2*h*sqrt(p*(p+2*d)) at e=0. All expansions are uniform on the compact parameter ranges for a fixed m.

## Two reference families

Inward: d=-c, c=1/16, p in [5/4,4].
Outward: d=1, p in [m,3/2].
At e=0 their three track radii are strictly between 1 and 4 uniformly (for fixed m): inward r=p-1/8>=9/8 and q=s<=63/16; outward q=s=p+1>=1+m and r=p+2<=7/2. On both domains p+d>1, so h>1. Strict margins persist for sufficiently small |e| and small perturbations of d. Thus physical diameter R*sqrt(h/2)>R/sqrt(2).

Define positive coefficient magnitudes
K_i(p)=c/((p-c)*sqrt(p*(p-2*c))),
K_o(p)=1/((p+1)*sqrt(p*(p+2))).
On the overlap [5/4,3/2], their ratio
G(p)=c*(p+1)/(p-c)*sqrt((p+2)/(p-2*c))
is strictly decreasing: each positive factor is strictly decreasing by direct cross multiplication. Choose k strictly between G(3/2) and G(5/4). Use reference e_i=-eta, e_o=k*eta for a sufficiently small fixed eta>0. Then L_i>L_o at p=5/4 and L_i<L_o at p=3/2, by the expansion and strict margins. eta depends on m and is fixed before N tends to infinity.

## Exact relative lattice equations

Work in the rotated coordinates, with continuous angle lifts beta_P=0, beta_Q,beta_S,beta_W. These exist on small compact rectangular neighborhoods of the reference (p,d,e) domains because all vertices are nonzero and the domains are contractible. They are smooth with bounded derivatives in d,e. Define the two relative phase constraints by
Phi(Q)-Phi(W)=(-d+e)/lambda+beta_Q-beta_W,
Phi(S)-Phi(W)=(-d-e)/lambda+beta_S-beta_W.
For each family round (-d_ref+e_ref)/lambda and (-d_ref-e_ref)/lambda to integer multiples of pi, once for the entire p interval. The linear map T(d,e)=(-d+e,-d-e) is invertible. The equations are equivalent to
(d,e)=T^(-1)(lambda*pi*(j,k)-lambda*(beta_Q-beta_W,beta_S-beta_W)).
On a fixed closed small ball about the reference, the right-hand side differs from the reference by O(lambda), and has Lipschitz constant O(lambda) uniformly in p. It therefore maps the ball into itself and is a contraction for all sufficiently large N. The unique fixed point is continuous in p, by the uniform contraction estimate (or by compactness and uniqueness). Corrections are O(lambda) uniformly. Strict radial/size margins and the two opposite crossing inequalities persist. Angle lifts for L on each family are chosen near pi independently of the lifts for beta; the phase identity is valid modulo pi.

By the intermediate value theorem the corrected L_i and L_o agree at some p_* in (5/4,3/2). Define a continuous barrier ell_N on [m,4] using L_o for p<=p_* and L_i for p>=p_*. This stitches only the scalar phase barrier, not the square configurations. At p_* either configuration is valid. Every barrier value is realized by a square with h>1 and the two exact relative lattice constraints.

## Final phase crossing

The connector has a continuous lifted polar angle theta because p>=m>0. At its endpoints p=4 and theta(1)-theta(0) is an odd multiple of pi. Therefore the continuous scalar function
F(t)=theta(t)+(p(t)-1)/lambda-ell_N(p(t))
has endpoint difference an odd multiple of pi. It must hit pi*Z, including the possibility of an endpoint hit.

At that t choose the corresponding square and rotate it by theta(t). The relative lattice constraints are unchanged. The opposite-radius identity gives, modulo pi,
Phi(P)+Phi(W)-Phi(Q)-Phi(S)=L.
Since Phi(Q)-Phi(W) and Phi(S)-Phi(W) are in pi*Z, this says Phi(W)=Phi(P)-L modulo pi. At the crossing Phi(W), Phi(Q), Phi(S) are all in pi*Z. Their strict radial margins imply membership in the actual finite tracks, while P is on the connector. The diameter bound follows from h>1.

## Verification boundary

The companion Lean module formalizes scalar identities, strict reference margins, coefficient cross-multiplication, and the endpoint phase cancellation. It does not formalize angle lifts, asymptotic expansions, contraction, finite-track membership, or the continuous stitched-barrier theorem. The paper deduction requires independent review. Earlier exploratory cubic-scale exclusion and sharpness claims are not asserted here; they need a separate audit. Absolute noncollapse, the center-crossing case, unrestricted exterior excursions, and reduction to arbitrary Jordan curves remain open.
