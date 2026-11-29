# Square Peg research: Phases 50–55 (review draft)

**Status:** Research notes, not a formal proof of the general Square Peg conjecture. The arguments below have not been checked in Lean or peer reviewed. Square existence for convex Jordan curves is already known; this is a proposed degree-theoretic organization of a special-case proof.

## Exact four-residual decomposition

Let (f:\mathbb R^2\to\mathbb R) be continuous with zero set the target Jordan curve. Write (u_\theta=(\cos\theta,\sin\theta)), (J(x,y)=(-y,x)), and (z_k=c+rJ^ku_\theta) for (r>0). Set (g_k=f(z_k)), and
[
A=(g_0+g_1+g_2+g_3)/4,\quad B=(g_0-g_2)/2,\quad D=(g_1-g_3)/2,\quad E=(g_0-g_1+g_2-g_3)/4.
]
Then (A=B=D=E=0) iff the four distinct vertices form an inscribed square. Under (\theta\mapsto\theta+\pi/2), the residuals transform as
[
(A,B,D,E)\mapsto(A,D,-B,-E).
]
The three-component map (H_\theta(c,r)=(A,B,D)) therefore transforms by a determinant-1 linear map.

## Conditional odd-degree lemma (paper argument)

Suppose (U\Subset\mathbb R^2\times(0,\infty)) is bounded and open and (H_\theta\ne0) on (\partial U) for every (\theta). If (\deg(H_\theta,U,0)) is odd, there is an inscribed square.

Proof sketch: assume (E\ne0) at every zero of (H) in (\overline U\times S^1). Compactness separates those zeros from (E=0). Degree splits into contributions (m_+,m_-) from zeros where (E>0,E<0), and each contribution is constant under continuous variation of (\theta). Quarter-turn relabeling preserves the orientation of (H) while exchanging signs of (E), so (m_+=m_-). Hence total degree (m=2m_+), contradiction.

**Review requirement:** Spell out degree localization and uniform separation of zeros from (E=0), including any necessary regularity/compactness assumptions.

## Ellipse calculation

For (f(z)=(z-p)^TQ(z-p)-1), (Q) symmetric positive definite, direct expansion gives
[
A=(c-p)^TQ(c-p)+\tfrac{r^2}{2}\operatorname{tr}Q-1,
\quad B=2r(c-p)^TQu,\quad D=2r(c-p)^TQJu.
]
The unique positive-radius zero of (H) is (c=p), (r=\sqrt{2/\operatorname{tr}Q}). Its Jacobian determinant in coordinates ((c_x,c_y,r)) is
[
4r^3\operatorname{tr}(Q)\det(Q)>0.
]
Thus the local degree is (+1). For axis-aligned semiaxes (a,b), the inscribed square side is (2ab/\sqrt{a^2+b^2}). This tends to zero as (b\to0^+) with (a=1), illustrating why degree alone does not yield a uniform square-size bound.

## Convex gauge homotopy (paper argument; needs independent verification)

Assume (K\subset\mathbb R^2) is a compact convex body, (0\in\operatorname{int}K), and its Minkowski gauge (p_K) is (C^1) off the origin. Define
[
p_t(x)=(1-t)|x|+t p_K(x),\quad f_t=p_t-1,\quad K_t=\{p_t\le1\}.
]
Each (p_t) is a convex positively homogeneous gauge. All (K_t) lie in a common compact disk and contain a common disk.

At any zero (H_{\theta,t}(c,r)=0) with (r>0), the two opposite pairs have equal values (a,b) with (a+b=0). Convexity yields (f_t(c)\le\min(a,b)\le0), hence (c\in K_t). At least one opposite pair belongs to (K_t), so (2r\le\operatorname{diam}K_t). Thus centers and radii are uniformly bounded.

To exclude (r\to0), suppose zeros ((c_n,r_n,\theta_n,t_n)) have (r_n\to0). Compactness gives (c_n\to c_*,t_n\to t_*,\theta_n\to\theta_*); the equation (A=0) implies (p_{t_*}(c_*)=1), so (c_*\ne0). Dividing (B=D=0) by (r_n) and using joint continuity of gradients away from the origin yields
[
\nabla p_{t_*}(c_*)\cdot u_{\theta_*}=0,
\quad \nabla p_{t_*}(c_*)\cdot Ju_{\theta_*}=0.
]
Hence the gradient vanishes, contradicting Euler's identity (\nabla p_{t_*}(c_*)\cdot c_*=p_{t_*}(c_*)=1).

Therefore a common positive-radius domain (U) contains every zero of (H_{\theta,t}), and homotopy invariance transfers the disk's degree (+1) to (K). The odd-degree lemma then implies an inscribed square on (\partial K).

**Review requirements:** Verify the common domain and boundary avoidance explicitly; verify the disk has exactly one positive-radius zero of (H) for the gauge (f_0=|x|-1); verify the Jacobian sign at that zero. Do not claim this covers arbitrary nonsmooth convex bodies or nonconvex Jordan curves.

## Local radial perturbations

For (\gamma_\varepsilon(t)=(1+\varepsilon h(t))e^{it}), the symmetric residual reduction near the unit circle yields an exact continuous scalar obstruction (G_\varepsilon(\theta)) after solving (A=B=D=0) by the implicit function theorem. Quarter-turn relabeling gives (G_\varepsilon(\theta+\pi/2)=-G_\varepsilon(\theta)), forcing a zero. Its first-order term is
[
G_\varepsilon(\theta)=-\frac\varepsilon4[h(\theta)-h(\theta+\pi/2)+h(\theta+\pi)-h(\theta+3\pi/2)]+O(\varepsilon^2).
]
This should be reviewed for the regularity and uniformity of the remainder.

## Open problems / nonclaims

- No proof is given for arbitrary Jordan curves.
- For nonconvex curves, the convex center/radius bounds may fail.
- A positive degree for each approximation need not imply a uniform lower bound on square size.
- Lean verification remains to be written; prose mathematics is **not** Lean-certified.
- No originality or priority claim is made for convex square existence.

## Suggested formalization sequence

1. Define four residuals and prove the exact cyclic symmetry by algebra.
2. Prove the quadratic ellipse formulas and positive determinant.
3. Isolate a reusable odd-degree lemma using available topology APIs, if feasible.
4. Treat gauge-homotopy and compactness arguments separately, marking every unformalized dependency.
