# Round 271: An infinite-square theorem for a specific double spiral

**Scope:** This is a case-specific mathematical argument, not a proof of the square-peg conjecture for arbitrary Jordan curves. The construction and sign argument below can be checked independently; it has not been peer-reviewed.

## The Jordan curve

Let

\[
 r(t)=\frac{1}{\log(e+t)},\qquad
 q(t)=\frac{r(t)+r(t+2\pi)}{2}, \qquad t\ge0.
\]

Form the Jordan curve by traversing \(A(t)=r(t)e^{it}\) inward from \(t=0\) to the origin, then \(B(t)=q(t)e^{it}\) outward from infinity to 0, and closing the two outer endpoints by their radial segment. The inequalities
\(r(t)>q(t)>r(t+2\pi)\) show that the two spirals strictly interleave without intersection. Thus the construction is a Jordan curve.

## Theorem

**For every sufficiently large integer \(k\), the curve has an order-preserving inscribed square whose two \(A\)-strand parameters differ by \(2\pi k+\pi/2+o(1)\). These squares are distinct, and their side lengths tend to zero. In particular, the curve has infinitely many inscribed squares.**

## Fix an integer turn index

For an integer \(k\ge1\), vary \(\theta\) over

\[
 I_k=\left[\frac{2\pi k}{3},\,2\pi k\right].
\]

Introduce small real angular corrections \(\delta,\alpha,\beta\). Set

\[
\begin{aligned}
 t_0&=\theta,\\
 t_1&=\theta+2\pi k+\pi/2+\delta,\\
 t_2&=t_1+\pi/2+\alpha,\\
 t_3&=\theta-\pi/2-\beta.
\end{aligned}
\]

Let \(z_0=A(t_0), z_1=A(t_1), z_2=B(t_2), z_3=B(t_3)\). Since \(k\) is an integer, their complex arguments are, modulo a common rotation by \(\theta\),

\[
 0,\quad \pi/2+\delta,\quad \pi+\delta+\alpha,\quad -\pi/2-\beta.
\]

For large \(k\) and small corrections, \(t_0<t_1\) and \(t_3<t_2\), so the four vertices follow the same cyclic order as the Jordan boundary (inward along A, outward along B).

Normalize: \(w_j=e^{-i\theta}z_j/r(\theta)\). The scale factors satisfy

\[
 w_0=1,\quad
 w_1=i\rho_1e^{i\delta},\quad
 w_2=-\rho_2e^{i(\delta+\alpha)},\quad
 w_3=-i\rho_3e^{-i\beta},
\]

where

\[
\rho_1=\frac{r(t_1)}{r(\theta)},\qquad
\rho_2=\frac{q(t_2)}{r(\theta)},\qquad
\rho_3=\frac{q(t_3)}{r(\theta)}.
\]

Uniformly for \(\theta\in I_k\) and bounded angular corrections, \(\rho_j=1+O(1/\log k)\). Their derivatives with respect to the correction angles also converge uniformly to zero as \(k\to\infty\).

## First three square equations

Define

\[
 C=w_0+w_2-w_1-w_3,\qquad
 P=\operatorname{Re}\big((w_2-w_0)\overline{(w_3-w_1)}\big).
\]

The two real equations \(C=0\) make the diagonals share a midpoint; \(P=0\) makes them perpendicular. At the limiting four points \((1,i,-1,-i)\), the derivative of \((\operatorname{Re}C,\operatorname{Im}C,P)\) with respect to \((\delta,\alpha,\beta)\) is

\[
 J_*=\begin{pmatrix}1&0&1\\ -1&-1&0\\0&2&2\end{pmatrix},
 \qquad \det J_*=-4.
\]

The uniform implicit function theorem, with compact parameter interval \(\theta/k\in[2\pi/3,2\pi]\), now supplies continuous functions \(\delta_k(\theta),\alpha_k(\theta),\beta_k(\theta)\) that solve \(C=P=0\) for all \(\theta\in I_k\), once \(k\) is large enough, and

\[
\sup_{\theta\in I_k}(|\delta_k|+|\alpha_k|+|\beta_k|)=O(1/\log k).
\]

No derivative estimate with respect to \(\theta\) is needed.

## The last square equation and a sign change

Once \(C=P=0\), the four points form a square precisely when the diagonal lengths agree. This is equivalent to

\[
 H=|z_0|^2+|z_2|^2-|z_1|^2-|z_3|^2=0.
\]

Define

\[
 f(t)=r(t)^2,\qquad h(t)=-f'(t)=\frac{2}{(e+t)[\log(e+t)]^3}>0.
\]

Since \(r''(t)=O(1/(t^2\log^2t))\), a midpoint Taylor estimate yields

\[
 q(t)^2=f(t+\pi)+O\big(h(t)/t\big)
\]

uniformly at sufficiently large \(t\). In the range \(\theta\in I_k\), all the relevant parameters are comparable to \(k\). Therefore

\[
\begin{aligned}
 H
 &= f(\theta)-q(t_3)^2-\big(f(t_1)-q(t_2)^2\big)\\
 &= (\pi/2-\beta_k)h(\theta)
 -(3\pi/2+\alpha_k)h(t_1)
 +o(h(\theta)),
\end{aligned}
\]

uniformly on \(I_k\). Here we used
\(t_3+\pi=\theta+\pi/2-\beta_k\) and
\(t_2+\pi=t_1+3\pi/2+\alpha_k\).

Writing \(\lambda=t_1/\theta\), we have uniformly

\[
 \frac{h(t_1)}{h(\theta)}=\frac1\lambda+o(1).
\]

Consequently, at the solution of the first three equations,

\[
 \frac{H(\theta)}{h(\theta)}
 =\frac\pi2\left(1-\frac3\lambda\right)+o(1).
\]

At the left endpoint, \(\theta=2\pi k/3\), \(\lambda\to4\); at the right endpoint, \(\theta=2\pi k\), \(\lambda\to2\). Hence

\[
 \frac{H(2\pi k/3)}{h(2\pi k/3)}\longrightarrow\frac\pi8>0,
 \qquad
 \frac{H(2\pi k)}{h(2\pi k)}\longrightarrow-\frac\pi4<0.
\]

For **each sufficiently large integer** \(k\), continuity and the intermediate value theorem give \(\theta_k\in I_k\) with \(H(\theta_k)=0\). Together with \(C=P=0\), the resulting four points are the vertices of an exact square. Their configurations are close to \((1,i,-1,-i)\), hence nondegenerate and order-preserving.

## Infinitely many distinct squares

The two \(A\)-strand parameters of the \(k\)-th square differ by

\[
 t_1-t_0=2\pi k+\pi/2+\delta_k(\theta_k)
 =2\pi k+\pi/2+o(1).
\]

For sufficiently large distinct integers \(k\), these intervals of possible parameter separation are disjoint; therefore the geometric squares are distinct. Their sides satisfy

\[
 s_k\sim\sqrt2\,r(\theta_k),
\qquad \theta_k\in[2\pi k/3,2\pi k],
\qquad s_k\longrightarrow0.
\]

This completes the special-case infinite-square existence argument. **It does not address arbitrary Jordan curves or establish a local parity invariant.**

## Computational independent check

The companion program `square_peg_round271_certify.py` solves and interval-certifies all 79 turn indices \(k=2,3,\dots,80\). The CSV contains the precise parameter values, side lengths, determinant values, and interval contraction upper bounds. All 79 determinant values are negative in the chosen parameter ordering, and the largest interval contraction upper bound is approximately \(0.061101\), comfortably below 1. The finite certificates validate examples, while the intermediate-value argument—not extrapolation from the list—provides the infinite result.

## Research provenance and remaining issue

The general square-peg conjecture remains open. The curve-specific theorem above is our deduction for an explicit double spiral, **not an asserted novel result in the published literature**. Published background includes Cantarella–Denne–McCleary on mod-2 parity for smooth embeddings and Hugelmeyer on square envelopes. The missing step for the unrestricted conjecture remains control of odd mod-2 parity at zero-size configurations on general continuous Jordan curves.