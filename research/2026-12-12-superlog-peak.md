# C4c — a logarithmic bound on every peak and valley of a continuous additive profile

This paper-level argument uses the sector and dense genuine approximation hypothesis of [the rough profile test](2026-12-12-rough-rank.md). Write $g(r e^{i\theta})=r^2-f(\theta)$ with $f$ continuous, and keep a compact angular interval in the interior of the sector. Fix an interior level $s_*$ in the open interval of available limiting levels. Thus $s_*+f$ is uniformly positive on the compact interval. The assumptions on the genuine passages are those of [the smooth rank test, §1](2026-12-12-corrugated-rank.md), with only continuity required for the chart. In particular any finite choice of nearby available levels can be approximated simultaneously on one curve.

On an interval of width $W$ in this compact interval take the maximum of $f$ minus the larger endpoint value, or the smaller endpoint value minus the minimum. Call this nonnegative number $H$. **Unless all sufficiently advanced members of the approximating family contain a genuine exact square,**
$$
 H\le C W(1+\log(1/W))
$$
for all sufficiently small $W$, with uniform $C$. In particular a sequence of peaks or valleys with unbounded ratio to this bound suffices, without a converging angular blowup, a unique extremum, or any bound on the number of returns. The argument selects one fixed box, so its normalized side bound is positive and independent of the approximation index. This is not a local Lipschitz or bounded variation conclusion.

## First hits and scales

Take $H>0$ and $\sigma=1$ for a peak, $-1$ for a valley. Use the depth
$$
 d(x)=\sigma(f(0)-f(x))
$$
in angle coordinates translated so a maximizing point of $\sigma f$ is at zero. Below we may also reflect the angle coordinate, corresponding to a reflection of the entire configuration. For $0<v\le H$ write $L(v),R(v)$ for the distances to the first hits of depth $v$ going left and right from zero. Both are strictly increasing, by continuity and the intermediate value theorem. Set $P=L+R$. On $(-L(v),R(v))$ depth is strictly less than $v$, regardless of repeated maxima.

Fix a small scale $p>0$, put $e=Kp$ with a sufficiently large constant $K$ depending only on the compact chart, and take a depth $t>0$ with
$$
 t+15e\le H,\qquad p\le P(t)\le P(t+15e)\le 1.2p. \tag{1}
$$
Consider the two tests
$$
 L(t+13e)-L(t+4e)\ \ge\ R(t+4e)-R(t), \tag{2}
$$
or
$$
 P(t+4e)-P(t)\le p^2/4. \tag{3}
$$
Either test, including (2) after interchanging left and right, forces a square. We prove this before counting scales.

## Angular geometry

Use three angles $a,b,c$ for the successive vertices $A,B,C$ of a clockwise square. Write $\beta=b-a$, $\lambda=c-b$. In the frame rotated by $a$ and divided by the radius at $A$, put
$$
 A'=1,\quad B'=q e^{i\beta},\quad C'=(1-i)B'+i,\quad
 D'=1-i(B'-1),\qquad
 q=\frac{\cos(\beta+\lambda)}{\cos\lambda+\sin\lambda}.
$$
Indeed $\Im(C'e^{-i(\beta+\lambda)})=0$, and the real part is positive for small angles by continuity at zero. These are smooth formulas for $|a|,|b|,|c|\le1.2p$, including configurations that collapse at equal angles. The fourth angle $x_D=a+\arg D'$ on the small branch satisfies
$$
 x_D=a+\lambda+\beta^2-\lambda^2+O(p^3).
$$
For verification, $q=1-\lambda+\lambda^2-\beta^2/2-\beta\lambda+O(p^3)$. The argument is the arctangent of $(1-q\cos\beta)/(1+q\sin\beta)$, giving the expansion with uniform remainder. The negative quadratic correction when $|\beta|\ll\lambda$ will handle even extremely sharp flanks.

## The square box

For $j=A,B,C,D$ choose depths
$$
 d_A=t+14e,\qquad d_B=d_C=t+3e,\qquad d_D=t+e/2.
$$
Use the independent variables
$$
 a\in[-L(t+15e),0],\quad b\in[-L(t+4e),0],\quad
 c\in[0,R(t+4e)],\quad y\in[0,t+1.5e].
$$
Let $Z_j=\sqrt{S}\,e^{ia}j'$ denote the corresponding actual square points, where $S=s_*+f(0)+\sigma y$. All lie inside the chart for small $W$, uniformly by compactness, continuity of $f$, $H\to0$ and (1). They have squared radii differing from $S$ by at most $C_0 p$ because the primed coordinates are smooth and equal to 1 at zero, and $S$ is uniformly bounded. Fix $K$ so $C_0p<e/8$.

The nominal target levels are $s_j=s_*+\sigma d_j$. For the fourth angle alone, evaluate depth after clamping the angle to $[-L(t+15e),R(t+15e)]$. Denote the resulting depth by $\widetilde d$; outside that interval it equals $t+15e$. This avoids any need to control higher peaks outside the chosen interval. For the other three angles use the actual depth. The signed level residuals, allowing an error below $e/8$ in each target level, are
$$
 F_j=d(x_j)-d_j+y+\epsilon_j,\qquad |\epsilon_j|<e/4,
$$
where $x_A=a,x_B=b,x_C=c$, and $d$ is replaced by $\widetilde d$ for $D$. Indeed without the clamp they are $\sigma(g(Z_j)-\text{target}_j)$. A zero of $F_D$ cannot use the clamped extension since $t+15e-(t+e/2)+y-e/4>0$.

For $A,B,C$ the face at angle zero has strictly negative residual, and the outer angular face has strictly positive residual. At the high $y$ face $F_D>0$ since $\widetilde d\ge0$. At the low $y$ face assume the other three residuals vanish. Then
$$
 -L(t+15e)\le a\le-L(t+13e),\qquad
 -L(t+4e)\le b\le-L(t+2e),\qquad
 R(t+2e)\le c\le R(t+4e).
$$
The inner inequalities follow from the depth values and first hits, the outer ones from the chosen parameter faces. Consequently
$$
 0\le\beta\le .2p,\qquad p\le\lambda\le1.2p,\qquad
 \beta\ge L(t+13e)-L(t+4e).
$$
The angular expansion gives, for small $p$,
$$
 c-\beta-2p^2\le x_D\le c-\beta-p^2/2 .
$$
In particular $x_D\ge R(t)-.2p-2p^2>-L(t)$. By (2), $c-\beta\le R(t)$; alternatively (3) gives $c-\beta\le R(t)+p^2/4$. In either case $-L(t)<x_D<R(t)$, so $\widetilde d(x_D)<t$. The choice $d_D=t+e/2$ gives $F_D<0$ with margin at least $e/4$. No assumption on the rate of change of depth near $R(t)$ is used.

## Genuine contacts

All four adjusted nominal levels lie in the open level interval for small $W$. Fix a successful box. Approximate each nominal level by an available one and then use the actual $g$ value of a point on a genuine passage at that level as target, keeping total errors below $e/8$. Use four independent passage parameters and add the four equations matching their angles to $x_j$. The predicted angles are in the interior of the chart, so each additional equation has strict opposite signs on its own endpoint faces. The preceding face inequalities remain valid uniformly.

On the low $y$ face subtract a sufficiently large multiple of $F_A^2+F_B^2+F_C^2$ from $F_D$, tapering the multiple linearly to zero at the high face. This enforces strict negativity throughout the low face by compactness and the already proved sign at simultaneous zeros. It leaves common zeros unchanged. Poincaré–Miranda on the eight-dimensional product box gives a common zero. Matching angles and levels yields four genuine points because the clamp is inactive at any zero. A collapsed square would have $a=b=c=0$ by the angle ranges, where the first three signs exclude a zero. The same strict signs exclude collapse uniformly for this fixed box, by compactness even allowing arbitrary target errors at most $e/8$.

## Counting depths

Suppose no successful box exists. Partition $(0,H]$ by the bins
$$
 p\le P(t)<1.2p,\qquad p=W(1.2)^{-m},\qquad m=0,1,\ldots .
$$
Each nonempty bin is an interval, possibly with excluded endpoints or a singleton, since $P$ increases. In one bin let $e=Kp$ and lay down a grid $t_i=t_0+4ie$ in any closed subinterval of it, starting at its lower end. Write $b_i=P(t_i+4e)-P(t_i)$ when defined inside the subinterval. Whenever $t_i+15e$ still belongs to the subinterval, failure of (3) gives $b_i>p^2/4$. Failure of (2) in **both** orientations gives, by adding the two strict inequalities,
$$
 b_{i+1}+b_{i+2}\le P(t_i+13e)-P(t_i+4e)<b_i .
$$
Thus one of the next two increments is less than half the current one. Start at $i=0$ and repeatedly move to that smaller increment as long as the current point has the required $15e$ of room. Initial size is at most $.2p$ and every tested size exceeds $p^2/4$, so at most $O(1+\log(1/p))$ moves are possible. Each advances at most $8e$, and the untested tail has length at most $15e$. Taking the supremum over closed subintervals bounds the whole bin length by $O(Kp(1+\log(1/p)))$. Summing the geometric series and its first moment gives $H=O(W(1+\log(1/W)))$.

This is a restriction on reversals of a continuous additive profile. It does not bound the oscillation on a monotone interval, force a differentiability point, or extract additive profiles from the original paired winding. C4 remains open.

## Consequence for variation of the limiting profile

On any compact interior angular interval, suppose the approximation hypothesis holds along a square-free sequence. The peak and valley estimate above implies finite p-variation of the limiting f for **every p > 1** on this interval. This conclusion concerns f only. No variation bound for the genuine approximating arcs is inferred.

Indeed normalize the angular interval affinely to [0,1]. For any [a,b] of length w, every value on it lies between the endpoint values up to an error

    E(w) = C w log(e/w).

To see this, if a maximum exceeds both endpoint values by H > 0, use the two first drops of height H on either side of a maximizing point. Their separation is at most w. The peak bound applies since x log(e/x) is increasing on (0,1]. Apply the valley bound for a minimum. Constants can absorb the angular normalization and large intervals by boundedness of f. A maximizing interval with a flat top causes no problem for the first drops.

For a partition with n increments, insert its points into [0,1] recursively, splitting each current block at its middle partition index. Each split increases the sum of absolute increments by at most twice E of that block's length, by the triangle inequality on the line (see `profile_split` in [ChordGrid.lean](../SquarePeg/ChordGrid.lean)). At depth j there are at most 2^j blocks with total length at most one. By concavity and monotonicity of E, padding by zero lengths, the total increase is at most

    2 · 2^j E(2^(−j)) = 2 C (1+j log 2).

There are at most ceil(log₂ n) splitting depths. Thus the sum is O((1+log n)²), uniformly over partitions of that size. Sort the absolute increments of any partition as a₁ ≥ a₂ ≥ … . Keeping just the endpoints of the k largest increments and the two original endpoints gives a partition with at most 2k+1 increments still containing those k increments. Hence k a_k ≤ C′(1+log k)². The sum of the p-th powers is uniformly bounded by the convergent series with terms (C′(1+log k)²/k)^p. This proves the claim. It does not give bounded variation at p = 1 or differentiability on a set of positive measure.
