# The four polar readings can occur about every interior point

**Paper theorem.** There is a single Jordan curve $\Gamma$, a constant $c_0>0$ and an open neighborhood $V$ of
$$
 v_*=(5\pi/4,\ \pi/4,\ \pi/4,\ 0)
$$
such that for **every** interior point $O$ and **every** $v\in V$ there are four points in positive cyclic order $X,Y,Z,W$ on $\Gamma$ with
$$
 (\Delta_{WX},\Delta_{XY},\Delta_{ZW},L_Y-L_Z)=v,\qquad L_Y,L_Z>c_0.
$$
Here $R_J=|J-O|$ and $\Delta_{JK}$ is the signed change of a lifted argument along the positive boundary arc from $J$ to $K$, in radians. As in [the angular test, §7](gap-sector.md), put
$$
 L_Y=R_Y-R_W-\sqrt2\,R_X,\qquad L_Z=R_Z-\sqrt2\,R_W-R_X .
$$
The witnesses can have a common positive lower bound on all six pairwise distances, independent of $O$ and $v$. For each fixed $O$ the witnesses can even be chosen continuously in $v$. We make no continuous choice in $O$.

The example contains an explicit square. It rules out a contradiction based solely on the four-reading property, even with uniform margins, positive ordering, and the Jordan hypothesis. The implication from square exclusion to the property is untouched. Ruling out their conjunction still requires information beyond the property.

## 1. A narrow ribbon making two turns

Let $T$ be the continuous period-one triangular wave equal to $2u$ for $0\le u\le1/2$ and $2-2u$ for $1/2\le u\le1$. Fix sufficiently small $0<\eta<1/10$, let $\kappa=\eta/1000$ and $\tau=\kappa/2$, and take a large positive integer $N$. Define the closed ribbon as the image of $[0,4\pi]\times[0,\tau]$ under
$$
 (t,h)\longmapsto
 \left(1+\eta T\left(\frac{Nt}{2\pi}\right)+\frac{\kappa t}{2\pi}+h\right)e^{it}.
$$
Angles are measured about the origin, which is separate from the probe $O$. This is an embedding. Equal images require angles differing by a whole number of turns, and each additional turn shifts the entire radial interval by $\kappa>\tau$. Its upper edge $h=\tau$ runs in increasing $t$ in the positive boundary orientation, since the ribbon is on its radially inward side.

Replace the initial radial edge from $P=(1,0)$ to $Q=(1+\tau,0)$ by the other three edges of $[1,1+\tau]\times[-\tau,0]$. This square meets the closed ribbon precisely in $PQ$. Indeed, at negative height and positive horizontal coordinate a ribbon point has $t>3\pi/2$ and hence radius at least $1+3\kappa/4$. Throughout the square the radius is at most $\sqrt{(1+\tau)^2+\tau^2}<1+3\kappa/4$. At height zero the later turns also miss $PQ$. The new boundary is a Jordan curve, denoted $\Gamma_N$, containing all four square vertices. The closed region is the union of the ribbon and the square, as follows also by adding their positive boundary windings off the shared edge. Thus every interior point is $O=a e^{i\phi}$ with
$$
 1\le a\le1+2\eta,\qquad 0\le\phi<2\pi .
$$
This modified edge will never host any of our four polar witnesses.

## 2. Four ideal radial segments

Rotate coordinates by $-\phi$ so the probe is $O=a$ on the positive real axis. The desired directions from the probe for $X,Y,Z,W$ are respectively
$$
 \alpha_X=5\pi/8,\quad\alpha_Y=7\pi/8,\quad
 \alpha_Z=9\pi/8,\quad\alpha_W=11\pi/8 .
$$
Prescribe their distances **from the origin** by
$$
 b_X=b_W=1+\eta/20,\qquad b_Y=b_Z=1+4\eta/5 .
$$
The ideal points are $a+R_J e^{i\alpha_J}=b_J e^{i\gamma_J}$, using the larger root
$$
 R_J=-a\cos\alpha_J+\sqrt{b_J^2-a^2\sin^2\alpha_J}.
$$
The roots are positive and smooth near $a=b_J=1$, uniformly for small $\eta$. At $a=b_J=1$ the global angles $\gamma_X,\gamma_Y,\gamma_Z,\gamma_W$ are $\pi/4,3\pi/4,5\pi/4,7\pi/4$. They stay in this order and in $(\pi/6,11\pi/6)$ for small $\eta$.

Symmetry gives $R_X=R_W$ and $R_Y=R_Z$. Write $s=\sin(\pi/8)$ and $c=\cos(\pi/8)$. The common surplus
$$
 H(a,\eta)=R_Y-(1+\sqrt2)R_X
$$
vanishes at $(1,0)$ since the two radii there are $2c$ and $2s$ and $c/s=1+\sqrt2$. Differentiation at that point gives
$$
 H_\eta=\frac{4}{5c}-\frac{1+\sqrt2}{20s}>\frac14,\qquad
 H_a=c-\frac{s^2}{c}-(1+\sqrt2)\left(s-\frac{c^2}{s}\right)>0 .
$$
For the first bound one may use $s>1/3$, $c<1$ and $1+\sqrt2<5/2$. Both strict bounds persist in a neighborhood. Integrating first in $\eta$ and then in $a$ gives $H(a,\eta)>\eta/4$ throughout $1\le a\le1+2\eta$ once $\eta$ is small enough.

## 3. The four-dimensional calculation

At each ideal point allow the origin radius to vary along a fixed ray of angle $\gamma_J$. Write $\theta_J$ for the argument about $O$ on the branch $(0,2\pi)$. These four angles are valid independent local coordinates because the derivative of $\arg(b e^{i\gamma_J}-a)$ in $b$ is $-a\sin\gamma_J/|b e^{i\gamma_J}-a|^2\ne0$. On each ray,
$$
 R=\frac{a\sin\gamma_J}{\sin(\theta-\gamma_J)},\qquad
 \frac{dR}{d\theta}=-R\cot(\theta-\gamma_J).
$$
For now use the local readings
$$
 \left(2\pi+\theta_X-\theta_W,\quad
 \theta_Y-\theta_X,\quad\theta_W-\theta_Z,\quad
 R_Y-R_Z+(\sqrt2-1)(R_W-R_X)\right).
$$
They equal $v_*$ at the ideal points. The first three rows have kernel exactly the common rotation of all four angles. At $(a,\eta)=(1,0)$ the derivative of the last reading along that rotation is
$$
 -4c\cot(\pi/8)+4(\sqrt2-1)s\cot(3\pi/8)<0 .
$$
Consequently the derivative in the four radial variables is invertible. By continuity and the shrinking range for $a$, it remains invertible at every chosen ideal tuple for all sufficiently small $\eta$. Fix one such positive $\eta$ from now on.

## 4. Replacing the segments by actual arcs of one curve

For each ideal direction take the period interval of the outer edge $h=\tau$ whose angular range contains $\phi+\gamma_J$ in its closure. Choose either interval in case of a tie. Use its rising half, parametrized by the origin radius $b$. This half includes every radius in
$$
 I=[1+\eta/40,\ 1+9\eta/10],
$$
because the drift and thickness sum to at most $2\kappa+\tau$ and the wave height is $\eta$. Both prescribed values $b_J$ are in the interior of $I$. In the rotated frame the arc has direction $\widetilde\gamma_J(b)$ satisfying
$$
 |\widetilde\gamma_J(b)-\gamma_J|\le 2\pi/N,\qquad
 |\widetilde\gamma'_J(b)|\le\pi/(N\eta).
$$
The second inequality follows by inverting the slope of the rising radius. For large $N$ the four arcs are disjoint, in the required order on the **same** positive outer edge. The full arc from $X$ through $Y,Z$ to $W$ has $t-\phi\in(0,2\pi)$, even if $\phi$ is near the end of its range. This is why the two turns were included. No point on this arc lies on the positive horizontal ray from the rotated probe $a$, since every point of that ray also has origin angle zero modulo $2\pi$. Hence the differences in §3 really are the lifted increments on $XY,YZ,ZW$. The increment on $WX$ follows by subtracting their sum from the total positive winding $2\pi$.

Take $c_0=\eta/8$. We justify a uniform neighborhood of $v_*$ even though the periods chosen for a probe need not depend continuously on it. Suppose there were no positive lower bound on both the neighborhood radius and the pairwise distances valid for all probes and all sufficiently large $N$. Choose $N_j\ge j$ and a failing interior probe for the bounds $1/j,1/j$, requiring a continuous selection over the reading ball with both surpluses above $c_0$ on the four chosen arcs. After rotating the probes as above, pass to $a_j\to a_*\in[1,1+2\eta]$. The four arcs on $I$ converge in $C^1$ to the ideal radial segments for $a_*$ by the displayed estimates. Thus on a small closed ball around the ideal tuple of radii, strictly inside $I^4$, the reading maps $F_j$ converge in $C^1$ to the ideal map $F$. All angle charts there are away from their cut and the probe. Shrink this ball so that all pairwise distances have a positive lower bound and both surpluses exceed $c_0$ with room to spare, including for all large $j$.

For clarity, let $M$ be the inverse derivative of $F$ at the ideal tuple. By shrinking the ball and taking $j$ large, the derivative of $b\mapsto b-M(F_j(b)-v)$ has norm at most $1/2$ there. For every $v$ in one fixed small neighborhood of $v_*$ the displacement of its center is less than half the ball radius. The map therefore takes the ball into itself and gives a unique fixed point in the ball by contraction, continuous in $v$. This gives all the requested witnesses, contradicting the failure for $1/j,1/j$. Choose any one sufficiently large finite $N$ to finish the proof.

## 5. What the example tests

All probes in this argument belong to a single bounded Jordan domain. The construction gives the exact lifted readings, a neighborhood in four dimensions and uniform positive surplus. It even works when the probes approach the boundary. Nearby probes can use different groups of teeth. Thus uniformity of the data alone cannot turn the local condition of [§7](gap-sector.md) into a contradiction. The remaining question concerns additional constraints imposed by the absence of squares, such as a prescribed noncancelling global degree or a linked family over the probe domain. This construction makes no claim about those stronger conditions.
