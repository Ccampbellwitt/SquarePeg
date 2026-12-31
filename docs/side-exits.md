# Both opposite-ray cutoffs occur on positive local branches with unrestricted folds

For the [angular continuation](angle-passage.md), the construction below gives one exact-tip Jordan completion for each cutoff, with all the marked order, observer and winding labels. In each case the marked zero moves from the permitted side to the forbidden side as $r_Q$ increases, and the local signed degree of $(F,r_Q-\rho,H)$ is $+1$. This tests the proposed **pointwise** exclusions. It does not identify either branch with a small-radius seed component.

## 1. The common geometry

Use the following coordinates before translating the tip to zero and applying a similarity.
$$
 A=(0,0),\quad Q=(2,0),\quad B=(1,-1),\quad C=(1,1),\quad
 X=(1,0),\quad P=(3/2,0).
$$
Let $\kappa=1/10$. Take the polygon in the displayed order, closing to the first point.
$$
\begin{aligned}
 &(-.1,1),\ (.15,-1.5),\ (.4,-1.5),\ (.4,1.5),\ (1.5,1.5),\ (1.5,-2),\\
 &(3,-2),\ (3,2),\ (-1,2),\ (-1,-3),\ (1,-3),\ (1,1.25),\\
 &(.6,1.25),\ (.6,-1.75),\ (-.5,-1.75),\ (-.5,1).
\end{aligned}
$$
All segments except the first are axis parallel. The first is the line $a_x=-\kappa a_y$ in the indicated height range. Their coordinate intervals show that nonneighboring segments are disjoint. In particular $B,X,C$ lie in that order on the upward edge at abscissa one, and $A$ is on the first edge. The ray from $Q$ to the right meets only the upward edge at abscissa three. Thus the orientation is positive and $Q$ is interior.

The loop closed from $B$ to $C$ retraces a segment. The loop closed from $C$ to $A$ lies at abscissas at most one and misses the rightward rays from $B$ and $Q$. The loop closed from $A$ to $B$ meets the rightward ray from $Q$ once positively. It meets the rightward ray from $C$ at abscissas $1.5,3$ with opposite signs. This verifies the three opposite-mark windings $(0,0,0)$ and the three windings about $Q$ in the order $(0,0,1)$.

A path from $Q$ to $A$ passes successively through
$$
 (2,1.8),\qquad (.2,1.8),\qquad (.2,0).
$$
All but its last point lies in the interior, as is seen from the edge intervals. Measuring the changes of argument along this path gives
$$
 W_B=90,\quad W_C=270,\quad W_X=180,\quad W_P=180.
$$
For instance $Q-C$ starts at $-45$ and $A-C$ ends at $225$, with the path passing above $C$. The polygonal arc from $A$ back to $X$ along the reversed boundary through $C$ stays strictly to the left of $P$ and has zero net change of argument about $P$. Therefore $w=x=180$. The remaining mark angles relative to $\theta_Q$ are $180+\arctan 2$ and $180-\arctan 2$ respectively at $B,C$.

Insert the prescribed tip within the disk of radius $r_0=1/16$ about $P$. Only the vertical edge through $P$ enters this disk. For $0<r\le r_0$ put $v=\log_2(r_0/r)$ and use polar angles relative to $P$ in degrees
$$
 \theta_{\rm out}=360v-90-18\min(v,1),\qquad
 \theta_{\rm in}=360v+90+18\min(v,1).
$$
Traverse the incoming arm toward $P$ and then the outgoing arm away. At each radius the separation is between 180 and 216, so the two simple arms are disjoint off the tip and have the correct endpoints. This replacement preserves all computations above. The path and relevant observers stay outside the disk, and the changed boundary segment is homotopic to the old one there relative to its endpoints. With $\theta_Q=0$ the two boundary angles at the cut circle are $-90$ on departure and $90$ on arrival. For example the lift at $A$ is 180 and following the boundary from there to the upper cut point ends at 90. The punctured rest of the polygon changes angle by 180 from lower to upper cut point, as also follows from its single positive crossing of the horizontal ray to the right from $P$. Translating by $-P$ and multiplying by $2^{108/360}/r_0$ therefore imposes the terminal phases 0 and 216.

## 2. Positive local exit at the observer cutoff

Keep the original coordinates for the computation. With $s,d$ small, move $B,C$ to heights $s-1-d$ and $s+1+d$ on the same upright edge. The formulas give
$$
 A=(-d,s),\qquad Q=(2+d,s),\qquad X=(1,z).
$$
Here $z$ increases on the positive arc from $B$ to $C$. In these neighborhoods
$$
 F=\frac{-d+\kappa s}{\sqrt{1+\kappa^2}},\qquad
 H=2(1+d)(z-s),\qquad
 r_Q=\sqrt{(1/2+d)^2+s^2}.
$$
Thus $d=\kappa s$ and $z=s$ give a smooth local family with all the same discrete labels. The three-contact side is $\sqrt2(1+d)$. The change from $(s,d)$ to the two heights preserves orientation, with determinant 2. The Jacobian determinant of $(F,r_Q,H)$ with respect to $(s,d,z)$ at zero equals $2\kappa/\sqrt{1+\kappa^2}>0$. For $s$ increasing through zero, $r_Q$ has derivative $\kappa>0$. The angular derivatives along the solutions, in radians, are
$$
 x'(0)=-2-2=-4,\qquad w'(0)=-2/3-2=-8/3.
$$
In particular the configuration reaches $x=180$ from $x>180$ while $w$ is strictly above $-180$. All four vertices stay distinct and $Q$ stays interior.

## 3. Moving the tip around the fixed marks

An ambient deformation permits a separate lower-cutoff example and arbitrary integral shifts. Move $P$ along a smooth loop $p(t)$ based at $P$ in the complement of $A,B,C,Q,X$. Realize this motion by an ambient isotopy equal to the identity near all five fixed points and equal to translation on a sufficiently small disk carried along $p$. For instance integrate the vector field $p'(t)$ multiplied by a smooth cutoff about $p(t)$, equal to one on a disk of radius $\epsilon$ and zero outside radius $2\epsilon$, where $2\epsilon$ is smaller than the distance of the loop from the fixed points. The time-one map is the identity near $P$ as well. The image curve therefore has the same exact tip. The lifted angle can be normalized continuously at a point on the tiny translating outgoing arm, so the terminal phases do not change.

All order, square, interior and winding conditions persist. The opposite-mark and $Q$ windings are homotopy invariant because the marked endpoints, test points and closing chords stay fixed. For $W_B,W_C,W_X$, carry the path from $Q$ to $A$ by the isotopy. Each reading is continuous with a fixed residue, hence constant. In contrast, the change in the lifted argument of $Z-p(t)$ for a fixed mark $Z$ is $360 n_Z$, where $n_Z$ is the winding number of the loop about $Z$. Consequently
$$
 w_{\rm new}=180+360(n_A-n_Q),\qquad
 x_{\rm new}=180+360(n_X-n_Q).
$$
The windings can be prescribed independently by following a connecting path to a small circle around the chosen mark, making the desired turns, and returning along the reversed connecting path. No restriction on the size of angular reversals is imposed. Taking $n_A=-1$, $n_X=1$ and all other windings zero gives
$$
 w_{\rm new}=-180,\qquad x_{\rm new}=540.
$$
The local family of §2 is literally unchanged on small enough neighborhoods of all five fixed points. So are its signed degree and angular derivatives. This gives a positive local exit through $w=-180$ with strict observer cutoff. Choosing $n_A=k$ and all other windings zero instead realizes every $w=180+360k$ at $x=180$, in particular every higher-turn case $k\ge0$.

These examples preclude a proof from the listed static labels and the direction of local degree alone. Testing the global continuation from the prescribed initial slice requires additional information. The construction makes no claim that the curve is square-free or that the component containing a displayed exit misses all fourth contacts.
