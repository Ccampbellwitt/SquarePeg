# Local exterior tests from three observers

In the [side continuation](side-passage.md) retain the positive cyclic order $B,C,A$, the three opposite-mark windings zero, the respective windings at $Q$ equal to $0,0,1$, the labels $W_B=90,W_C=270$, and an interior $Q$. Use degrees, $s=|B-A|$, and the observer functions $U_R,V_R,W_R$ with first term at $B,C,A$ respectively and second term at $Q$.

## 1. Checking the integer turns

For the geometry normalize $A=0,B=1-i,C=1+i,Q=2$. The observer identity $U_A=315$ follows from the positive arc $A\to B$ whose turn at $Q$ is 405. Explicitly, for interior $Z$ the expression
$$
 (\Theta_A(B)-\Theta_A(Z))-(\Theta_B(A)-\Theta_B(Z))-\Delta_Z(A,B)
$$
is constant by its fixed residue modulo 360. At $Z\to C$ the three terms are $-90,45,45$, by the zero opposite windings. At $Z=Q$ the last two are $90,405$, giving $U_A=315$. The zero opposite winding of $B\to C$ gives $V_A-U_A=90$. The corresponding turns at $C,B$ give $U_C-W_C=45$ and $W_B-V_B=45$. Thus
$$
 V_A=405,\qquad U_C=315,\qquad V_B=45 .
$$

## 2. The two radii interchange

For a boundary observer $a$ let $M_a(r)$ and $m_a(r)$ be the extrema of the lifted angle on the closed domain at distance $r$ from $a$ whenever the fiber exists. Since $Q$ is interior, it cannot minimize its angle on its own circle. Thus
$$
 M_A(s)-m_A(\sqrt2s)>405,\qquad
 M_C(\sqrt2s)-m_C(s)>315,\qquad
 M_C(s)-m_C(s)>270.
$$
In particular the sum of the first two exceeds 720.

At either observer choose a path from $Q$ to the mark in the first term of the turn, contained in the open domain except for its endpoint. Suppose the path stays within radius $R_a$ of $a$ and an exterior cut $a+r\exp(i\phi_a(r))$ exists for $0<r<R_a$, with a continuous real angle. On the path the argument about $a$ minus $\phi_a$ has a branch strictly between 0 and 360. At $A$ use the path to $C$, and at $C$ use the path to $B$. Subtraction at the two endpoints gives
$$
 \phi_A(s)-\phi_A(\sqrt2s)>45>
 \phi_C(s)-\phi_C(\sqrt2s).
$$
Hence a single radius-dependent cut law up to individual rotations rules out the configuration, regardless of its pitch or oscillation. It suffices that the second cut turns at least as much inward as the first at these radii. Either individual inequality already excludes a mark if an available cut has the reverse weak bound.

For a shrinking sequence these paths can be chosen uniformly small. Fix a homeomorphism $f$ from the closed unit disk to the closed Jordan domain. Use images of the straight segments between inverse images. If $\omega_f$ and $\omega_{f^{-1}}$ are moduli of continuity then either path lies within
$$
 D(s)=\sqrt2s+\omega_f(\omega_{f^{-1}}(\sqrt2s))
$$
of its observer. Thus an exterior cut available up to any fixed local radius suffices for all small sides.

## 3. A hidden arc of diameter greater than the side

On the positive $A\to B$ arc the continuous angle $V_R$ starts at 405 and ends at 45. Its first value 360 occurs at some $Z$ collinear with $C,Q$ and outside their closed segment. Consequently $|A-Z|>s$ by the right angle at $C$. A later 180 gives a boundary mark in the open segment $CQ$.

Take one fixed path $\gamma$ from $Q$ to $C$ in the open domain except at its last point, as above. For every $R$ on the arc $A\to Z$ before $Z$, the turn of this path at $R$ exceeds 360. Hence every ray from $R$ meets the open domain on this same path. Between $A$ and $Z$ even a compact subarc of diameter greater than $s$ can be used, by strictness at $Z$. Every such $R$ lies in the convex hull of $\gamma$, since strict separation from a convex hull would preclude a turn of 180 or more. This subarc has diameter at most $\omega_f(\omega_{f^{-1}}(s))$. In particular no mark of it can have an exterior straight segment of that length or longer.

At $C$ the turn $U_C=315$ leaves at most the 45-degree sector between the directions $CB$ and $CQ$ for an exterior ray. With the small paths this is a local obstruction within distance $D(s)$. Any open exterior cone wider than 45 with that radius is forbidden at $C$.

An exterior-path version needs no radius bound. Extend $V_R$ to $R$ outside the domain by the turn of the same fixed path. This continuous function tends to zero at infinity. Every path from $A$ to infinity otherwise outside the domain therefore has a hit of the extension of line $CQ$ at level 360 followed by a hit of $(C,Q)$ at level 180. This does not preclude other earlier hits. The analogous $U_A=315$ forces a hit of $(B,Q)$. Thus no exterior route from $A$ to infinity can remain in the open half-plane on the $A$ side of either supporting line.

## 4. Finite barriers on every Jordan curve

Exterior tangent disks occur densely. Take exterior points tending to any boundary point and choose their nearest boundary marks. These also tend to the given point, and each open disk of radius the distance to the curve is exterior. The tangency mark admits an exterior cone of every aperture less than 180 up to some positive radius. No regularity is used.

Choose finitely many such marks with all intervening arcs of diameter less than any prescribed $\epsilon>0$. Below one common positive side threshold the two path estimates exclude every chosen mark as either $A$ or $C$. On a connected set of triangles below this threshold, each of the two projections stays in a single intervening arc. The other vertices are within $\sqrt2s$ of $A$. In particular a nested sequence of nonempty connected families with upper side bounds tending to zero has only one possible limit location. This localizes a collapsing end but does not preclude a singular limit.

The diameter estimate of §3 gives a one-scale test. If a finite set of marks, each admitting an exterior segment of length at least $\omega_f(\omega_{f^{-1}}(s))$, cuts the boundary into arcs of diameter at most $s$, then there is no selected interior configuration of side $s$. It suffices to have this mesh on the portions where the hidden arc can lie.
