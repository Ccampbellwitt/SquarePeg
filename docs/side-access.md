# One exterior graph supplies barriers on both arms

Continue with [the positive family](side-passage.md) for the limiting 216° tip. A proposed second point $Z$ is impossible if, in some orthonormal coordinates based at $Z$, the open exterior contains the graph
$$
 (x,f(x)),\qquad 0<x\le a,\qquad f(0)=0,\qquad
 |f(x)-f(y)|\le |x-y|\quad(0\le x,y\le a)
$$
for some $a>0$. Only this exterior arc needs the slope bound. The boundary may fold arbitrarily. A single straight segment into the exterior suffices, as does a regular $C^1$ exterior arc by using its initial tangent as the horizontal axis on a short piece.

## 1. A straight exterior segment at one point

First take any positive Jordan curve and an exterior slit, meaning $Z+tu$ in the open exterior for $0<t\le a$ and a unit vector $u$. We claim that on **each** punctured arm there are marks tending to $Z$ with straight exterior segments of a common positive length. Their directions can differ.

Cut a disk centered at $Z$ of radius less than $a$ by the two arms up to their first hits of its circle, and by the slit. These three simple arcs are disjoint except at $Z$. They divide the disk into three regions by the Jordan crosscut theorem. The region immediately left of the outward slit is bounded by the slit, part of the circle and the outgoing arm. The right region uses the incoming arm. Indeed the two arms alone form an oriented crosscut. Near $Z$ the exterior is on its right in positive traversal, so in counterclockwise order the exterior sector runs from the incoming to the outgoing arm. This can also be seen by straightening the crosscut to a diameter preserving orientation. The identification of the two arms is independent of the choice of exterior slit. Shrink the working neighborhood to miss the compact remainder of the boundary.

Suppose boundary marks $Y_n$ strictly left of the oriented line through the slit approach $Z$. Take $h>0$ with the disk of radius $2h$ in the working neighborhood. From $Y_n$ move parallel to $u$ for time $h$. The endpoint tends to the exterior point $Z+hu$ from the left and belongs to the left region for large $n$. The segment stays strictly left of the line. Its last boundary hit must belong to the outgoing arm, since after that hit it stays in the left region and it cannot hit the slit or the circle. Last hit times tend to zero because every compact subsegment $Z+[\delta,h]u$, $0<\delta<h$, has positive distance from the boundary. The hits approach $Z$ on the outgoing arm and allow exterior segments of length $h/2$. Right-side marks similarly give the incoming arm.

The needed marks exist after a possible change of slit. To get left marks put $u=(1,0)$. If there are none near $Z$, the local boundary lies in the closed lower half-plane. The open upper half-disk is exterior by connectedness and proximity to the slit. If any limiting boundary direction has angle $v\in[180,360)$, choose an upper slit of angle $t\in(0,180)$ with $0<v-t<180$. This supplies left marks. Otherwise the only limiting direction is the positive horizontal one. The closed left semicircle of directions is clear sufficiently near $Z$, so the downward ray is exterior by connection through the negative horizontal ray. All sufficiently near marks lie to its left. Reflect the argument for right marks. Take the smaller of the two lengths.

## 2. Pulling back the barriers

Extend $f$ constantly beyond each endpoint. The orientation-preserving homeomorphism
$$
 (x,y)\longmapsto(x,y-f(x))
$$
takes the given graph to a straight slit. Use §1 in the image and pull back only the exterior segments. The square equations, triangles and observer angles are kept in the original plane.

On any pulled-back segment every pair of forward displacement vectors has nonnegative dot product. For a vertical segment this is immediate. Otherwise all horizontal increments have the same sign and the slopes belong to $[m-1,m+1]$ for the straight segment's slope $m$. The product of two such slopes is at least $-1$, since if this interval straddles zero its smallest product is $m^2-1$. This proves the dot-product assertion. The forward shear at most doubles distances by the triangle inequality, so both sequences of pulled-back barriers extend to a fixed positive radius. The given graph itself supplies the same property at $Z$.

Radius along a barrier from its starting point is strictly increasing. For a vector $v$ from the start to a first mark and a nonzero forward increment $w$ we have $|v+w|^2\ge |v|^2+|w|^2$. The barrier has a continuous polar angle $\phi(r)$ at positive radii in one sector of width at most 90° by the same slope bounds. At radii $s,\sqrt2s$ write the vectors as $v,v+w$. Then
$$
 v\cdot(v+w)\ge s^2,\qquad
 \cos(\phi(s)-\phi(\sqrt2s))\ge 1/\sqrt2.
$$
Thus the absolute lifted difference is at most 45°, including at Lipschitz constant one.

## 3. Excluding the transfer

Choose a fixed side $t>0$ small enough that the paths from $Q$ to $C$ in [the disk chart](side-passage.md) at all sides $s\le t$ stay within the common barrier radius about $A$. If $A$ is any barrier point or $Z$, along such a path the argument minus the angle of the exterior cut at the same radius lies on a single branch in $(0,360)$ up to an additive full-turn multiple. Hence
$$
 405=V_A < 360+\phi(s)-\phi(\sqrt2s)\le405,
$$
a contradiction. This also applies at positive-side limits, since the exterior cut misses the closed domain except at the observer.

In particular the compact set of limiting apices at side $t$ misses $Z$. Choose a barrier on each side enclosing an arc around $Z$ missing this set. As in [§5](side-passage.md), the connected low-side crossing is trapped there until it reaches $t$, which is impossible. This rules out transfer to any point with the stated exterior access.
