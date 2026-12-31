# A boundary observer on the moving diagonal

Consider the [selected initial degree](angle-seed.md) and a connected continuation with noncollapsed triangles, cyclic order $B,C,A$, and $Q$ strictly inside the positive Jordan curve $\Gamma$. Write $D$ for the closed Jordan domain. All angles are in degrees. The equations are
$$
 C-A=i(B-A),\qquad Q=B+C-A .
$$
Along the continuation assume the winding labels in the degree calculation. In particular the forward arcs $B\to C,C\to A,A\to B$ closed by their respective return chords have indices $0,0,0$ at $A,B,C$ respectively and $0,0,1$ at $Q$. The assertions below are paper arguments.

## 1. Two functions of an observer

For $R\in\Gamma$ let $\Theta_R$ be a continuous lift of the argument of $Z-R$ for $Z\in D\setminus\{R\}$. Such a lift exists since this punctured domain is homeomorphic to a closed disk minus a boundary point. Define
$$
 W_R=\Theta_R(A)-\Theta_R(Q),\qquad
 U_R=\Theta_R(B)-\Theta_R(Q)
$$
where the marked point in the first term differs from $R$. The differences are independent of the multiple of a turn used for the lift. They are continuous in all their arguments. Indeed, join the preimages of the two points by a straight segment in a closed-disk parametrization. The image avoids $R$ because the open segment is in the open disk if the endpoints differ. Its change of argument about $R$ varies continuously. This works also for continuously moving closed-disk parametrizations.

Put $P=0$ at the marked tip and $\theta=\Theta_P$. Then $W_P=w=\theta_A-\theta_Q$ when $A\ne P$ and $U_P=u=\theta_B-\theta_Q$ when $B\ne P$. The values $W_B=90$ and $W_C=270$ are established at the selected roots in the [initial calculation](angle-seed.md) and persist since the square fixes each of these values modulo 360. In particular
$$
 w\ge180\quad\Longrightarrow\quad B\ne P,\qquad
 C=P\quad\Longrightarrow\quad w=270 .
$$
Here $A=P$ is allowed with the convention $w=+\infty$. It causes no ambiguity in either conclusion because the three marks are distinct.

A second exact identity is
$$
 U_A=315 .
$$
To check the integer shift, temporarily replace $Q$ in the definitions by a point $Z$ in the open domain. Write $\Delta_Z(A,B)$ for the turn about $Z$ along the positive boundary arc $A\to B$. Then
$$
 \big(\Theta_A(B)-\Theta_A(Z)\big)-
 \big(\Theta_B(A)-\Theta_B(Z)\big)-\Delta_Z(A,B)
$$
is 180 modulo 360 by the endpoint vectors. It is constant on the connected interior. Let $Z$ approach $C$, which is off that arc. The three terms before taking the indicated differences tend respectively to $-90,45,45$, by the zero windings at the opposite marks. The constant is therefore $-180$. At $Z=Q$ the arc turn is $45+360=405$, proving the identity from $W_B=90$.

**Obstruction at $u=0$.** If $u=0$, then $U_P=0$ and $U_A=315$. Since $\Gamma\setminus\{B\}$ is connected there is an observer $Y$ with $U_Y=180$. Hence $Y$ lies strictly between $B$ and $Q$. In particular if $B$ is an endpoint of a radial interval on this lifted ray whose open part lies in the interior and contains $Q$, $u=0$ is impossible. Without that interval property the additional contact still follows.

## 2. Carrying a fourth mark on the same connected family

On the positive boundary arc $B\to C$ the observer $R$ never equals $A$. The values of $W_R-180$ at the endpoints are $-90$ and $90$. At a zero $X$,
$$
 W_X=180,\qquad X=(1-s)A+sQ,\qquad 0<s<1 .\tag{1}
$$
Indeed the rays from $X$ to $A$ and $Q$ point in opposite directions. The converse for an arbitrary mark on the segment would give only a congruence. Equation (1) specifies a real lift. In particular $X=P$ requires $w=180$.

On any compact connected family $S$ as above, there is a compact connected family of choices satisfying (1) projecting onto **all** of $S$. Parametrize the positive arc $B\to C$ continuously on $[0,1]$ using the positive circular parameter gap. For each member of $S$ the scalar function $W_R-180$ has degree one on $(0,1)$. Its zero set in $S\times[0,1]$ is compact. A clopen part of this zero set has locally constant fiber degree since disjoint compact pieces can be isolated on each slice and the same isolation works on nearby slices. More explicitly the isolating intervals can have compact closures and zero-free boundaries. The signs at the interval endpoints persist locally, and their signed crossing counts determine the degree even if $S$ is not locally path connected. Each such degree is therefore constant on $S$.

For each finite clopen partition take the union of the pieces with nonzero fiber degree. These compact unions have the finite intersection property by additivity and common refinement. At any point of their intersection every clopen neighborhood has nonzero fiber degree and projects onto $S$. The intersection of all these neighborhoods is the connected component of that point and still projects onto $S$ by compactness in each fiber. This proves the claim without requiring a continuous choice of an individual root.

The number $s$ in (1) is continuous and bounded away from both zero and one on this compact lift. The four boundary marks $A,B,C,X$ are distinct and have a uniform positive separation there. The fourth mark $X$ lies on the diagonal, so the result by itself does not put the corner $Q$ on the boundary.

For the continuation with an angular constraint on this mark, see [the marked diagonal argument](angle-passage.md). Its compactification permits the observer to reach the predicted corner at actual contact.
