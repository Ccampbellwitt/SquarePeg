# Moving the polar cut with exact squared-radius balance

December 28, 2026 · Paper proof · Square Peg research

**Main consequence.** If a Jordan curve has no square, a single connected family realizes every prescribed largest polar increment from $135^\circ$ to $225^\circ$ about any chosen interior point. The four original boundary contacts obey an exact equality of sums of squared radii throughout. The center moves from one side of the line through $W,X$ to the other relative to those marks. At $180^\circ$ this line cuts the actual chord at the center. The statement also allows the probe to depend continuously on the ordered tuple. The unrestricted simultaneous midpoint remains open.

## 1. Setup and hypotheses

Orient a Jordan parametrization $\gamma$ of period one positively. For a probe $O$ in its bounded component $\Omega$, put $r=\operatorname{dist}(O,\Gamma)>0$. Write $R_V=|V-O|$ for a boundary mark $V$. Let $\Delta_{UV}$ be the signed change of lifted polar argument along the indicated forward subarc from $U$ to $V$, in degrees. These increments are jointly continuous in the endpoints with the arc specified and in the probe. For example, on sufficiently short parameter pieces the argument differences have single local branches and add to the lifted change. No radial monotonicity is required.

For the fixed-probe theorem a continuous closed curve with winding $+1$ about $O$ suffices. Assume that there is no positively ordered square of side at least $\sqrt2\,r$ on the curve. In the moving-probe application we assume square exclusion.

Use tuples $Y,Z,W,X$ in cyclic order in a circle times the closed simplex of four forward gaps. Define
$$
 A=W-Y,\quad B=X-Z,\quad D=X+Z-Y-W,\qquad S=(B-iA,D).
$$
We use the moving-cut parity construction of [Gap sector, §7](gap-sector.md). The new choices are a full interval of angular cuts and a deformation linear in **squared** radii. The resulting radial equality differs from the linear-surplus equality for that earlier deformation. Their witnesses need not coincide.

## 2. The angular face has no intersections with another active face

Take $0\le\lambda\le90^\circ$ and set $c=225^\circ-\lambda$. Impose all four angular inequalities $\Delta\le c$ on the current curve. The increments add to $360^\circ$, so at least one is in $[90^\circ,225^\circ]$. If all current radii are at least $r$, the endpoints of this side are at distance at least $\sqrt2\,r$. Thus full collapse is impossible in the cut. At $S=0$ an adjacent collision forces full collapse. These roots are genuine positively oriented squares.

At a root on the face $\Delta_{WX}=c$ translate $O$ to the origin and rotate so $W=a>0$ in the current frame. Put $\kappa=\exp(i45^\circ)$, with angular notation in degrees throughout. Write $X=-b\kappa\exp(-i\lambda)$ for $b>0$. The square equations give
$$
 Y=-i\big(a+\sqrt2 b\exp(-i\lambda)\big),\qquad
 Z=\bar\kappa\big(\sqrt2 a+b\exp(-i\lambda)\big).
$$
Indeed $Y=W+(1+i)(X-W)$ and $Z=W+i(X-W)$. Write
$$
 \alpha=\arg(a+\sqrt2 b\exp(i\lambda)),\qquad
 \beta=\arg(\sqrt2 a+b\exp(i\lambda)).
$$
Both arguments are in $[0,\lambda]$. If $\lambda>0$, then $0<\beta<\alpha<\lambda$, since the argument of $1+s\exp(i\lambda)$ increases strictly with $s>0$. If $\lambda=0$ both are zero. Modulo $360^\circ$ the other three increments are
$$
 \Delta_{XY}=45^\circ+\lambda-\alpha,\qquad
 \Delta_{YZ}=45^\circ+\alpha-\beta,\qquad
 \Delta_{ZW}=45^\circ+\beta.                                         \tag{1}
$$
These representatives lie in $[45^\circ,135^\circ)$ and sum to $360^\circ-c$. The upper cuts forbid adding a positive period, and the total sum then forbids subtracting any period. Thus (1) gives the actual lifts and all three are strictly below $c$, even at $c=135^\circ$. This proves uniqueness of the active face.

The current radii at $Y,Z$ satisfy
$$
 |Y|^2=a^2+2b^2+2\sqrt2\,ab\cos\lambda,\qquad
 |Z|^2=2a^2+b^2+2\sqrt2\,ab\cos\lambda .                            \tag{2}
$$
In particular they are at least $\sqrt3\,r$ if $a,b\ge r$.

## 3. An odd protected face degree

In the first stage of a deformation set
$$
 \gamma_t(u)=O+\sqrt{(1-t)|\gamma(u)-O|^2+tr^2}\,
                 \frac{\gamma(u)-O}{|\gamma(u)-O|},\qquad 0\le t\le1 .
$$
Then straighten the polar lift on the circle of radius $r$ to constant angular speed by linear interpolation, and finally stretch the circle to the centered axis-aligned ellipse of semiaxes $r,1.1r$ with positive traversal. After stage one no active square face is possible by (2). At the beginning there is no square in the cut by the size bound and hypothesis.

On the ordered configuration domain times the first stage take the ordinary five-real-variable test
$$
 \big(S(\gamma_t),\ \Delta_{WX}-c\big) .                            \tag{3}
$$
Here $S(\gamma_t)$ means the four marks evaluated on $\gamma_t$, and the polar increments in this stage have their original values. Restrict the other three increments to be strictly below $c$. The zero set is compact in the free interior, with $0<t<1$ and all four parameters distinct. This follows from §2, the endpoint bounds and compactness of the closed cut. These facts ensure that the ordinary degree of (3) modulo two is defined by excision, even if the angular inequality domain has rough boundary.

**The degree is one modulo two.** Here are details of the parity identification. Cyclic rotation sends $S$ to $(-i S_1,-S_2)$ and permutes the four cuts. In the free quotient the test is a section of a real rank-four bundle. The final ellipse has exactly one transverse orbit of squares, all with increments $90^\circ$. Indeed opposite differences of its quadratic equation force the square center to be the ellipse center with independent derivatives. The two quadratic evaluations at orthogonal half-diagonals then force equal absolute coordinates, with independent derivatives since the semiaxes differ. The initial count in the cut is zero.

One can apply the endpoint argument with continuous data. Near the compact set of zeros in the closed cut in the full deformation, allow a small neighborhood of the cut inequalities and work in the free interior. Uniqueness of the active face at every boundary root and compactness keep the neighborhoods of the four boundary-root sets disjoint, with their other inequalities strict. There are no roots on parameter collisions or other parts of the cut boundary. Make a small equivariant approximation of the section and the four scalar cut functions near the compact zero set. Arrange transversality of the section and of each joint test with its one active cut, keeping the end counts fixed. This can be done in local quotient charts by smooth approximation and relative transversality, with the four copies transported by cyclic symmetry. Compactness keeps all new boundary roots in the chosen disjoint neighborhoods. The resulting cut zero set in the quotient is a compact one-manifold with boundary. Its endpoint parity shows that the number of boundary exits modulo rotation is odd. Each such orbit has exactly one representative with $WX$ active. Their parity equals the local degree of (3) by transverse approximation and homotopy invariance in its isolating neighborhood. This proves the assertion without assuming any differentiability of the original curve or of its cut levels.

## 4. Exact transfer to the original boundary

At a root of (3) put
$$
 \tau=\frac{t r^2}{1-t}>0,\qquad
 U=\sqrt{R_W^2+\tau},\qquad V=\sqrt{R_X^2+\tau}.
$$
The current radii $a,b$ in §2 are $\sqrt{1-t}\,U,\sqrt{1-t}\,V$. Hence the original marks satisfy (1) with $(U,V)$ in place of $(a,b)$ in the definitions of $\alpha,\beta$, and
$$
 \begin{aligned}
 R_Y^2-R_W^2-2R_X^2
 &=R_Z^2-2R_W^2-R_X^2\\
 &=2\tau+2\sqrt2\,UV\cos\lambda>0 .                                  \tag{4}
 \end{aligned}
$$
To see the factor $2\tau$, divide (2) by $1-t$ and subtract the common $\tau$ from the squared radius on the left. The balance can equivalently be written
$$
 R_Y^2+R_W^2=R_Z^2+R_X^2 .
$$
In particular $2O\cdot D=|X|^2+|Z|^2-|Y|^2-|W|^2$ in any fixed origin coordinates. For fixed marks with $D\ne0$ this is a line restriction on the probe.

For a quantitative angular bound put $\phi=\Delta_{YZ}-45^\circ=\alpha-\beta$. Multiplying the first argument input by the conjugate of the second gives
$$
 \tan\phi=\frac{UV\sin\lambda}{\sqrt2(U^2+V^2)+3UV\cos\lambda}
 \ \le\ \frac{\sin\lambda}{2\sqrt2+3\cos\lambda}.
$$
Thus $0\le\phi\le\arctan(1/(2\sqrt2))$, with $\phi=0$ precisely for $\lambda=0$. Every mark is genuine and every individual square in the face calculation was on the deformed curve. The original four marks satisfy (1) and (4). They need not form a square.

## 5. One family and moving probes

Over the entire compact interval $0\le\lambda\le90^\circ$ the same protection is uniform. In particular the physical pairwise distances on the original curve have a common positive minimum, even in the winding-one version. Indeed each of the four successive polar increments is strictly positive, with sum $360^\circ$, so no two rays coincide. A compact connected subset of the zeros of (3) covers the whole interval by the following argument. Each clopen piece of the compact zero set has constant degree modulo two on the fibers by compact isolation and continuation. If no component covered the parameter interval, every component would have a clopen neighborhood missing a fiber. Compact clopen separation and a finite disjoint refinement would make the total degree zero. The same argument works over any compact connected Hausdorff parameter space, using local constancy of degree.

For a square-free Jordan curve, let the probe and the cut parameter be **any continuous functions** of the ordered parameter tuple, even of the tuple together with $t$, with values in $\Omega$ and $[0,90^\circ]$, respectively. Use $r=\operatorname{dist}(O,\Gamma)$ at the assigned probe. The degree of (3) is still odd. Indeed, first compute it at constant assignments as in §3. Then deform the assignments to the desired ones. The interval is convex and the interior is homeomorphic to the open disk by Jordan–Schoenflies. The images during this deformation lie in compact subsets of the respective target spaces. At every possible zero the probe has its assigned value for all four marks. The exclusions of boundary, collision and endpoint roots from §§2–3 continue to hold. This ordinary degree homotopy on the **one labeled face** needs no cyclic equivariance of the assignments. Only the initial calculation used the quotient. The argument also applies to compact connected families of such requests and gives a connected set answering the entire parameter family.

One consequence concerns genuinely small configurations. Map the closed unit disk homeomorphically to the closed Jordan domain so its boundary map agrees with the parametrization. Choose $O$ at the image of $\rho e^{2\pi i y}$, where $y$ is the parameter of $Y$. As $\rho\uparrow1$, $R_Y$ tends uniformly to zero. By (4) $R_W,R_X$ and then $R_Z$ must also tend to zero. Thus the uniform protection just obtained is on compact subsets of the open disk. It cannot be taken independent of approach to the boundary in this example.

## 6. A chord through the probe

At $c=180^\circ$ we can put $W=a_0>0$, $X=-b_0<0$ in the original centered frame. Now $a_0=R_W,b_0=R_X$. Write $L=a_0+b_0$, $H=U+V$. The square on the deformed positions gives the original marks
$$
 Y=(-V-iH)\sqrt{1-\tau/(V^2+H^2)},\qquad
 Z=( U-iH)\sqrt{1-\tau/(U^2+H^2)} .
$$
This follows by dividing current coordinates by $\sqrt{1-t}$ and restoring the original radii along the same rays. The squared horizontal magnitude of $Y$ exceeds $b_0^2$ by $\tau H^2/(V^2+H^2)$, and the analogous excess at $Z$ is $\tau H^2/(U^2+H^2)$. Both vertical depths exceed $L$, since their squares exceed $H^2-\tau>L^2$. Consequently the entire square with side $WX$ extending downwards lies in the convex hull of $W,X,Y,Z$. Indeed $XY$ and $WZ$ cross the level $-L$ strictly to the left and right of those lower corners respectively. Both corners are interior to the hull.

In particular this hull has width strictly greater than $L$ in every direction. For the two coordinate directions this follows from the strict inequalities just proved, and for all other unit normals $(n_1,n_2)$ the embedded square alone has width $L(|n_1|+|n_2|)>L$. Since $L\ge 2r$, a winding-one curve contained in a strip of width $2r$ about an interior disk of radius $r$ must have a square of side at least $\sqrt2\,r$. This last implication uses the fixed-probe hypothesis in §1.

## 7. What remains to prove

The family imposes one simultaneous power identity on the original points for every angle in the sweep, including angles on both sides of $180^\circ$. Moving the probe and changing the angular request need not preserve any one tuple. In particular, evaluating the power identity at different probes cannot be subtracted to obtain $D=0$ without showing that the same marks occur. No global incompatibility for all Jordan curves is proved here.

This is a paper argument. Key checks for review are the lift choices and absence of simultaneous angular faces in §2, the quotient-to-labeled degree passage in §3, and the distinction in §5 between the constant-probe equivariant calculation and subsequent labeled continuation. The angular coordinate and squared-radius calculations can be tested independently of the degree argument.
