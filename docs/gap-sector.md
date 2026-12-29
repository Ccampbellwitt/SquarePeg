# Two midpoint sign changes at a fixed gap

December 28, 2026 · Square Peg research · Paper theorems with selected Lean checks

**Result.** Suppose a Jordan curve has no inscribed square. At every prescribed forward parameter gap strictly between zero and one from $W$ to $X$, a single compact connected family of genuine boundary configurations has equal perpendicular diagonals and **both** signed midpoint projections take both signs. There is a positive lower bound on all six distances. This bypasses the $W=X$ collision in the sector used below. The two zeros lie at different configurations.

**Quantitative result in §7.** Write $r$ for the distance of an interior point to the curve. If the distant angular separations defined below fail to contain a neighborhood of $45^\circ$, a square of side at least $\sqrt2 r$ exists. Section 7 can be read on its own.

**A sufficient condition for a square.** For an interior point $O$ write $r=\operatorname{dist}(O,\Gamma)$. Look only at boundary points strictly farther from $O$ than $(1+\sqrt2)r$. If no two of these points make an angle strictly between $45^\circ$ and $90^\circ$ at $O$, there is an inscribed square of positive size. The rest of the curve is unrestricted. In particular all of those distant points may lie in one closed sector of aperture $45^\circ$, or in that sector and its antipodal sector. Their distances have no upper bound in this test.

The unrestricted simultaneous zero is open. A separate [area comparison](alternating-arms.md) treats the case where the graph arm changes with scale.

## 1. Exact configurations

Use an embedding of period one, with marks $Y,Z,W,X$ at ordered real lifts $y,z,w,x$ and nonnegative gaps $\alpha,\beta,\delta,\epsilon$ in that order, starting at $Y$ and summing to one. The parameter $y$ is taken modulo one. Put
$$
 A=W-Y,\quad B=X-Z,\quad D=X+Z-Y-W,\quad q=Z-Y,\quad k=W-X.
$$
Write $P=D\cdot A$ and $Q=D\cdot B$. The midpoint difference is $D/2$. On $B=\sigma i A$ for either sign and $A\ne0$, the conditions $P=Q=0$ give a square. We have
$$
 P-Q=|q|^2-|k|^2,\qquad 2q=A-B+D,\quad 2k=A-B-D.
$$

We use the two real readings $F$ from [the signed midpoint proof](signed-midpoint.md), §§3 and 6. The chord-argument lift $\chi(u,v)$ on $u<v<u+1$ gives the real angle $\theta=\chi(z,x)-\chi(y,w)$ and the constant odd multiple $c$ of $\pi$ given by exchanging a chord. Then
$$
 F=|B|^2-|A|^2+i|A||B|\arctan(\theta-c/2).
$$
The imaginary term is zero by extension at a zero diagonal. On its zero set away from collapse $B=\sigma i A$ where $\sigma i=\exp(ic/2)$. Rotation of the labels once negates $F$. We retain the lifted angle throughout. For the later coordinate formulas reflect once if necessary so that the selected relation becomes $B=iA$.

The only prior degree input is the **odd negative degree** on the fixed small spacing $s=\alpha+\delta$ in the order $\epsilon>3/4$, from the signed midpoint proof. In ordinary degree language the four readings $(F,D+\lambda A)$ in the three spacing-slice variables and $\lambda>0$ have odd degree there under square exclusion. Indeed division by $A$ and elimination of the real coordinate $\lambda$ reduce this to the negative branch of $(F,\operatorname{Im}(D/A))$ up to sign. The argument uses the entire indicated order, without imposing any additional cell restrictions.

## 2. Moving the cut to the side that could collapse

For a genuine angle solution write $D=aA+bB$. Orthogonality and equal lengths make the coefficients unique. At the four adjacent collisions they would have to be

| Collision | $(a,b)$ |
|---|---|
| $Y=Z$ | $(-1,1)$ |
| $Z=W$ | $(1,1)$ |
| $W=X$ | $(1,-1)$ |
| $X=Y$ | $(-1,-1)$ |

An opposite coincidence forces an adjacent one by the cyclic order. Both diagonals zero force full collapse. We make the following change in what we hold fixed.

**Step 1.** On small $s$ and $\epsilon>3/4$ rotate $D$ from $-\lambda A$ to $-\lambda B$ through $D=-\lambda((1-t)A+tB)$ for $0\le t\le1$. This is the first quadrant of the [previous continuation](folded-rays.md), §3. Only $X=Y$ could occur and it is excluded in this order. As $s\to0$, the short edges $q,k$ go uniformly to zero, and $|A|^2+|B|^2=|q+k|^2$ forces uniform clustering by inverse continuity. The long gap cannot leave its class. On a closed positive spacing band, $A,B$ stay away from zero and $\lambda$ is bounded. Square exclusion keeps $\lambda$ away from zero. Hence at the end the degree remains odd.

**Step 2.** On this last ray replace $s$ by $p=1-\epsilon=\alpha+\beta+\delta$. To see the degree preservation pick a small upper spacing $s_+$ as above. Choose $0<p_*<s_+$ and then $0<s_-<p_*$ small enough that every root in this order at $0<s\le s_-$ has $p<p_*$. This uses the uniform clustering and the choice of the long gap. On the upper face $p\ge s_+>p_*$. Add the reading $p-p_*$ and homotope it to $s-(s_-+s_+)/2$. The strict signs on the ends and ordinary slicing give the same odd degree up to orientation. All roots at $p=p_*$ are included, since $s\le p$ and $s=0$ would give $q=k=0$ and $A=B$, hence collapse.

**Step 3.** Apply the cyclic rotation $(Y,Z,W,X)\mapsto(Z,W,X,Y)$ once in the degree calculation. The new data are
$$
 (A',B',D',\delta')=(B,-A,-D,\epsilon).
$$
Thus on the entire slice $\delta'=1-p_*$ the ray $D'=\lambda A'$ has odd degree. The reindexing is a coordinate change here. There are no changes of labels inside any of the families below.

**Step 4.** Drop the primes. With $\delta$ fixed in $(0,1)$ impose
$$
 F=0,\qquad D=\lambda\big((t+1)A+(t-1)B\big),\quad \lambda>0.        \tag{1}
$$
At $t=1$ this is the starting ray of Step 3 with a positive rescaling. All finite $t$ have $a>b$. The table shows that the only possible collision would be $W=X$, which the prescribed gap excludes. Equivalently, $P>Q$ gives $|q|>|k|$ and rules out the other adjacent collisions.

For any closed gap band inside $(0,1)$ and bounded closed parameter interval there is a compact solution set free of boundary collisions. For precision, use coordinates $y$ modulo one and the remaining three gaps divided by $1-\delta$, in a fixed two-simplex. The diagonals are uniformly nonzero on $F=0$ by compactness and exclusion of full collapse. The length of the vector multiplying $\lambda$ is $|A|\sqrt{2(1+t^2)}$, so $\lambda$ is bounded. Its zero limit would either be a square or a collision with $D=0$, both excluded. This verifies the hypotheses for degree continuation from $(1-p_*,1)$ to **every** $(\delta,t)\in(0,1)\times\mathbb R$.

We have traded the short-order localization for a protected positive gap. The parameter length of the rest of the curve and the physical diagonal length may vary. In particular, this does not assert that the original two solutions in a particular small cell are joined.

## 3. What happens to both coordinates

For fixed $\delta$ and $-2\le t\le2$ one compact connected set of solutions covers that interval. More generally, one connected set covers each closed parameter rectangle in §2. Here is the compactness argument. The degree of any clopen piece of the compact solution set in each parameter fiber is locally constant by isolation, excision and homotopy invariance. If no component met every fiber, each component would be contained in a clopen neighborhood missing a fiber, by compact clopen separation. A finite disjoint refinement would make every summand of the total degree zero.

There is also a version allowing adaptive requests. In (1) substitute any continuous $t$ of the configuration with values in the chosen interval. Straight interpolation with a constant preserves degree by the same uniform bounds. For a gap band add $\delta-f$ to the readings on a slightly larger band for a continuous request $f$ into the original band, and interpolate both requests to constants. Slicing gives the nonzero initial degree. Restrict to the compact set of configurations answering some constant requests. Each variable request still has a witness there. A minimal compact subset retaining this property exists by the closed witness sets and compactness along decreasing chains. A separation into two closed parts would allow pasting a failing request on each by convex interpolation with a continuous cutoff. Thus this subset is connected. Neither argument needs a continuous selection of a single solution at each parameter.

In (1),
$$
 (P,Q)=\lambda |A|^2(t+1,t-1).
$$

| $t$ | $P$ | $Q$ |
|---|---|---|
| $-2$ | negative | negative |
| $-1$ | zero | negative |
| $0$ | positive | negative |
| $1$ | positive | zero |
| $2$ | positive | positive |

The two zero sets are disjoint compact sets on the protected family. More precisely $P-Q$ has a **strictly positive minimum** there. Both projected signs change while equal length, perpendicularity and uniform vertex separation hold. The strict comparison $|q|>|k|$ is the reason that this continuation by itself cannot give simultaneous zero. To reach a square one must leave the strict comparison or contradict its consequences.

## 4. The convex branch at the center of the sector

At $t=0$ we have $D=\lambda(A-B)$. Since $2k=(1-\lambda)(A-B)$, the value $\lambda=1$ is impossible. The degree on $\lambda>1$ vanishes separately. Replace the first reading of $F$ by $|B|^2-s^2|A|^2$ for $s\ge1$, retaining the angle reading and $D=\lambda(A-B)$. The diagonals stay perpendicular. Comparison of coefficients in the table excludes collisions for $\lambda>1$. The identity for $k$ excludes the face $\lambda=1$. An unbounded $\lambda$ forces $A,B\to0$. An unbounded $s$ forces $A\to0$ and hence $Y=W$ in the limit. With $\delta$ bounded in a closed subinterval of $(0,1)$, this gives $Y=Z=W$, so $2q=(1+\lambda)(A-B)$ forces $B=0$ as well. Full collapse is impossible. Thus the continuation reaches an empty terminal slice.

Consequently $0<\lambda<1$ has odd degree. With this order the opposite sides $YZ$ and $XW$ are parallel, the first strictly longer, and the distance between the lines is their mean length. This follows from
$$
 2q=(1+\lambda)(A-B),\quad 2k=(1-\lambda)(A-B),\quad
 (W+X-Y-Z)/2=(A+B)/2.
$$
The last vector is perpendicular to the bases and has length $|A-B|/2$. In particular the trapezoid is convex and has four distinct contacts.

The degree also gives a continuum of these trapezoids across any closed band of forward gaps. An especially useful application prescribes the change of polar angle along the boundary from $W$ to $X$ about any interior point. We will impose it on a larger family in §5.

## 5. Moving both predicted corners together

Use the fixed frame with $B=iA$ and put $U=X-W\ne0$. Write
$$
 \rho=1+i+\xi,\qquad Y=W+\rho U,\quad Z=X+i\rho U .
$$
The second equation follows from the first and $B=iA$. These are boundary conditions on both actual marks, with
$$
 D=(i-1)\xi U .
$$
Thus $\xi=0$ is exactly the common midpoint condition. The convex branch of §4 has $\xi=(1+i)\lambda/(1-\lambda)$.

**Degree transfer.** Replace the complex reading $D-\lambda(A-B)$ by $A+\rho U$. On the zero set of $F$ the two are related by multiplication by the nonzero complex number $(1-\lambda)(1-i)$ when $\rho=(1+i)/(1-\lambda)$. This replacement preserves local degree. Indeed after dividing by the factor, straight interpolation leaves the zeros unchanged on $F=0$, which is all that matters for the joint test. The division itself can be made continuously from the identity on any compact parameter interval in $0<\lambda<1$. The change of variable $\tau=2\lambda/(1-\lambda)$ preserves orientation.

Now set $\xi=\tau((1-s)+is)$ with $\tau>0$, $0\le s\le1$. The starting value $s=1/2$ is exactly the preceding test. The forbidden adjacent collision values of $\rho$ are $(1+i)/2,i,1$ from $Y=Z,Z=W,X=Y$, respectively. The last gap $\delta$ excludes $W=X$. None is met. The distance $|U|$ is uniformly positive on any closed gap band, hence $\tau$ is bounded above using $|A|=|\rho||U|$ at roots. The face $\tau=0$ is excluded by square exclusion. We therefore retain odd degree throughout the closed range of $s$. The same proof allows directions of $\xi$ in any compact subinterval of $(-\pi/2,\pi)$ by rotating the outgoing ray and normalizing its direction. Those three forbidden values lie on the omitted directions from $1+i$. The narrower first quadrant will be used for the sharp distance estimate.

**Choosing the polar angle.** Fix any interior point $O$. Choose a continuous real argument $\psi$ of $\gamma-O$ on the real parameter cover. Its change in one period is $2\pi\omega$, with $\omega=1$ or $-1$ by the Jordan winding theorem. On a pair of marks define
$$
 J_O=\omega(\psi(w+\delta)-\psi(w)).
$$
It is continuous on the full parameter cylinder and takes values $0$ and $2\pi$ on its end faces. In the frame with $B=iA$ we require the counterclockwise angle from $W-O$ to $X-O$ to be $5\pi/4$ modulo $2\pi$. Accordingly set $j=5\pi/4$ if $\omega=1$, and $j=3\pi/4$ if $\omega=-1$.

Add the reading $J_O-j$ on a closed band with one gap near zero and the other near one. Uniform continuity makes the reading strictly negative on the low face and strictly positive on the high face. Interpolation with $\delta$ minus a fixed interior level reduces the degree to the already odd fixed-gap degree. The component argument of §3 gives **one compact connected family** covering the whole range of $s$ with this same prescribed polar angle. At $s=1/2$ it includes a widening trapezoid. All four marks stay distinct. No star-shapedness or monotone polar angle was used.

## 6. Two distant points at a controlled angle

Translate $O$ to the origin. For each configuration rotate, without reflecting, so $X-W$ points left. The prescribed polar angle puts the origin strictly above the horizontal chord, with its foot inside the chord since the smaller angle is obtuse. Write
$$
 W=(u,-d),\quad X=(-v,-d),\quad u,v,d>0,\quad L=u+v.
$$
The dot product and determinant of $W,X$ both equal $-Ld$, so
$$
 uv=d^2+Ld,\qquad 2Ld=\sqrt2\,ab,\qquad L^2=a^2+b^2+\sqrt2\,ab,
 \quad a=|W|,\ b=|X|.
$$
Put $p=L\tau(1-s)$ and $q'=L\tau s$. These are nonnegative with positive sum. The actual remaining marks are
$$
 Y=(-v-p,-d-L-q'),\qquad Z=(u+q',-d-L-p).
$$
At $p=q'=0$ the predicted radii are $a+\sqrt2 b$ and $\sqrt2 a+b$, by squaring and using the identities above. Each actual radius is strictly larger because at least one coordinate magnitude strictly increases at each mark. This gives the stronger bounds
$$
 |Y|>a+\sqrt2 b,\qquad |Z|>\sqrt2 a+b.
$$
In the same frame direct expansion gives
$$
 Y\cdot Z=L(L+d)+(v+d)p+(u+d)q'>0,\qquad
 [Y,Z]-Y\cdot Z=L(p+q')+p^2+(q')^2>0.
$$
Here $[Y,Z]$ is the determinant. In particular the smaller angle between the two actual rays is strictly between $45^\circ$ and $90^\circ$. Both radii are strictly greater than $(1+\sqrt2)r$ since $a,b\ge r$. This proves the announced square criterion by contradiction.

## 7. A quantitative square theorem independent of §§1–6

This second proof gives a larger class and a size guarantee. It uses no conclusion from the preceding degree calculations.

**Theorem.** Let a closed continuous plane curve wind once around $O$, with either orientation, and let $r>0$ be its minimum distance to $O$. Write
$$
 E=\{P\in\Gamma:|P-O|>(1+\sqrt2)r\},\qquad
 \mathcal A=\{\angle POQ:P,Q\in E\}.
$$
Angles in $\mathcal A$ are the smaller unsigned angles. If $45^\circ$ is **not an interior point** of $\mathcal A$, there is a square on the curve of side at least $\sqrt2\,r$. The four vertices occur in cyclic order after orienting the curve positively. For a Jordan curve every interior $O$ satisfies the winding hypothesis. The angular condition is still required.

When $E$ is empty this gives the winding-one case of the classical annulus result, for comparison see [Matschke, On the Square Peg Problem and Its Relatives](https://arxiv.org/abs/1001.0186). The test above permits arbitrarily distant points. We make no priority claim.

### The four readings forced if a large square is absent

Take $O=0$ and positive winding. Let $R_V=|V|$ and let $\Delta_{UV}$ mean the signed change of a continuous **lifted** polar argument along the forward subarc, in degrees. For an ordered tuple put
$$
 L_Y=R_Y-R_W-\sqrt2 R_X,\qquad L_Z=R_Z-\sqrt2 R_W-R_X .
$$
If no square of side at least $\sqrt2 r$ exists, there is $c_0>0$ such that the set of readings
$$
 \left(\Delta_{WX},\Delta_{XY},\Delta_{ZW},L_Y-L_Z\right)
 \quad\text{with}\quad L_Y,L_Z\ge c_0
$$
contains a full open neighborhood of $(225^\circ,45^\circ,45^\circ,0)$ in four real dimensions. In particular both $Y,Z$ are in $E$. As the increments add to $360^\circ$, the angle $\Delta_{YZ}=360^\circ-\Delta_{WX}-\Delta_{XY}-\Delta_{ZW}$ then covers a neighborhood of $45^\circ$. This will prove the theorem. The strict margin is important for the open definition of $E$.

### The angular cut and the parity calculation

Take the compact space of four cyclic parameters, a circle times a closed three-simplex of gaps. Its interior has a free action of the four cyclic rotations $R$. Write
$$
 S=(B-iA,D).
$$
The action on the two complex readings is $(s_1,s_2)\mapsto(-i s_1,-s_2)$. Away from full collapse a zero is exactly a positively oriented square in the given order.

For an angle $c$ near $225^\circ$ restrict to configurations where **all four** forward polar increments are at most $c$. They have sum $360^\circ$, even if there are folds. At least one increment belongs to $[90^\circ,c]$. Take $c<270^\circ$. The two radii at that side have nonpositive dot product. If both have length at least $r$, this side has length at least $\sqrt2 r$. In particular full collapse is impossible. For an ordinary zero at any parameter collision the square equations force full collapse, so no such boundary zero is present.

Deform the curve in three stages, keeping its distance from zero at least $r$.

1. Shrink each radius $a$ linearly to $r$ by $a_t=(1-t)a+tr$, $0\le t\le1$, preserving all polar arguments.
2. On the circle of radius $r$, interpolate the real angle lift to a constant-speed lift increasing by $360^\circ$ per period. The interpolation descends to the parameter circle.
3. Deform the round circle to a counterclockwise axis-aligned ellipse with unequal semiaxes $r$ and $1.1r$ by horizontal stretch.

We recall the parity principle being used. When a continuous equivariant test has compact zeros in the free interior, away from the moving angular faces, the number of cyclic orbits of transverse zeros modulo two is unchanged between transverse end tests. The test descends to a section of the rank-four real bundle on the free quotient associated with the indicated linear action. Isolate its compact zeros inside the strict inequalities, approximate there by a section transverse to zero relative to the end slices, and count boundary points of the compact zero one-manifold modulo two. One may first give the homotopy constant collars at its ends. The inequalities only specify an open neighborhood, so their boundaries need no differentiability. Isolation and compactness keep approximating zeros away from the excluded set.

The initial test has no zero within the cut by the no-large-square hypothesis. At the final ellipse exactly one transverse orbit of squares lies inside it. To check this, write the ellipse as $M(z)=1$ for the diagonal positive quadratic form with distinct diagonal entries. A square has vertices $m\pm v,m\pm iv$. Subtracting opposite equations forces $m=0$, with invertible derivative in $m$ since the two vectors are independent. The two remaining equations $M(v)=M(iv)=1$ give $v_1^2=v_2^2>0$, with invertible derivative in $v$ by the distinct entries. This proves transversality since the kernel of the linear square equations is exactly this four-real-dimensional parametrization. All four polar increments are $90^\circ$. Thus any deformation leaving the two end tests unaltered must have a boundary zero if no interior parameter collision occurs.

### Locating and perturbing the boundary zeros

First take the unmodified test and $c=225^\circ$. At a root on the $WX$ face rotate the frame so $W=a>0$ and $X=-b(1+i)/\sqrt2$ with $b>0$. The square equations uniquely give
$$
 Y=-i(a+\sqrt2 b),\qquad Z=(1-i)(\sqrt2 a+b)/\sqrt2 .
$$
The three remaining increments are each $45^\circ$ modulo $360^\circ$. Since each is at most $225^\circ$ and their sum is $135^\circ$, all equal $45^\circ$ exactly. Thus at most one angular face is active. Both predicted radii are at least $(1+\sqrt2)r$, so these boundary roots can occur only in the first stage. They cannot occur at $t=0$ by hypothesis. The same holds after cyclic rotation.

The four sets of boundary roots in the compact parameter–time domain are consequently compact and disjoint. They are nonempty by the parity principle and symmetry. Choose disjoint cyclically related open neighborhoods of them, with closures in the interior of the first stage, with parameters distinct and all other angular faces strictly inactive. In particular for some $\eta>0$ we have $\eta\le t\le 1-\eta$ throughout those closures. Choose continuous cutoffs equal to one on smaller open neighborhoods of the root sets and supported in the larger ones. These cutoffs act only on the test, leaving the curve unchanged.

Now prescribe arbitrary $(c,d,e,j)$ sufficiently close to $(225^\circ,45^\circ,45^\circ,0)$. The cut is imposed at $c$ for all four increments. We describe the perturbation in the neighborhood of the $WX$ face, with the three copies defined by equivariance. Write $\operatorname{rot}_\theta$ for rotation through $\theta$ degrees, and let $W_t,X_t$ be the current marks during radial shrinking. Define desired points
$$
 Y_*=\big(|W_t|+\sqrt2|X_t|+(1-t)j\big)
       \operatorname{rot}_{d}(X_t/|X_t|),\qquad
 Z_*=\big(\sqrt2|W_t|+|X_t|\big)
       \operatorname{rot}_{-e}(W_t/|W_t|).
$$
Both factors are positive for small $|j|$. From the current test subtract the cutoff times
$$
 S(Y_*,Z_*,W_t,X_t).
$$
Here the order of the arguments of $S$ is $Y,Z,W,X$. At the central data this correction is zero on the entire designated $225^\circ$ face inside that neighborhood, by the displayed square formulas. Off that face no assertion of smallness is needed. The correction is supported away from the parameter boundary and the two ends of the homotopy.

For all sufficiently close data, **every** angular boundary zero of the modified test lies where the corresponding cutoff equals one and in the indicated angle chart. Otherwise a sequence of such boundary zeros with data tending to the central data would have a limiting boundary zero. A point in the closure of a modified neighborhood can lie on only its designated face, where the limiting correction is zero. Outside these neighborhoods the limiting test is unmodified. The limit would therefore be an original boundary root, strictly inside a smaller neighborhood, a contradiction. We take the neighborhoods sufficiently small that the remaining increments are within $20^\circ$ of $45^\circ$ there.

Parity forces a boundary zero for each prescribed quadruple of data. Rotate the labels of this proof witness to the $WX$ face. The cutoff equals one, so $Y_t=Y_*, Z_t=Z_*$. Indeed the difference test for changes $u,v$ in $Y,Z$ is $(iu-v,v-u)$, with trivial kernel. The angle chart removes the ambiguity modulo $360^\circ$. The original increments are exactly $c,d,e$ in the prescribed positions, since stage one preserves arguments.

Returning to the **original** radii gives
$$
 L_Z=\frac{\sqrt2\,tr}{1-t},\qquad
 L_Y=\frac{\sqrt2\,tr}{1-t}+j .
$$
As $t\ge\eta$ both are at least $c_0=\sqrt2\,\eta r/2$ after reducing the neighborhood of the data. This proves the open-neighborhood assertion and hence the quantitative theorem. All square conclusions refer to the original curve. The auxiliary deformation need not be an embedding.

### Consequences and the remaining obstruction

- It is enough for the far set to miss pairs at **exactly** $45^\circ$. Even if it contains such a pair, a missing sequence of angular distances converging to $45^\circ$ suffices.
- One closed cone of width $45^\circ$ and its opposite work because angles within a cone are at most $45^\circ$ and those across cones are at least $135^\circ$. This allows unbounded excursion lengths across examples.
- A stronger test uses the four readings directly. If the distinguished value is not interior to the readings of cyclic tuples satisfying $L_Y,L_Z>0$, the same side bound follows. Mere specification of the two angular directions ignores the imposed radial surplus.
- For the unrestricted problem it remains possible that these four-dimensional neighborhoods occur about every interior point. The parity proof does not eliminate such curves. The fixed-gap argument in §3 gives two separate zeros even in this case, with a strict positive separation of the two readings on that chosen family.

## 8. Verification boundary

[GapSector](../SquarePeg/GapSector.lean) contains 26 declarations covered by the [audit](../scripts/lean/ContactChecks.lean). They include the two signs on one connected set given adaptive readings, the collision and projection algebra, the outward displacement and far-pair estimates, the angular boundary square, recovery of the prescribed corners, the radial surplus equations and two elementary implications for the flux comparison. The existence of adaptive witnesses, the cyclic degree arguments, the mod-two boundary perturbation and the alternating-arm geometry are paper proofs. The complete conjecture is open.

The work combined the topology and degree roles for the gap change, an independent connector and lift analysis, and an area comparison for alternating arms. A separate review checked the gap transfer and radial inequalities. The area comparison underwent an independent check of the graph switches. The moving-cut argument and its four-variable perturbation received separate adversarial checks. They are paper derivations. The ten planned roles were consolidated into these work and review passes.
