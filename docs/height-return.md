# A fourth contact crosses unit height on the spiral

December 29, 2026 · Square Peg research

**Result.** For the prescribed 216° spiral, if its incoming logarithmic arm continues to a supporting point, one compact connected family of actual inscribed right trapezoids covers every height ratio in
$$
 [0.95,1.01].
$$
It starts with a short contact of one of the 19 strictly nested triples. In particular it contains a square of positive side. This includes the [previous example with an indentation](nested-examples.md), which admits a single exterior return with the correct ordering. The joining arc outside the specified arms may be an arbitrary Jordan arc completing the curve.

The same proof covers a class of varying spirals below. For a general completion we get a precise alternative involving an inversion in chord angles or an exceptionally large angular or radial excursion. There is no proof here for every completion or for the unrestricted square peg problem.

**Concrete crossing.** In §8 the fixed middle trapezoid on the notched cap passes through one between 2.614 and 2.616 degrees, with side between 28.19 and 28.21. All three trapezoids persist with strict nesting there.

**Meaning of continuation.** The family is connected in configuration space. We keep one actual trapezoid marked among three triangles at a common vertex. The triple may be weakly nested during the height crossing. A mark can change index only where the two indexed triangles and the marked fourth point agree. The four vertices of the marked trapezoid always stay distinct. Strict nesting is essential in the contradiction that forces the crossing. We do not assert that a preassigned index travels along a path with all three inequalities strict.

## 1. Setup and statement

We use the [nested transport calculation](nested-transport.md), especially its local enumeration and collapse analysis. Here are the conventions. A positive Jordan parametrization of period one has pivot $P=0$ and, in a positively rescaled local parameter, the prescribed two arms
$$
 \gamma(t)=|t|\exp(i\delta\,\mathbf1_{t<0}-ik\log |t|),
 \qquad \delta=216^\circ,\qquad k=2\pi/\log 2.
$$
Use the model through radius one and allow an arbitrary simple completion. Angles are in degrees unless radians are specified. On the punctured curve take the continuous physical argument $\theta$ for which
$$
 T(Z)=\theta_Z+360\log_2 |Z|
$$
starts at zero. It ends at 216 on the incoming germ. Indeed radial untwisting makes the germs rays and preserves orientation. Truncate at a small circle and close clockwise along the interior sector from 216 to zero. This closed boundary has winding zero at the pivot, fixing the lift.

Take distinct supporting contacts $E,F$ on the two sides of the pivot with $e<0<f$ and $f-e<1$. Write $W=\Gamma[E,P]$. The spiral turns put $P$ strictly inside the convex hull. The claims just require a choice for which the stated incoming hypothesis holds. The two points may be on different supporting lines. Only the individual support property is used.

The three triangles satisfy
$$
 C-A_j=i(B_j-A_j),\quad Q_j=B_j+C-A_j,\quad
 D_j=B_j+u_j(C-A_j),\quad u_j>0.
$$
Lowercase letters denote curve parameters. For a fixed sufficiently small $\epsilon>0$ allow
$$
 e<a_1\le a_2\le a_3<b_3\le b_2\le b_1<f,\quad
 b_3\le0\le b_1,\quad b_1<c<a_1+1,\quad c\ge\epsilon.
$$
The three arcs $B_j\to C,C\to A_j,A_j\to B_j$ closed with their return chords must have winding vector $n=(-1,1,0)$ about $A_j,B_j,C$ respectively. For the marked index require $D_j\in\Gamma(C,A_j)$. The actual curve order is $A_j,B_j,C,D_j$ and the polygon order is $A_j,B_j,D_j,C$. We seek an inscribed square in the sense of four distinct boundary points forming a square.

Here is a sufficient condition on $W$ for the full height interval. Write $r_Z=|Z|$. On $W$ before the pivot suppose $\theta$ is strictly increasing and $r$ nonincreasing, with
$$
 0\le \log(r_U/r_V)\le(\theta_V-\theta_U)\pi/180
 \quad(U\text{ before }V). \tag{1}
$$
In addition require **one** of the following.

* For any three points $X,A,B$ on this arm with $\theta_X=\theta_A-45$ and $\theta_B=\theta_A+405$,
  $r_X+r_B\ge\sqrt2\,r_A$.
* The oscillation of $T$ on this arm is at most
  $h_*=360\log_2((2^{1/8}+2^{-9/8})/\sqrt2)$, between 47.28 and 47.29 degrees.

For instance, (1) with its right side multiplied by $\log(1+\sqrt2)/(9\pi/4)$ suffices on its own. Then $r_B/r_A\ge\sqrt2-1$ at a 405° advance and $r_X\ge r_A$. The exact logarithmic spiral also satisfies (1) and has zero oscillation. No variation bound is placed on the outgoing continuation.

A second conclusion, proved in §§6–7, only requires (1) and oscillation strictly below $360\log_2(2^{-5/8}+2^{-3/4})$ (between 112.98 and 113 degrees). It gives a positive square, allowing a fourth contact on a different arc of the same triangle.

## 2. A separated space even before choosing the signs

Let $\mathcal X$ consist of all these weak triples, initially ignoring the $D$ marks, the side of $Q$ and all winding numbers about $Q$. This enlarged space is compact.

Indeed, a collision in one triangle forces all three of its marks together by the triangle identity. The cut has length less than one. As in §4 of the preceding proof, either $c-b_j\to0$, forcing all six ordered parameters to zero and $c\to0$, or $c-b_j\to1$, forcing them all to zero and $c\to1$. The first violates the cutoff. In the second case the short order near the pivot is $C,A_3,B_3$. The model enumeration at this end has only two rows with the stated $n$, and in **both** $b_3>0$, impossible. The same argument rules out $c=1$ itself, since $c\le a_1+1$ and $a_1\le0$ force $A_1=P=C$. A contact with either support endpoint is impossible because the respective observer would have nonzero winding about it from a loop in one closed half-plane. The discrete labels are closed away from collisions.

Now form $\mathcal Y$ of triples in $\mathcal X$ with **one marked triangle and its actual fourth point**. Store the triangle's two parameters $(a,b)$, in place of an index, and the parameter $t\in[0,1]$ along its positive arc $C\to A$, scaled affinely. Impose
$$
 Z(t)=\frac{\gamma(c+t(a+1-c))-B}{C-A},\qquad
 \Im Z(t)=0,\qquad u=\Re Z(t)>0.
$$
This representation identifies the tags precisely when they select identical geometry over the same base triple. The denominator is bounded away from zero. The arc misses $B$, so a zero of the imaginary part cannot have $u=0$. The endpoints have normalized coordinates $1+i,i$. Consequently $\mathcal Y$ is compact. The four points are distinct since $D$ is in the open arc and $B$ is off that arc. In particular the minimum of all six pairwise distances over this whole space is positive for fixed $\epsilon$ and curve.

### The initial contacts

At $c=\epsilon$, the ordering and injectivity localize all marks of each triangle to the model. Apply the direct similarity making the outgoing mark $C=1$. The [integer checks](../tests/test_height_return.py) build on the full list in [the nested test](../tests/test_nested_transport.py). They give the following counts.

| Quantity | Result |
|---|---:|
| Triangles with the winding label on the local outgoing slice | 26 |
| Weak triples straddling the pivot | 405 |
| Different triangle rows in those triples | 21 |
| Exterior rows among those 21 | 2 |
| Strict triples with both exterior endpoints | 19 |
| Sum of the products of crossing signs for those 19 | $-1$ |

Here exterior and interior are the signs of the predicted $Q$ on this slice. Both exterior rows have local exponent $+1$. They are the same two endpoints of every one of the 19 triples. The middle exponent sum is $-1$.

On **all** 21 rows the following sharper facts hold.

* Every short contact has $u<0.95$ and occurs on an exterior row.
* Every long contact has $u>1.01$. No contact has $u=1$.
* Each exterior row has short-contact degree one. This last assertion follows from the earlier ray-count formula $n_B-w_B$ on $C\to A$, since $w_B=0$ there. Equivalently, subtract the winding counts for the rays beyond zero and beyond one in normalized coordinates. The return chord misses the real line.

For the numerical exclusions the segment $0\le u\le1.01$ stays strictly inside the unit disk, by checking both endpoints and convexity. The remaining join lies farther away at sufficiently small $\epsilon$. The only possible hits on $C\to A$ are on the incoming arm at radii in $[|A|,1]$. On every subinterval of this range the test encloses the cross product with $C-A$ and the projection giving $u$. It subdivides until a strict exclusion holds. The 203 accepted intervals cover those 21 ranges. The proof also uses the earlier analytic tail exclusions and winding evaluation, as detailed in the [spiral cancellation note](spiral-cancellation.md).

## 3. Separating marked contacts forces a strictly nested exit

Let $\mathcal P$ consist of the initial short contacts over the 19 triples and $\mathcal L$ of **all** initial long contacts. These are closed in $\mathcal Y$ by the certified gap. If a connected component meets both, its continuous height covers the claimed interval.

Suppose no such component exists. In a compact metric space, components equal intersections of clopen neighborhoods. Compactness on both sides now gives a clopen subset $U\subseteq\mathcal Y$ containing $\mathcal P$ and avoiding $\mathcal L$. For each triple $x$ compute three integers
$$
 d_j(x)=\deg_t(\Im Z_j,\,\text{positive ray zeros tagged in }U,\,0)
$$
with the upward crossing positive. This means degree on an isolating open neighborhood of the indicated zeros. Each $d_j$ is locally constant. To see this, pull the selection back by the continuous tag map for index $j$. Selected and unselected roots in the compact ray space are disjoint compact sets. Around any fixed triple choose finitely many intervals isolating the selected roots with zero-free endpoints. Shrink them within $\Re Z_j>0$. By compactness they still isolate exactly the selected roots for nearby triples. The signs at their endpoints compute the same degree. In particular, arbitrary tangencies cause no difficulty.

At a coincidence of adjacent triangles their tag maps and equations coincide. Their two degrees must therefore agree. It follows that the clopen part
$$
 \mathcal F=\{x\in\mathcal X:(d_1,d_2,d_3)=(1,0,1)\}
$$
has **strict** nesting. It has precisely the 19 starting triples. In one direction all their endpoint shorts are selected and there are no middle shorts. In the other direction nonzero endpoint degrees require actual initial shorts since all initial longs are excluded. The two exterior rows are therefore forced, and strict nesting puts the middle row among the 19.

The three-variable degree on the starting slice of $\mathcal F$ is $-1$. A compact connected part of $\mathcal F$ must join the initial slice to $B_1=P$ or $B_3=P$. For otherwise there would be a clopen part of $\mathcal F$ containing that slice and avoiding both exits. It is compact and relatively open among the zeros of the three equations
$$
 G_j(c,b_j)=\rho\big((B_j+C+i(C-B_j))/2\big)=0
$$
on the slab, where signed distance $\rho$ is positive inside. Indeed the inverse parametrization recovers each $a_j$ continuously near this part, the parameter inequalities are strict, and the labels persist. Excision and homotopy invariance give the same degree at the two ends of the slab, contradicting the empty upper slice. Equivalently, isolate the compact part slice by slice and use locally constant degree. At each initial zero the equations separate in the three $b$ variables, giving the product of the three crossing signs.

This argument makes no global square-exclusion assumption. In particular, the sign of an unmarked prediction may change without invalidating the selected degrees. The rest of the proof rules out these **connected** exits using only the strict order and the geometry.

## 4. The outer exit reverses a lifted chord order

Lift the argument of $\gamma(y)-\gamma(x)$ continuously on $e<x<y<f$, writing $\chi(x,y)$ for the lift. This open triangle is simply connected. Normalize on the small model by
$$
 \chi(x,y)=
 \begin{cases}
 \theta_x-180+\operatorname{Arg}(1-\gamma(y)/\gamma(x)) & |x|>|y|,\\
 \theta_y+\operatorname{Arg}(1-\gamma(x)/\gamma(y)) & |y|>|x|.
 \end{cases}
$$
Here the two radii are in model coordinates, and the arguments on the right are principal. At equal radii the two seeds are 36 degrees apart and the chord angle is their bisector, so the choices agree. Along $x<0=y$ the identity $\chi(x,0)=\theta_x-180$ persists by continuity. For any two incoming points on a radially nonincreasing $W$, the first formula persists with physical radii in place of model parameters, by moving the second mark from the pivot back to its position. The real part in the principal argument is strictly positive even at equal radii by injectivity.

For a strictly nested pair $i<j$, subtraction of the two triangle equations gives
$$
 B_i-B_j=-(1+i)(A_j-A_i).
$$
Thus $\chi(b_j,b_i)-\chi(a_i,a_j)$ is 225 modulo 360 and is constant as a **real number** on each connected transport. For each of the 57 comparisons at the 19 starts, the difference of the seeds is between 138 and 188 degrees. Each argument correction has magnitude less than 90 degrees. The only possible real value is therefore
$$
 \chi(b_j,b_i)-\chi(a_i,a_j)=225. \tag{2}
$$

At $B_1=P$ divide by $A_1$, and measure physical angles from $\theta_{A_1}$. For $j=2,3$ put $X_j=A_j/A_1$, $Y_j=B_j/A_1$. Both are on the later part of $W$, and
$$
 Y_j=(1+i)(X_j-1),\qquad
 \theta_{Y_j}=225+\phi_j,\quad \phi_j=\operatorname{Arg}(1-X_j).
$$
The lifted equality follows from (2). Let $s_j=|X_j|\le1$. Since $|Y_j|\le s_j$, the disk bound $|1-X_j|\le1/\sqrt2$ puts the principal angle of $X_j$ within 45 degrees of zero. The lifted angle lies strictly between zero and $\theta_{Y_j}<315$, hence is in $(0,45]$. We have
$$
 0<\theta_{X_2}<\theta_{X_3}\le45,\qquad \phi_2>\phi_3.
$$
The second inequality uses $B_3$ **before** $B_2$. In particular $|Y_3|\ge|Y_2|$. A shortcut reversing that radius inequality would be invalid.

Use radians for the rest of this section. Write $\alpha_j=\arg X_j$ and express $\phi_j$ in radians too. Condition (1) applied from $B_3$ to $B_2$ gives
$$
 \log|1-X_3|-\log|1-X_2|\le\phi_2-\phi_3. \tag{3}
$$
Interpolate the two $X$ marks by $X=s(\alpha)e^{i\alpha}$ with $\log s$ linear between the endpoints. This auxiliary interpolation need not lie on the curve. By (1), $m=-(\log s)'\in[0,1]$ and $s\ge e^{-\alpha}$ throughout. Differentiating gives
$$
 \frac{d}{d\alpha}\big(\log|1-X|+\operatorname{Arg}(1-X)\big)
 =\frac{s}{|1-X|^2}
 \left((1+m)\sin\alpha+(1-m)(s-\cos\alpha)\right)>0.
$$
Indeed $e^\alpha(\cos\alpha-\sin\alpha)$ decreases strictly from one on this interval, so $s>\cos\alpha-\sin\alpha$. Integrating contradicts (3). No derivative of the joining arc was used.

Thus an unrestricted outer exit must violate at least one of the order or logarithmic radius inequalities used here. In particular, this excludes the earlier isolated notched example as a destination of strict transport from the 19 starts.

## 5. The inner exit must pass an extra 405° turn

Write $A=A_3$, $B=B_3$ and put
$$
 p=\theta_B-\theta_A,\quad t=r_B/r_A,\quad
 Z=\sqrt2-t e^{i(p-45)},\qquad C/A=e^{-i45}Z.
$$
The initial inner row gives $127<p<128$ by the same integer check. At $B=P$ the value of $p$ tends to positive infinity by the exact terminal germ and separation of $A$ from $P$. The function $\min(p,406)$ extends continuously over this exit. Hence a connected transport must attain $p=405$.

We need one comparison on the incoming arc. For every punctured-curve mark $C$ there exists $X$ on $W$ such that
$$
 \theta_X=\theta_C+360,\qquad r_X<r_C. \tag{4}
$$
Extend $W$ radially from $E$ to infinity. This misses the rest of the curve by the supporting line and strict interior position of the pivot in the convex hull. In the covering coordinates $(\log_2 r,T)$ lift this extended arm and translate it by $-360$ in the second coordinate. It is a proper simple line. The punctured curve's lift misses it by simplicity and the support condition. With $m_0=\min_W T$, using the terminal limit, the line lies in $T\ge m_0-360$. At sufficiently negative first coordinates it consists of the single branch $T=-144$. The initial outgoing lift at zero and the half-plane $T<m_0-360$ are on opposite sides, since a vertical segment there crosses the straight part exactly once. Jordan separation for a proper simple line now puts the whole lifted curve on the outgoing side. Follow the fixed physical angle of $C$ radially inward. The second coordinate eventually enters the lower half-plane and the path must cross the translated line. This proves (4), using $E$ if the crossing is on the extension.

On a radially nonincreasing arm $t\le1$, so $\Re Z>0$. Throughout the connected transport,
$$
 \theta_C=\theta_A-405+\operatorname{Arg} Z .
$$
Indeed at the normalized start $\theta_C=0$ and $216<\theta_A<576$ from $1/2<|A|<1$. With the argument correction in $(-90,90)$ this fixes the multiple of 360. The identity then persists, including at the exit where $Z\to\sqrt2$.

At $p=405$ the number $Z$ is positive real. From (4) we obtain
$$
 \theta_X=\theta_A-45,\qquad
 r_X+r_B<\sqrt2\,r_A. \tag{5}
$$
This contradicts the first radius test in §1. If $h=T(A)-m_0$, the two ratios on the left divided by $r_A$ are at least $2^{(45-h)/360}$ and $2^{(-405-h)/360}$. Thus (5) requires $h>h_*$. This also proves the second test. Together with §4, this excludes both destinations forced by §3, proving connected height transfer.

For an arbitrary $W$ the same obstruction (5) holds unless at some pair along the transport $p=45$ modulo 360 and $r_B>\sqrt2 r_A$. Indeed only such a pair can put $Z$ on the negative real axis. Zero is impossible since $C\ne P$. This dichotomy does not require monotonicity.

### Size at the square

At $u=1$ we have $D=B+C-A$ and $C-A=i(B-A)$. The four vertices are exactly a square of side $|B-A|$. The uniform lower bound from §2 applies to every member of the crossing family. It depends on the curve and the fixed small slice. No limit as $\epsilon$ tends to zero is taken.

## 6. A larger range if a square on another arc is allowed

There is a stronger inner-exit test using the winding $w_C$ of $A\to B$ closed by its chord about the predicted $Q$. It starts at zero on the inner row. If $Q$ meets this arc during the connected motion, it is already a fourth boundary contact for that same triangle. The chord cannot meet $Q$. Otherwise $w_C=0$ throughout.

Put
$$
 g=2^{-5/8}+2^{-3/4},\qquad H=360\log_2 g,\qquad 112.98<H<113 .
$$
It suffices here that at **every** member of the strict transport having $360\le p\le405$, the oscillation of $T$ on the subarc $A\to B$ is less than $H$. This inner-exit argument by itself needs no monotone radius, comparison ray or support at the ends of that subarc.

Work on that closed band, with $m$ the minimum of $T$ on $A\to B$ and $h=T(A)-m$. These are continuous functions of the triple, by taking extrema over a fixed affinely parametrized interval. In coordinates divided by $A$ we have
$$
 \beta=t e^{ip},\qquad q=Q/A=-i+(1+i)\beta,\qquad
 t=2^{(T(B)-T(A)-p)/360}<2^{(H-360)/360}<1/\sqrt2 .
$$
Thus $\Re q\ge0$ and $\Im q<0$. Define
$$
 L=h+360+\operatorname{Arg}q+360\log_2|q|.
$$
At $p=360$, $q=t+i(t-1)$ has modulus at least $1/\sqrt2$ and $L>0$. At $p=405$,
$$
 q=-i(1-\sqrt2 t),\qquad
 |q|\le1-2^{(-h-225)/360}<2^{(-h-270)/360},
$$
where the last step is $2^{h/360}<g$. Hence $L<0$ there.

Some member of the band has $-1<L<0$. To see this without a path assumption, pick $0<\eta<1$ small enough that $L<-\eta$ on the compact 405 level. If the level $L=-\eta$ is missing in the band, the two closed sets
$$
 \{p\le360\}\cup\{\text{in band}, L\ge-\eta\},\qquad
 \{p\ge405\}\cup\{\text{in band}, L\le-\eta\}
$$
disconnect the transport. Use the capped angle of §5 at the pivot.

For the selected member, the lift of $A\to B$ in coordinates $(v,s)=(\theta-\theta_A,T-m)$ lies in $0\le s<H$. Every lift of $q$ has second coordinate $L+360n$ for some integer $n$, so all miss this strip. Straighten the lifted arc to its endpoint segment inside the strip. Project via $2^{(s-h-v)/360}e^{iv}$ and keep the return chord fixed. This is a homotopy avoiding both zero and $q$.

The straightened arc increases in angle from zero to $p\in[360,405]$. It meets the ray of $q$ just once, at $\operatorname{Arg}q+360$, where its radius is strictly greater than $|q|$ because $L<0$. The chord is in the closed first quadrant away from zero. The loop therefore misses the segment from zero to $q$ and winds once about zero. Its winding about $q$ is one, contradicting $w_C=0$.

This gives a sharper alternative for the original geometry. Under (1) and the larger oscillation bound, either the marked contact crosses height one on $C\to A$ or the inner triangle attains $Q$ on $A\to B$ on a connected transport of strictly nested triples. The latter case does not identify that hit with a previously chosen fourth point on the other arc. It admits its own connected crossing, as shown next.

## 7. Keeping the index and the other two fourth points

Here are two refinements of the conclusion. They separate what can happen at an index coincidence from what actually happens to the four boundary points.

**A crossing on a strict family or a unit contact at equality.** In the first alternative of §6 take the compact connected marked family covering $[0.95,1.01]$. If it contains a unit contact at a weak triple with an equality, the square is obtained there. If the marked triangle is one of the two equal triangles, both can use that same unit contact. In all other cases where there is no equality at unit height, compactness gives a narrow closed band $[1-\delta,1+\delta]$ around one containing only strict triples of this family. Some compact connected subset of the band meets both faces. Indeed, a clopen separator between the faces inside the band would separate the entire family by attaching the portions below and above to the corresponding pieces. In this band the marked index is unique and locally constant. Thus **one fixed index** carries the crossing on a strictly nested connected family.

**The second alternative also has an actual height crossing.** In the proof of §6, if the initial and later windings are measured at the two specified triples they equal zero and one. These measurements are valid even if $Q$ meets the arc at other triples. At the later member the strip proof itself shows $Q$ is off the arc. Take a closed band $[1-\delta,1+\delta]$, $0<\delta<1$, so narrow that at both of these endpoint triples the entire band misses the normalized loop formed by $A_3\to B_3$ and its return chord. Use the same normalization by $B_3,C-A_3$ as in §2.

Over the strict connected base supplied by §3 consider the compact space of all zeros of the imaginary part on the normalized loop, with real coordinate $u$. The loop starts and ends at $i$. If no connected subset of the band joins its faces, the separator argument gives a clopen selection of zeros including all $u\ge1+\delta$ and excluding all $u\le1-\delta$. The degree of the selected zeros is constant over the base by the isolator argument of §3. At both specified triples this degree counts exactly the ray beyond one. It must equal $w_C$ there, contradicting the two different values. The band therefore carries an actual connected crossing. The return chord is vertical at real coordinate zero, so all selected points in the band are genuine fourth marks on the open arc $A_3\to B_3$. This crossing has fixed index 3, strict nesting and positive separation. Its band width may depend on the curve.

**Other two fourth points.** On either fixed-index connected crossing the remaining two trapezoids can also be retained as actual four-point configurations. Use their full positive rays on $C\to A_j$, each of degree $n_B=1$. The joint degree in the two independent arc parameters is one. The compact space of these additional contacts has a connected component projecting onto the entire crossing. To justify this last fact, any clopen piece has locally constant fibre degree, hence a constant integer on the connected base. For any finite clopen partition some piece has nonzero degree by additivity, and therefore projects onto the whole base. The unions of these nonzero pieces over each partition have the finite intersection property by taking common refinements. A point in all these unions has every clopen neighborhood projecting onto the base. Intersect those neighborhoods inside each compact fibre. This proves that the component of the point projects onto the whole base. The other two heights are free to vary in this lift.

## 8. The middle trapezoid crosses on the notched cap

On the [earlier notched completion](nested-examples.md) there is also a direct proof with **fixed middle index, strict nesting throughout, all three fourth marks moving continuously and a numerical lower bound on side**. Measure lengths in the original units, where the outer radius is 64.

Move $C$ along the first four degrees of the circular cap. The [integer certificate](../tests/test_cap_height.py) proves
$$
 u_2(0)>1.015,\qquad u_2(4^\circ)<0.992 .
$$
More precisely there is a square with
$$
 2.614^\circ<\arg C<2.616^\circ,\qquad
 28.19<|A_2-B_2|<28.21.
$$
The side is greater than 44 percent of the outer radius. No step of this calculation uses a shrinking sequence.

### Reproducing the certificate

Divide lengths by 64. This leaves both model phases unchanged modulo a turn since 64 is a power of two. Let $c$ now denote the cap angle in degrees, $C=e^{ic}$, $B=r\exp(i\delta_j-ik\log r)$, with the logarithmic term in radians as in the model. Use $\delta_1=0$ and $\delta_2=\delta_3=216^\circ$. Put
$$
 A=(B+C+i(C-B))/2,\qquad V=C-A,\qquad D=B+uV.
$$
Use the incoming-arm residual $f(Z)=\operatorname{Arg}Z+360\log_2|Z|+144$, in degrees on the right half-plane. On the following fixed windows solve $f(A)=0$ first, then $f(D)=0$.

| Index | Radius of $B$ | Height ratio $u$ |
|---|---:|---:|
| 1 | 0.505 to 0.511 | 0.775 to 0.845 |
| 2 | 0.381 to 0.386 | 0.970 to 1.040 |
| 3 | 0.506 to 0.514 | 0.920 to 0.970 |

The checks cover 256 closed angle intervals. For each index and interval, they certify opposite signs at the two radius faces and a strictly signed derivative throughout the window. The sign of the derivative in $\log r$ is the sign of
$$
 \Im((1-i)B\overline A),
$$
since $dA/d\log r=(1-i)(1-ik)B/2$. After enclosing this unique root uniformly over the whole interval, the same checks in the height window use the sign of
$$
 \Im(V\overline D)+k\Re(V\overline D).
$$
Indeed $dD/du=V$. All omitted multipliers in these sign tests are positive. In both windows the computed real parts are positive, giving continuous argument branches. Endpoint sign tests and strict monotonicity give unique roots for every $c$. Since these roots solve continuous equations in fixed compact windows, they vary continuously. Uniqueness identifies the branches on adjoining intervals. All subdivisions are outward integer enclosures.

The radius tests put every $A,B,D$ on a prescribed exact arm segment beyond radius four and strictly inside the cap. The $A$ radii strictly decrease with index. The two incoming $B$ radii are ordered, $B_1$ is outgoing, and $|B_3|<|A_3|$. Every $D_j$ has radius greater than its corresponding $|A_j|$ on the incoming spiral. Thus all three marks $D_j$ are on their required $C\to A_j$ arcs. This verifies the strict triple inequalities, even though the earlier part of the outgoing arm and the later cap contain the indentations. The cap construction is an independent continuation, with no assertion that a specified starting triple at the tiny slice moves along a path to this particular cap triple.

The test further bounds the signs of $u_2-1$ at 2.614 and 2.616 degrees and encloses $64|V|$ throughout that smaller angle interval. The intermediate value theorem gives the displayed square. The diagram uses numerical approximations to these branches.

### A consequence for arbitrary completions of the local germ

The middle branch uses only **one** spiral arm besides $C$. Fix a crossing phase $c_*$ in the certified interval. At that phase the largest of the other three radii is $|D_2|$, strictly between 0.791 and 0.792 in cap units. Multiply the three marks and $C$ by $R\exp(-ik\log R)$ for any $R>0$. The incoming logarithmic spiral maps into its continuation and $C$ has physical radius $R$ and twisted phase $c_*$ modulo 360.

Consequently on *any* completion whose incoming arm is exact up to radius $R_0$, a point $C$ at that twisted phase with $|C|\le R_0/0.792$ gives a square. All three other marks are still strictly within the exact incoming segment. The only requirement on that additional point is its location. This local consequence by itself does not exclude a join that reaches this phase only farther out.


## 9. Scope and verification

The proof applies, in particular, to the notched completion. Its incoming arm is exact to a supporting point on the radius-64 circle. A second support can be chosen on the outer arc. The artificial indentation realizes a single nested exit, yet cannot supply the connected exit required in §3. The proof forces a unit-height contact without invoking any smoothness of the indentation.

For an arbitrary completion a square-free curve would have to evade these tests for **every** eligible choice of the two supports. At an outer exit the two inner marks must satisfy (2) while violating the monotone order or one of the finite logarithmic bounds used in §4. At an inner exit some strict member with $360\le p\le405$ must have at least $H$ degrees of twisted phase oscillation already between its own $A$ and $B$. It must also obey the alternative after (5). These constraints leave open incoming arcs with severe reversals or large changes of pitch. A next step is to test (2) against such reversals using the intermediate subarcs, rather than only the two terminal inner triangles. No conclusion for arbitrary Jordan curves follows from a model germ alone.

The [Lean file](../SquarePeg/MarkedHeight.lean) verifies abstract marked transfer from the count and geometric exclusions, the height interval and square extraction, the cap intermediate value step given the branch bounds, and selected algebra and inequalities. In the compact transfer lemma the clopen set of selected base triples depends on the proposed contact separator. The input count can be taken as the initial degree on the selected part of an exit-free clopen set and zero on sets meeting the selected exits. Continuation supplies its vanishing. The interval bounds, ray degree, lifting arguments, and geometric exit exclusions as a whole remain paper and computational work. The proof has not been independently formalized in full.

The lead developed the lifted chord comparison, marked transfer, logarithmic interpolation and integration. Three researchers checked the height selection, the relative count and the angular obstruction. An independent check confirmed the tag identifications and caught an invalid shortcut reversing the order of the two inner radii. The full ten-role review was not run. The stronger winding alternative in §6 has had internal mathematical review only.
