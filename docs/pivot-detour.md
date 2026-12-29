# The alternating component stays strictly inside

Use the **unmodified** [pivot example](pivot-example.md), in its coordinates before the final similarity. Consider the entire space
$$
 \mathcal T=\{(A,B,C)\in\Gamma^3:C=A+i(B-A),\ A\ne B\}.
$$
There is no imposed order, side condition on $Q=B+C-A$, restriction of the marks to one arm, or prohibition on passing through the pivot.

**Result.** On the whole connected component containing the displayed decreasing $-1080$ family, every $Q$ is strictly inside. This includes continuations beyond the particular path exhibited there. The same curve has a square elsewhere. Thus any theorem forcing a contact on a connected family must take care which family it selects.

## 1. A region with no lateral contacts

Write $S(t)=2^{-t/342}=e^{-kt}$ and $L(t)=2^{-t/360}=e^{-lt}$. The original, unreplaced incoming radius graph $R$ satisfies
$$
 S(t)\le R(y+t)/R(y)\le L(t)\quad(t\ge0).
$$
Its outgoing companion has radius $D(y)$ between $1.01R(y+360)$ and $2^{.4}R(y+360)$, with the lower value for $y\le2000$. Write $F(Z)=\log|Z|+k\arg Z$ on the angle chart around the inserted spirals. The inserted part has angles in $(-105,-75)$ and $-.34<F\le0$. On the edge $J(d)$ going from $b_0$ toward $-i$, take the **first** point $C_*$ with $F=-.03$. It exists by the minimum at $1125$ in the example. The portion from $C_*$ back to $b_0$ satisfies $-.03\le F\le0$.

Use the following closed inequalities on nonpivot $B,C$.

* $C$ lies on the incoming arc from $C_*$ to the pivot. $B$ lies on the incoming arm from the last angular minimum to the pivot.
* With $y=\theta_B$, require $65\le c=\theta_C-y\le115$.
* Allow $A$ on the closed arc through the pivot from incoming angle $y+855$ to outgoing angle $y+855$.

Indeed $y\ge-220$, so both endpoints of the arc for $A$ are on ordinary graph pieces. Write $M=R(y)$, $h=e^{-.34}$, $u=L(855)$. Then
$$
 hM\le |B|\le M,\qquad
 e^{-.03}R(y+c)\le |C|\le R(y+c),\qquad |A|\le uM.
$$
The angular endpoints are impossible. The disk about $i$ of radius $\sqrt2 u/h$ containing $C/B$ subtends a half-angle less than 25° since $\sqrt2 u/h<\sin25^\circ$. Likewise $Q/B=1+i-iA/B$ has principal argument $33<\psi<57$ since $u/(\sqrt2 h)<\sin12^\circ$.

At either endpoint for $A$ the equation gives $C/B=i(1+\sqrt2|A/B|)$, so $c=90$. For ordinary $B$ this is impossible since $|C|\le R(y+90)<M$. On the insertion, $y+855$ and $y+1215$ are still within the constant rate $k$ region. The smaller of the two allowed endpoint radii for $A$ is $1.01M S(1215)$. Even this gives
$$
 |C|/M\ \ge h+1.01\sqrt2 S(1215)>S(90),
$$
contradicting the radius bound. The last strict gap exceeds .0002.

It remains to exclude $C=C_*$. Now $-220<y<-140$, so $B$ is ordinary, $M=e^{-ky}$, and
$$
 -.03=\log |C/B|+kc .
$$
For $|A|/M\le.1$ this is impossible since $\log(1-.1\sqrt2)+65k>-.03$. This covers the pivot, the entire outgoing choice and any incoming angle beyond 2000. Indeed the outgoing bound up to angle 2000 is $1.01 L(1215)<.1$, and after 2000 the incoming bound $L(2140)<.1$ dominates both choices.

For remaining incoming $A$ set $a=\theta_A-y\ge855$. Then $Z=C/B=i+(1-i)S(a)e^{ia}$. The derivative of $\log|Z|+k\arg Z$ has the sign of $\Re Z$, by the cancellation in [the moving-anchor computation](spiral-support-wall.md#4-an-unrestricted-alternative-on-a-wider-window). The argument is in the upper half-plane. The first minimum is at $a=1035$, and all later minima are larger by decreasing amplitude. Hence
$$
 \log|Z|+k\arg Z\ge \log(1-\sqrt2 S(1035))+90k>-.03 .
$$
This excludes the last face.

The indicated subset is therefore relatively open in $\mathcal T$. It is also relatively closed. The only omitted endpoint of either $B$ or $C$ is the pivot. Approach to that endpoint forces both angles to diverge by the bounded difference, hence both marks tend to the pivot and the triangle collapses. This limit is outside $\mathcal T$. The arc endpoints for $A$ depend continuously on $y$. The displayed path in the example starts in this subset since $a>1033$ and $75<c<95$. The entire component must remain in the subset.

## 2. Every prediction in the region is inside

Test the original strip at the lift $v=y+\psi-360$. Since $v>-547$, it exists. The upper inequality follows from
$$
 |Q|^2=|B|^2+|C|^2-|A|^2\le 2M^2,\qquad
 R(v)\ge M/L(303)>\sqrt2 M .
$$
For ordinary $B$ the lower inequality is
$$
 |Q|^2/M^2\ge 1+e^{-.06}S(115)^2-u^2>
 (2^{.4}L(33))^2\ge D(v)^2/M^2.
$$
For inserted $B$, $C$ is ordinary since its angle exceeds $-40$. Here $D(v)=1.01R(y+\psi)$, and
$$
 |Q|^2/M^2\ge h^2+S(115)^2-u^2>(1.01L(33))^2 .
$$

The only further check is that the prediction misses the swept region $H$ of the replacement. On any ray meeting $H$ at angle $\lambda\in(-105,-75)$, the whole swept region lies between $D(\lambda)$ and $R(\lambda)$. The strips at other lifts of that ray are disjoint from this radial interval by strict interleaving. Thus only $v=\lambda$ can matter.

Then $198<y<252$ and $B,C$ are ordinary. Here $|A|/M\le S(855)$ since $y+855<2000$. The disk estimates improve to $75<c<105$ and $37<\psi<53$ because $\sqrt2 S(855)=1/4<\sin15^\circ$ and $S(855)/\sqrt2=1/8<\sin8^\circ$. Consequently
$$
 |Q|/R(v)\le \sqrt{1+S(75)^2}\,S(307)<h.
$$
Every point of $H$ at that lifted angle has radius at least $hR(v)$. Thus the replacement homotopy avoids every such $Q$ and preserves its inside winding. This proves the component claim.

The strict numerical inequalities are checked by [outward integer intervals](../tests/test_pivot_detour.py). The component statement concerns noncollapsed triangles. It makes no assertion about a connection obtained by adding a collapsed triangle.

## 3. The same component really can pass the inserted arc

As a check on the role of connectedness, the component includes a connected crossing where $B$ ranges over **both** edges of the inserted detour. In particular the obstruction in §1 persists after allowing this passage.

Parametrize $B$ on that detour from $b_0$ to $G(\beta_0-\epsilon)$ through $-i$. For each $B$, allow $A$ on the arc through $P$ from incoming angle $y+1035$ to outgoing angle $y+855$. Use a continuous affine parametrization in curve parameter along this arc. The candidate $C=iB+(1-i)A$ has a lift $y+\arg(C/B)$ in $(-40,40)$ by the same disk bound, so the scalar equation
$$
 \Phi=\log|C|+k(y+\arg(C/B))=0
$$
puts $C$ exactly on the untouched graph. At the incoming end of the interval for $A$,
$$
 \Phi=\log(|B|/M-\sqrt2 S(1035))+90k
 \le\log(1-\sqrt2 S(1035))+90k<0 .
$$
The logarithm is defined since $h>\sqrt2 S(1035)$. At the outgoing end $\Phi>0$ by the face estimate of §1.

The zero set thus has a compact connected part meeting both end anchors. Otherwise a clopen separation of these two slices in the compact zero set would provide a selection with scalar degree one at the first anchor and zero at the second. Its degree is locally constant by isolating its zeros and using the fixed strict signs at the two $A$ endpoints.

At either end anchor $B$ is on the original graph. There is exactly one root on this interval of $A$. For incoming $1035\le a\le1215$ the phase from §1 is strictly increasing between the two stationary angles, and the old triangle at $x=0$ or $x=-\epsilon$ gives a root there by direct similarity on these constant-rate pieces. On the rest of the incoming arc and the entire allowed outgoing arc,
$$
 |A|/M\le 1.01 S(1215).
$$
This uses monotonicity of $R$ up to the outgoing multiplier change at 2000, after which even the incoming bound $L(2075)<1.01S(1215)$ suffices. Thus $\Phi\ge\log(1-1.01\sqrt2 S(1215))+65k>0$. Uniqueness identifies both ends of the connected crossing, including the original triangle at $x=0$. All its predictions remain inside by §2.

## 4. Which starting degrees cancel

The two incoming $-1080$ roots belong to this same component. In fact a compact connected subset joins them with positive separation.

Take $B_0$ sufficiently late on the exact incoming germ, and restrict the region of §1 to $B$ on the compact incoming arc from the last angular minimum to $B_0$. The resulting set is compact. The bounded angular gap keeps $C$ off the pivot, and $B=C$ is impossible since their lifted angles differ. Thus all three vertices stay separated. At the first anchor the set is empty since $y\ge-220$.

At $B_0$ write $z=A/B_0$ and use the [initial phase calculation](pivot-passage.md) with $F_A=\arg z+360\log_2|z|$. The angle of $z$ is in $(-135,45)$ and $F_A>-1180$. All candidate $C$ marks here are on the exact incoming germ, and $A=P$ would require $C=iB_0$, impossible at the smaller germ radius for a quarter turn. For incoming $A$ one has $a=\arg z-F_A$ with $F_A\in360\mathbb Z$. For outgoing $A$ one has $a=\arg z-F_A-216$ with $F_A\in-216+360\mathbb Z$. Thus $a\ge855$ leaves only the incoming $-1080$ level. Both of its roots satisfy $a>945$, and therefore $65<c<115$ by the disk estimate in §1. Both are simple with opposite scalar crossing signs.

If no component of this compact restriction joined them, a clopen part would contain just one of the two roots on the final slice. In the variables $B,C$ on the curve use the signed distance of $A=(1+i)(C-iB)/2$ to the curve as residual. At zeros the marks recover the triple continuously, and all the lateral conditions of §1 are strict. Thus the chosen part is compact and relatively open in the residual zero set over the anchor interval. Isolating it and using scalar degree conservation would give zero degree at the empty first slice and nonzero degree at the last. This contradiction proves the connection. The two opposite signs can cancel without this component ever reaching a fourth contact.
