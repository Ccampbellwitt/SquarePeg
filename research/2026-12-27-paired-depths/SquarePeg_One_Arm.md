# Inscribed squares from one controlled arm at each selected tip

27 December 2026 · Square Peg research · Follow-up to Earlier Marks

**Status.** This note gives a paper proof of two sufficient conditions for inscribing a square. It includes the threshold cases. Selected parts have been checked in Lean 4.20.0. The general Jordan-curve conjecture and the repository's C4 objective remain open.

## 1. Statement

Let Γ be a Jordan curve with bounded complementary domain Ω. Fix a point O in Ω. Select finitely many rays from O with successive circular gaps at most 180°. Each ray must meet Γ in just one point E and the line through E perpendicular to the ray must support Γ. Call these the selected tips. The open segment OE is interior.

At each tip use coordinates with E at zero and the positive depth axis pointing toward O. The two local arms are the short subarcs on either side of E. Write s for depth and u for absolute height above or below the axis. We say the tip passes the cone test if the arms lie on opposite sides of the axis and both satisfy $0<u<s$ sufficiently near E, with E itself omitted.

**Theorem.** Γ contains four distinct vertices of a Euclidean square if every selected tip that passes the cone test satisfies at least one of the following conditions. The choice can differ from tip to tip.

* **One arm.** Some initial part of one arm is the graph of its absolute height $f(s)$ on $[0,l]$, $l>0$. All its secant slopes lie in $[a,b]$ with
  $$-1\le a\le 0\le b\le1,\qquad 1+a-b+ab\ge0.$$
  The opposite arm may turn back in depth arbitrarily often.
* **Both arms.** On initial intervals the two heights are graphs $f,g$ with secant slopes in $[-m_f,b_f]$ and $[-m_g,b_g]$. Here $m_f,m_g\ge0$, $0\le b_f,b_g\le1$, and
  $$(m_g+b_f)(m_f+b_g)\le4.$$

A tip failing the cone test requires no graph hypothesis. The remainder of the curve is unrestricted subject to the Jordan and selected-ray assumptions. There is no assertion that the edges or the interior of the resulting square lie in Ω.

Two convenient versions are a single arm of Lipschitz constant at most $\sqrt2-1$ at each selected tip, or two arms each of Lipschitz constant at most $1$. Indeed the one-arm bound says $\arctan b-\arctan a\le\pi/4$. A graph can have infinitely many oscillations accumulating at its tip. Secant bounds compare **every two** nearby points of the chosen graph. A bound only on height divided by depth from E would be insufficient for the argument.

**Interior chord corollary.** Take a segment joining two points of Γ with open segment in Ω, for which the perpendiculars at its ends are supporting lines. Either theorem applies with just those two ends. Choose O on the open segment. The support lines prevent any later boundary point along either ray. In particular this works for an interior diameter since projecting past either end would increase the distance to the other end.

### Why this addresses the previous obstruction

A synchronized earlier match reduces each depth by $H=u+v$ while preserving the difference of depths. If every step has $H_i\ge H_0>0$ and the final depths are positive, then $nH_0<\min(s_0,t_0)$ after $n$ steps. Finding one match on each initial time interval does not produce such a chain.

Here the one-arm argument replaces repeated choices with a single relation between **all** placements determined by two points of that arm. It transports area. A hypothesized failure of the conjecture forces the outputs of a small closed region into that same region, missing a piece of positive area. The two-arm argument uses an independent integral whose derivative would have an impossible sign.

## 2. Choosing which corner goes to the boundary

Assume Γ has no square. Parametrize positively by γ and take signed distance ρ, positive inside. For $U,V\in\Gamma$, $U\ne V$, put
$$Y=U+i(V-U),\qquad Q=V+i(V-U).$$
The required square would be $U,V,Q,Y$. The residual $\rho(Y)+i\rho(Q)$ never vanishes.

We use the [Jordan winding theorem](https://www.math.ntnu.no/emner/TMA4175/2011v/continuousLogs2.pdf), which gives one positive turn around O, and [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340), which gives odd winding of the residual on a generating loop of the cylinder of distinct ordered boundary pairs. Negating both residuals changes the direction by a constant half-turn and preserves winding. These inputs are explicit hypotheses in Lean.

For **any continuous positive function** K of the first boundary parameter and $0<\varepsilon<\pi$, there is a compact connected family of triples $(\beta,U,V)$ covering $[\varepsilon,\pi]$ with
$$\rho(Q)=K(U)\rho(Y)>0,\qquad
\arg(U-O)-\arg(V-O)=\beta\pmod {2\pi}.$$
We identify a vertex with its unique boundary parameter when evaluating K.

Here is the reason K can vary. Divide the circle-valued residual direction by the direction of $1+iK(U)$ and multiply by the direction of $1+i$. Interpolating K to 1 preserves nonzero winding. On a sufficiently wide closed band of forward parameter gaps the [spanning level theorem](https://github.com/Ccampbellwitt/SquarePeg/blob/737ddbccb62d22e94ab53fa213fbd56cfcb797c0/SquarePeg/PhaseLocalization.lean) therefore gives a connected crossing at the direction of $1+i$. On the product of that crossing with the β interval, subtract $2\pi-\beta$ from the true turn about O along the arc from U to V. There are strict opposite signs at the two ends of the gap band by uniform continuity and the positive full turn. Apply [continuum projection](https://github.com/Ccampbellwitt/SquarePeg/blob/737ddbccb62d22e94ab53fa213fbd56cfcb797c0/SquarePeg/RootProjection.lean). The Lean proof is in Adaptive.lean.

The radial components of the common translation at U and V are $|V-O|\sin\beta$ and $|U-O|\sin\beta$. Either vertex on a selected ray would put an interior point on or beyond its supporting line. Hence the two vertices remain in fixed open sectors between selected rays on each connected family. At $\beta=\pi$ these sectors are distinct since every gap is at most π.

Take $\varepsilon_n\downarrow0$. Even with K changing with n, we can pass to a subsequence with fixed ordered sectors. These sectors are adjacent. For all small β the two bearings straddle one selected ray, fixed by their order even for two antipodal rays. Both vertices tend uniformly to its E as β tends to zero. Otherwise a compactness limit would give another boundary point of that ray.

For any sufficiently small fixed $B>0$ trim a family to $[\varepsilon_n,B]$ keeping a compact connected subset meeting both end levels. The trimming fact follows from equality of components and quasi-components for compact metric spaces. If no component of the restricted set met both ends, compactness would give a clopen partition separating the two end levels. Adjoining the upper tail to one piece would disconnect the original family.

Use ordinary oriented coordinates $E=(0,0), O=(-R,0)$. On the small trim the points have the form
$$
 U=(-s,u),\quad V=(-t,-v),\quad H=u+v,\quad d=t-s,
$$
$$
 Y=(-s+H,u-d),\qquad Q=(-t+H,-v-d).
$$
Both heights are positive by the bearing order. Strict interior membership gives $s,t>H$. The axis locally meets Γ only at E, so the two marks lie on opposite arms. Their projections onto the boundary parameters are intervals. At $\beta=B$ we have $H\ge\operatorname{dist}(O,\Gamma)\sin B$, since the two bearing offsets from the selected ray sum to B. At $\varepsilon_n$ both marks converge to E. Consequently every fixed point on a sufficiently short punctured part of either arm is attained for all sufficiently large n. In particular the selected tip passes the cone test.

All these localization statements are uniform in the positive weights. We can discard in advance any end that fails the cone test. Infinitely many sweeps choosing that end would imply the test there. For the remaining finitely many ends choose B so small that the local graph descriptions when required, the cone, and all the disjoint tip neighborhoods used below apply. In each such neighborhood the part of $\overline\Omega$ near E lies inside the closed cone, with equality on its sides excluded away from E. Indeed within a small disk the two arms are the only boundary pieces. Each of the regions beyond the cone sides connects to the exterior past the supporting line without touching those arms. The same observation confines any vertical exit used below to the local arms after shrinking the neighborhood.


## 3. A contact that stays away from collapse

We first describe what a family must supply at its selected end. These choices are made **before** taking the sweeps. For each candidate end one can reserve a fixed short portion of each arm whose individual punctured points will eventually be covered if that end is chosen. Use the preceding lower bound at B to choose these portions.

On the lower arm choose a fixed point $V_0$ of depth t and height v maximizing
$$\min(v,c)-kt$$
on a short closed lower arc, with $c,k>0$ chosen to put the maximum in the reserved portion, away from E. This is possible arbitrarily close to E. The compact tail past any shorter target portion has a positive minimum depth D. Pick a point P in the target portion with depth $t_P<D/2$, take $c=v_P$ and $k=c/(2t_P)$. Its score is positive and the omitted tail has negative scores. Use a local arc long enough to include the vertical exits below. This works because the compact part beyond the local arc stays away from E and all the placements on the trim are uniformly small. More explicitly, fix the local arcs first, then shrink B and choose the marks.

At any strict placement on the trim with this V, one must have $d<0$. Otherwise Q has absolute lower height $v+d\ge v$ and depth $t-H<t$. Continuing vertically downward from the interior point Q meets the lower boundary at a strictly larger height, increasing the score. This contradicts maximality. At a similarly selected upper mark $U_0$, the inequality is $d>0$ by reflection.

For an end where the upper arm is chosen in the one-arm test, take $K_n=n$ throughout its local trim neighborhood. At a lower mark $V_0$ as above, $\rho(Y)=\rho(Q)/n\to0$. Along a subsequence the placement converges, with $H\ge v>0$. The limiting U has depth at least v and positive height. Since $d\le0$, the limiting Y is on the upper boundary at positive height. Q is in $\overline\Omega$ and cannot be on Γ by square exclusion. We obtain a genuine triangle with **U and Y on the designated graph, V on the other arm and Q interior**. Such triangles occur arbitrarily close to E by shrinking B along the same subsequence of families. For a designated lower graph take $K_n=1/n$, select $U_0$ and reflect across the axis while interchanging the roles of U and V. This also interchanges Y and Q.

At an end where we use the two-arm test, fix any $A>0$. In graph notation let
$$ F=f(s-H)-u+d,\qquad G=g(t-H)-v-d.$$
On this trim $F,G>0$ because the two interior corners are between the graphs. We claim that one can force **$F=A G$** at a strictly inward placement. This concerns vertical distances to specified graphs. Euclidean boundary distances can pick the other arm.

Choose $V_0$ first, then an upper score maximizer $U_0$ of depth less than $v_0/2$, where $v_0$ is the height of $V_0$. On the local upper arc with $s\ge v_0$ prescribe $K_n=n$ and at $U_0$ prescribe $K_n=1/n$. These are disjoint closed sets, since every U paired with $V_0$ satisfies $s>H\ge v_0$. At placements using $V_0$ any limit has Y on the upper graph and Q interior, so $F-AG<0$ for large n. At placements using $U_0$ the limit has Q on the lower graph and Y interior, so $F-AG>0$ for large n. Both placements belong to the **same connected trim**, and the intermediate value theorem proves the claim.

There is no choice of end after seeing the sweep hidden here. Prescribe the weights just described on disjoint neighborhoods or closed subarcs for all the candidate ends and interpolate continuously through positive values elsewhere on the parameter circle. Then take the sweeps and the subsequence. For the two-arm test B is chosen initially small enough to keep the center and all coordinates of section 6 within the graph intervals. For the one-arm test the fixed neighborhoods allow arbitrarily small subsequent trims. This proves the required alternatives.

## 4. The relation determined by a single graph

Assume we obtained the triangle of section 3 with the upper graph chosen. Reflect both plane axes so the coordinates are now (inward depth, downward height). The upper graph is $(s,-f(s))$. Extend f constantly beyond both ends of its graph interval. It is bounded, vanishes for nonpositive arguments, and satisfies the same secant bounds since $a\le0\le b$.

For parameters $(s,r)\in\mathbb R^2$ put $h=s-r,\ d=f(s)-f(r)$, and define
$$
 P(s,r)=(s+d,h-f(s)),\qquad T(s,r)=(r+d,h-f(r)).
$$
These are V and Q for the square based on the upper marks $U=(s,-f(s))$, $Y=(r,-f(r))$. Indeed $P-U=(d,h)$ and $Y-U=(-h,d)$, and $T=P+Y-U$. For $h>0$ the side has squared length $h^2+d^2>0$. The extension of f is merely a device for defining the two maps on the plane. We check below that both graph parameters are genuine whenever square exclusion is used.

### Fibers and transport

Both maps are continuous and proper. If either output is bounded, boundedness of f first bounds its displayed depth parameter, then h and hence both parameters. For a fixed vertical coordinate w, their horizontal rows are
$$
 L_w(s)=s+f(s)-f(s-f(s)-w),\qquad
 R_w(r)=r+f(r+f(r)+w)-f(r).
$$
The other parameter is recovered from $r=s-f(s)-w$ or $s=r+f(r)+w$ respectively. Each row is nondecreasing. For $L_w$ take a secant p at the two s values and q between the corresponding r values. The resulting row slope is
$$
 J(p,q)=1+p-q+pq\ \ge\ 1+a-b+ab\ \ge\ 0.
$$
For $R_w$ use q at the two r values and p at the corresponding s values. The same expression results. Coincident points in a secant identity allow an arbitrary slope in the interval. Each row is onto because its difference from the identity is bounded. Its level sets are compact intervals. Thus both plane maps are onto and have connected fibers, including when the lower bound on J is zero.

Both maps preserve the side of the graph in the following sense. For output $(t,w)$ of either map,
$$w+f(t)=(1+mn)h,$$
where m is the secant slope between s and r, and n connects the corresponding starting depth to the output depth. In each case $1+mn\ge1+ab>0$. The last strict inequality follows from the assumed bound, with $a=b=0$ immediate. Thus every graph point has the unique diagonal preimage $(t,t)$ under either map. Both maps fix that graph on the diagonal.

Define a nonnegative measure on the parameter plane by
$$d\mu(s,r)=J(f'(s),f'(r))\,ds\,dr.$$
The values of the derivatives on exceptional null sets may be set equal to zero. For every compact plane set D we have
$$\mu(P^{-1}D)=\operatorname{area}(D)=\mu(T^{-1}D). \tag{1}$$

For P apply Fubini, replacing r at fixed s by $w=s-f(s)-r$. This is a reflection and translation in one variable. For almost every $(s,w)$ both derivatives in J exist since the exceptional set in $(s,r)$ has measure zero and the fiberwise substitution preserves null sets. At such points $L_w'(s)=J(f'(s),f'(r))$. On almost every row use the change of variable for a nondecreasing Lipschitz function onto the line. In detail, integrating its derivative over the preimage of an interval gives the length of that interval by absolute continuity. Flat portions have derivative zero almost everywhere. Equality on intervals extends to Borel sets. Integrating the slices of D proves the first equality. For T replace s at fixed r by $w=s-r-f(r)$ and use $R_w'$. This proves (1), including the equality threshold. No derivative of the opposite arm or area-zero hypothesis on Γ is used.

## 5. The region that cannot move into itself

A proper continuous map of the plane is closed. If it is onto with connected fibers, the inverse image of any connected set is connected. Indeed a separation of the preimage by relatively closed pieces would project to a relatively closed cover of the connected set. Any common point of the images would split its fiber. This proves the assertion even for a punctured arc.

Take a sufficiently short punctured lower arm L. All parameters in $P^{-1}L$ and their T outputs stay as close to zero as needed, by properness and the unique fiber over zero. Every such parameter has $h>0$ by the side formula. Choose L first and then use a sufficiently small triangle from section 3 on it. On the connected set $P^{-1}L$ consider the relatively open condition
$$r>0,\qquad T(s,r)\in\Omega.$$
It holds at that triangle, and it is relatively closed. To see this, at a limit with $r=0$, one would have $h=s$, $d=f(s)$ and $T=(f(s),s)$, outside the local closed cone because $0<f(s)<s$. At a limit with $r>0$, membership of T in Γ would yield a nondegenerate square. Both r and $s=r+h$ are positive and inside the actual initial graph interval by the localization. Hence the condition holds throughout $P^{-1}L$. On the upper arm the diagonal formula applies. We have proved that for every sufficiently local input P on Γ all its outputs T belong to $\overline\Omega$.

Next take a sufficiently small connected exterior patch W at E containing all exterior points of some neighborhood of E. Such patches follow from the [Jordan–Schoenflies theorem](https://www.cosy.sbg.ac.at/~held/teaching/geom_mod/gm_slides.pdf) by using a disk about the corresponding point of the unit circle and its exterior portion. We can ensure that $P(T^{-1}W)$ is in the preceding local neighborhood by properness and the unique zero fiber of T. This connected image misses Γ by the boundary conclusion. It contains an exterior point, since $s=r<0$ sufficiently close to zero gives $P=T=(s,0)$ beyond the supporting line. Therefore the whole image is exterior. This step rules out escape of a local interior input to the exterior.

Fix a small closed disk D about E where $\overline\Omega$ meets depth zero only at E and where it lies on or below the upper graph in the physical picture. Form the compact cap
$$C_\delta=D\cap\overline\Omega\cap\{(t,w):t\le\delta\}.$$
These sets shrink uniformly to E as $\delta\downarrow0$. The same is true of $T(P^{-1}C_\delta)$. For small positive δ all outputs are within D and any exterior one would have to be in W, which we just excluded. Also $h\ge0$ and the output depth is the input depth minus h. Consequently
$$K=T(P^{-1}C_\delta)\subseteq C_\delta.$$

The compact set K misses $(\delta,0)$. An output there would require equal input and output depths, so $h=0$, placing the output on the upper graph, where $f(\delta)>0$. Since $(\delta,0)$ is an interior point on the axis, a small **half-disk of positive area** lies in $C_\delta$ and misses K. But (1) gives
$$
 \operatorname{area}(C_\delta)=\mu(P^{-1}C_\delta)
 \le\mu(T^{-1}K)=\operatorname{area}(K).
$$
This contradiction closes the one-arm case. It also explains why the proof uses a closed cap and a point on its depth cut. A Jordan boundary may have positive area.


## 6. Two graphs and a stationary integral

Here depths and heights have their earlier positive magnitudes. Write
$$ A=(m_g+b_f)/2,\qquad B=(m_f+b_g)/2.$$
In this section B denotes a slope bound, replacing the angular cutoff. Both constants are positive because both graphs rise from zero, and $AB\le1$. For a sufficiently small $M>0$ and $-M\le z\le M$ define
$$ C_M(z)=\frac{f(M-z)+g(M+z)}{2}.$$
Throughout this interval $0<C_M(z)<M$ by the strict cone, including at the endpoints. Its secants lie in $[-A,B]$.

Suppress the subscript M when it is fixed. Consider
$$ y=C(x),\quad x=C(-y),\qquad
 E_M(x,y)=x+y-f(M+y)-g(M+x). \tag{2}$$
Every solution of the two fixed point equations has $0<x,y<M$. Such solutions exist. Indeed
$$D_M(x)=x-C(-C(x))$$
is negative at zero and positive at M. It is nondecreasing on $[-M,M]$ since its secants are $1+pq\ge1-AB\ge0$ for two secants of C. The set of roots is an interval, possibly a point.

If E vanishes at any solution, take upper depth $s=M+y$ and lower depth $t=M+x$. We have $H=x+y>0$ and $d=x-y$. The two fixed point equations say exactly
$$f(M-x)=f(s)-d,\qquad g(M-y)=g(t)+d.$$
This is a genuine square. Thus E has one strict sign on the solutions at each M. The sign is locally constant in M by compactness, since a sequence of nearby roots has a subsequence converging to a root and the equations are continuous. Hence the sign is fixed throughout the small positive M interval.

### Which sign is possible

Define
$$\Phi(M,x,y)=\int_{-y}^x C_M(z)\,dz-xy.$$
The two equations in (2) are its stationarity conditions in x and y. Using primitives of f and g shows that Φ is continuously differentiable even when the graphs have corners. At a stationary point,
$$\partial_M\Phi
=\frac{f(M+y)+g(M+x)-f(M-x)-g(M-y)}2
=-E_M(x,y). \tag{3}$$

The value of Φ at **every** solution is strictly positive. On $[-y,0]$ use $C(z)\ge x-A(z+y)$, and on $[0,x]$ use $C(z)\ge y-B(x-z)$. If $Ay\le x$ and $Bx\le y$, each integral is at least $xy/2$. A strict inequality in either bound suffices, while equality in both makes the linear bounds zero at 0, where $C(0)>0$. If $Ay>x$, integrate the first linear bound only over $[-y,-y+x/A]$. The first integral is strictly greater than $x^2/(2A)$. The second is at least $xy-Bx^2/2$. Their sum exceeds $xy$ since $AB\le1$. Interchange the two estimates if $Bx>y$.

Suppose E were positive. At any fixed small $M_2>0$ the stationary values have a positive minimum by compactness. Choose $0<M_1<M_2$ so small that $2M_1^2$ is below half that minimum. To handle possible intervals of roots, replace C by $\lambda C$ in the integral and both equations, with $0<\lambda<1$. The term $-xy$ is unchanged. The new scalar function $x-\lambda C(-\lambda C(x))$ has secant slopes at least $1-\lambda^2 AB>0$, hence a unique root. This root and its paired y are Lipschitz functions of M on $[M_1,M_2]$. Indeed, extend the graphs constantly off their intervals to compare on a common domain. The scalar function is uniformly Lipschitz in M, and its positive lower secant bound controls the change of the root. All the actual roots remain inside their original intervals.

At these stationary points the derivative of the new value along M is almost everywhere
$$\lambda\big(f(M+y)+g(M+x)\big)-x-y.$$
The chain rule eliminates the x and y terms. By compactness this expression is strictly negative throughout $[M_1,M_2]$ for λ sufficiently close to 1. Otherwise passing to a subsequence of offending solutions gives an original root with $E\le0$. The value at $M_2$ remains above half the original minimum by the same compactness argument. At $M_1$ the value is at most $2M_1^2$. A Lipschitz function with negative derivative almost everywhere cannot make this increase. This proves
$$ E_M(x,y)<0\quad\text{at every solution of (2)}. \tag{4}$$

### The forced placement has the other sign

Use the strict placement with $F=AG$ from section 3. Put
$$x=(H+d)/2,\qquad y=(H-d)/2,\qquad M=(s+t-H)/2.$$
Then $s=M+y,\ t=M+x,\ s-H=M-x,\ t-H=M-y$. Thus $|x|,|y|<M$, though x or y could initially be negative. We have $E_M(x,y)=0$. With $\epsilon=G/2>0$ the equations are
$$y=C(x)-A\epsilon,\qquad x=C(-y)-\epsilon.$$

There is a fixed point $(x_*,y_*)$ of (2) with $x_*\ge x$ and $y_*\ge y$. In fact
$$D_M(x)=-\epsilon+C(-y)-C(-y-A\epsilon)\le(AB-1)\epsilon\le0.$$
Choose the first root $x_*$ at or to the right of x and put $y_*=C(x_*)$. If $x_*\le x+\epsilon$ the lower secant bound gives $y_*\ge y$. Otherwise, if $y_*<y$, then
$$
0<x_*-x-\epsilon=C(-y_*)-C(-y)
\le B(y-y_*)\le AB(x_*-x-\epsilon).
$$
Equality must hold throughout. Thus $C(x_*)=C(x)-A(x_*-x)$, so the slope bound is saturated on the entire interval. In particular $C(x+\epsilon)=y$, making $x+\epsilon$ an earlier root. This contradiction covers $AB=1$ as well.

Each of f and g has upper secant bound 1. Increasing x and y separately cannot decrease E. Hence $E_M(x_*,y_*)\ge0$, contradicting (4). This finishes the second case and the theorem.

## 7. A diagnostic beyond the two tests

There is a useful local refinement of the first proof. Suppose a designated arm has Lipschitz constant $L<1$ with no assumption that its full range of slopes lies in a 45° interval. Keep the constant extension. It suffices that
$$1+f'(s)-f'(r)+f'(s)f'(r)\ge0 \quad\text{for almost every }0<r<s<l. \tag{5}$$
In words, the tangent angle may rise sharply as depth increases, but it cannot drop by more than 45° between an earlier and a later differentiability point, up to a null set of pairs.

To verify this refinement keep P and T on $h\ge0$. For $h<0$ set both maps equal to $(s,h-f(s))$. They are still proper and continuous, with the latter formula bijective onto $w+f(t)<0$. On $h>0$ both outputs satisfy $w+f(t)>0$ because $1+mn\ge1-L^2>0$. For a fixed w the row parameters where $h>0$ are the open set $w+f(z)>0$ for either row, using $z=s$ for P and $z=r$ for T. On each component the original row has nonnegative derivative almost everywhere for almost every w, by Fubini as in section 4. Condition (5) extends to ordered pairs on the line by the constant continuation and $L<1$. By absolute continuity the rows are nondecreasing on each component. This holds for **every** w by approximating with good rows on any closed subinterval of that open component. Each finite endpoint is fixed in horizontal coordinate. At infinite endpoints the difference from the identity stays bounded. Thus each component maps onto itself, with interval fibers. The diagonal and the $h<0$ half have singleton fibers. Formula (1) follows on $h>0$ by the same substitution on each component, and on $h<0$ with density one by the new formula. The diagonal and its graph image are null. The remainder of section 5 applies unchanged. This refinement is a paper result.

This identifies a concrete difficulty for extending the method. For example take positive upper graph values $f(1)=1/10$, $f(6/5)=1/5$, $f(7/5)=1/10$ and interpolate linearly. The earlier slope $1/2$ and later slope $-1/2$ give $J=-1/4$. To see this arbitrarily near a tip, scale the cell $[1,2]$ by $2^{-n}$ in both coordinates, completing the cell linearly to $f(2)=1/5$ so adjacent copies fit. It is a positive graph with Lipschitz constant $1/2$ inside the cone. A negative determinant factor on whole rectangles prevents treating J itself as a nonnegative density there. This example tests the first proof only. It gives no counterexample to the square peg conjecture.

## 8. Verification boundary and next objective

The accompanying archive checks 30 theorem declarations. Adaptive.lean proves the sweep with a varying ratio under the project's winding and geometric hypotheses. Relation.lean and Fibers.lean prove the coordinate identities, inequalities, monotone rows, connected fibers, and the connected inverse image result. Trap.lean and Finish.lean prove propagation, exterior exclusion and the local area contradiction with explicit assumptions about the sets, properness and measures. Balance.lean proves algebra for the two-graph comparison when $AB<1$ and the stationary identity. The compactness argument at $AB=1$ is on paper.

The passage from a Jordan curve to the selected local contacts, the construction of the cap and exterior patch, the measure identity (1), the variational proof of (4) and the refinement (5) are paper arguments. The Lean audit does not certify those steps or the complete theorem. External mathematical inputs include the winding and Schoenflies results linked above and the standard fundamental theorem for absolutely continuous functions. For background on the latter see [Bernal, NIST IR 8217, Corollary 3.6](https://math.nist.gov/~JBernal/NIST.IR.8217.pdf).

**What remains.** The previous pair of earlier visits has not been proved iterable. These arguments bypass iteration in the stated cases. To go further, the immediate local question is whether one can retain a nonnegative area comparison when the rows reverse direction or the designated arm folds in depth. A signed Jacobian alone does not justify the comparison of nested sets. Independently, the support-ray reduction requires a suitable center and enough qualifying rays. There is no such selection proof here for an arbitrary Jordan curve. The full conjecture remains open in this work.
