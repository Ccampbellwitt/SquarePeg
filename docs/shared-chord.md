# A shared chord and one exact bisection

December 28, 2026 · Square Peg research

**The unrestricted conjecture remains open.** The strongest conclusion in §5 holds for any parametrized Jordan curve. For any sufficiently small positive cutoff, either a square exists above or at that cutoff or one diagonal line passes through the other diagonal’s midpoint throughout a connected family with equal perpendicular diagonals. The base lengths cover an entire interval above the cutoff. A separate argument studies the disconnected sets of chord starts.

| Route | Result under square exclusion | Remaining issue |
|---|---|---|
| Original parallelograms, Lean | If the base direction has a continuous angle on the chosen winding family, two placements share a whole base and straddle both target corners at the same fraction. | The segment between chord starts can leave the curve. The angle can also fail to lift. |
| Equal perpendicular diagonals, paper proof with Lean geometry | One midpoint coordinate is exactly right throughout a connected family spanning an interval of positive lengths. All four marks stay distinct. | The other coordinate has a strict sign on that family. |

The two witnesses cannot be combined without a further argument.

## 1. Original configurations and a common base

Let $\Gamma$ be the image of an embedded circle, and suppose it contains no square. Use cyclic labels $Y,Z,W,X$, put $q=Z-Y$ and $p=Y-X$, and keep $|q|=r$ fixed. A parallelogram has $W-X=q$. For each sufficiently small $r>0$, [ContactTurn](../SquarePeg/ContactTurn.lean) now retains the restriction that the sum of the forward gaps $Y\to Z$ and $W\to X$ is at most half a turn. Both gaps are strictly positive, so each is strictly below half a turn. The compact connected family $S$ has a positive minimum pair distance. By the [signed factorization](opposite-arcs.md), for some fixed $a=\pm i$ the phase
$$
 F=\frac{(p-aq)\overline q}{|(p-aq)\overline q|}
$$
has no continuous real argument on $S$. The sign is chosen once per family.

Let $A_q=\{x:x,x+q\in\Gamma\}$. In [the earlier split](opposite-arcs.md) some vector has at least three components in $A_q$. The new result compares actual starts of such chords. The vector produced by the comparison need not be the particular vector selected by the earlier split.

**Shared-base alternative.** If $q/r$ has a continuous real argument on $S$, then one of the following configurations occurs.

- The same $Y,Z$ and two distinct reverse starts $X_1,X_2$ give
  $$ Y-aq=uX_1+(1-u)X_2,\qquad Z-aq=u(X_1+q)+(1-u)(X_2+q). $$
- The same $X,W$ and two distinct forward starts $Y_1,Y_2$ give
  $$ X+aq=uY_1+(1-u)Y_2,\qquad W+aq=u(Y_1+q)+(1-u)(Y_2+q). $$

Here $0<u<1$. All chord endpoints lie on $\Gamma$. One placement is in $S$. The other uses two actual chords from members of $S$. The matched starts are distinct from the base start by the opposite gap types. The recombination alone does not exclude a zero diagonal or guarantee cyclic order. No such recombination is used for the four-distinct-mark result in §5.

The endpoints of both sought corners are now bracketed at the **same fraction on two parallel segments**. The fraction is not a curve parameter. If the interpolated start belongs to $A_q$, then it and its translate are the two missing square vertices. The inference from a straight segment to the translation intersection is the remaining gap in this route.

## 2. Comparing two configurations with one reading fixed

Here is the general topological argument in [ChordSplit](../SquarePeg/ChordSplit.lean). For a compact connected metric space $S$ and a continuous circle map $F$ without a continuous argument, take any continuous real reading $h$ on $S$ and any continuous real angle request $\theta$ on $S\times S$. There are $x,y$ such that
$$
 h(x)=h(y),\qquad F(x)=e^{i\theta(x,y)}F(y).
$$
Indeed, suppose
$$
 H(x,y)=e^{h(x)}F(x)-e^{h(y)}e^{i\theta(x,y)}F(y)
$$
never vanishes. At a minimizing $y$ for $h$, shrink the second term to zero. The first dominates in magnitude and equality at the unshrunk endpoint causes no zero by hypothesis. Thus the phase in $x$ has no real lift. At a maximizing $y$, shrink the first term instead. The remaining term has a real angle, obtained by adding $\pi$ and a fixed argument of $F(y)$ to $\theta(x,y)$. This is impossible, since existence of a lift is constant over a connected parameter space with compact source. A zero of $H$ gives both equations by taking norms first.

On the compact relation $h(x)=h(y)$ the quotient $F(x)/F(y)$ therefore has no real lift. A lift could be extended by Tietze to the whole product and increased by $\pi$, contradicting the result just proved. The [compact component lemma](../SquarePeg/ContactPasting.lean) keeps this obstruction on **one connected set of pairs**. The statements `equal_height`, `relative_pairs` and `square_or_pairs` do not assume that the base direction lifts.

## 3. How the common base is obtained

When the base direction lifts, take its angle for $h$. Members of the connected set of pairs have the same actual $q$. Write their data as $(Y_1,X_1)$ and $(Y_2,X_2)$ with the other endpoints obtained by adding $q$. Insert the crossed pair $(Y_1,X_2)$. Its first and second starts cannot coincide. Otherwise the same directed chord would have forward parameter gap both below and above half a turn. This is the reason for retaining the spacing bound.

All three signed errors are nonzero under square exclusion. Denote their unit phases by $F_{11},F_{22},F_{12}$. Then
$$
 \frac{F_{11}}{F_{22}}=\frac{F_{11}}{F_{12}}\frac{F_{12}}{F_{22}}.
$$
The left side has no real argument. At least one factor on the right has no real argument and hence takes the value $-1$. This compares two placements sharing an entire chord. Positive weights cancelling their errors are the magnitudes of their respective opposite errors. Divide by their sum and cancel the common nonzero factor $\overline q$ to obtain §1. These steps are formalized in `short_splice`, `split_ratio`, `shared_base` and `square_or_bracket`.

If any one of the four original marks misses a point of the curve over $S$, then $q/r$ lifts. Choose a continuous parameter for that mark on the punctured curve, add the forward gaps to reach $Y$, and use the chord chart to lift the angle of $YZ$. This last observation is on paper. The residual case requires all four projections to cover the curve.

### The bracket really uses separate components at almost all lengths

There is a **countable** exceptional set of lengths outside which every component of $A_q$ is a point or a straight segment, simultaneously for all directions of $q$. Hence for these lengths, in the alternative with a lifted direction, the two starts bracketing the same predicted corner must lie in different components. If they were in one component the whole straight segment between them would consist of starts and give the square. This is a paper argument.

Here is a proof. Fix any closed proper subarc $J$ of $\Gamma$ which is not straight. Only finitely many vectors $v$ can have $J+v\subset\Gamma$. Otherwise take distinct such vectors converging to $v_*$ by boundedness. Closedness gives the inclusion at $v_*$ as well. Replace $J$ by $J+v_*$ and subtract $v_*$ from the vectors. This gives nonzero shifts $v_n\to0$ with $J+v_n\subset\Gamma$. Pass to a subsequence with $v_n/|v_n|\to e$.

For every point $x$ in the relative interior of $J$, choose a compact subarc $J'$ in that interior with $x$ in its own interior. For all sufficiently large $n$, each point of $J'$ can be shifted both by $v_n$ and by $-v_n$ and stay in $J$. For the forward shift this follows from the positive distance to the complement of the interior of $J$ in the curve. For the reverse shift, work in a parameter interval slightly larger than $J$. The translated arc stays in this interval and its endpoints converge in parameter to those of $J$ by continuity of the inverse embedding. It therefore covers $J'$. Choose a small ball around $x$ meeting the curve only in $J'$. Iterate either shift while the points remain in that ball. Passing to the limit with integer step counts approximating each fixed distance gives a two-sided segment in the curve through $x$ parallel to $e$. A two-sided subsegment about its interior point is relatively open there in the Jordan curve, by the interval parametrization. Thus projection perpendicular to $e$ is locally constant on the interior of $J$. It is constant by connectedness, contradicting the choice of $J$.

For any nonstraight component of $A_q$, one can choose a nonstraight closed subarc with rational parameter endpoints inside it. There are only countably many choices of subarc, and the argument just given supplies only finitely many translations for each. Taking their lengths gives the assertion.

In particular, on the segment joining the selected starts one may trim to the last actual start before the predicted corner and the first after it. Both exist by compactness. The remaining open interval has no starts for that $q$. The same construction works if we retain only the specified short or reverse gap type, using the uniform short-gap bound for all sufficiently small $r$. **Crossing this interval by direct interpolation fails.** Any proof by varying the vector must account for how these distinct components move.

### Separation persists over an open sector

Under square exclusion, inside **any** open interval of sufficiently small positive lengths there is an open annular sector of vectors on which at least four components of $A_q$ persist. Three have one gap type and one has the other. Two components of the split type are witnessed by the original winding family in fixed disjoint start windows. The family can depend on the radius. This is a paper argument.

**First fix the radius.** Over the directions attained by $S$, enlarge each pair of starts to the product of the two components of $A_q$ containing them. Take the union of these products with their vector coordinate, and call this graph $R$. It is compact by taking Hausdorff limits of the two components and limits of the original pairs. Each limiting continuum meets the corresponding limiting start. It is connected because every added product meets the connected original graph. A fiber is connected exactly when neither role splits there. In this case it is a product of arcs or points. The signed phase extends to $R$ by the same formula, since a zero would give a square.

The directions with disconnected fibers must contain an open interval. To see this, first suppose the attained directions form a proper interval and connected fibers are dense. The inverse image of every closed subinterval with connected endpoint fibers is connected. Indeed any separation would extend to all of $R$ by attaching the two outside pieces to the respective parts containing the end fibers. At an outer endpoint of the whole interval there is no outside piece to attach, so its fiber need not be assumed connected. Shrinking such intervals to each point gives connected fibers everywhere. The phase then lifts by [the local extension and pasting argument](opposite-arcs.md), a contradiction. A single attained direction is excluded by the same argument.

For a full circle suppose again that connected fibers are dense. If all are connected, the support-height proof in §5 of the earlier note rules this out, using the original diagonal winding on $S$. Otherwise choose a disconnected fiber. Separate its two compact parts by disjoint open sets. By compactness, over a short closed arc about the chosen direction all fibers lie in their union. Choose the endpoints with connected fibers. The two resulting closed parts of the inverse image must each meet an endpoint fiber. A part missing both would disconnect $R$. Each therefore contains one endpoint fiber, and each is connected, since any further separation would leave a piece meeting neither end. Their projections are closed intervals covering the arc, with no interval of overlap by density. Thus they meet in projection only at the chosen direction. Cut the target circle there, assigning the two parts to opposite ends. This gives a continuous map of the same connected graph onto an interval, with connected fibers at its ends by the interval shrinking argument and a dense set of connected fibers. Each end fiber is a product of arcs or points, since it is connected and contains every added product meeting it. The phase would lift again.

**Make the separation uniform.** Two distinct components of starts can be separated on the parameter circle by two rational cuts whose translated points miss the curve. Choose disjoint closed rational windows for the two starts in the two complementary intervals, and a strictly positive rational lower bound on both miss distances. For a fixed role, windows, cuts and bound, existence of the two original witnesses is closed in direction by compactness. These countably many tests cover an open interval. Baire's theorem gives a smaller closed angle interval of positive length with rational endpoints on which one test works.

Apply Baire again over a closed interval of positive radii inside the prescribed open interval. For each such test and angle interval, require some compact connected original family satisfying it throughout that angle interval. Require the two short gaps to have sum at most half a turn and the original diagonal phase to have no lift. This condition is closed in radius. Indeed take a Hausdorff limit of families of ordered parallelograms. At positive length the two chord gaps stay positive, and the other two gaps cannot vanish by parallelogram matching and the half-turn bound. The limit is compact and connected. A phase lift on it would extend to a neighborhood by real extension followed by a principal-argument correction, contradicting nonliftability on the approximating sets. The witnesses for each fixed direction pass to the limit. Thus one test and angle interval work over a whole interval of lengths. This gives a sector with a fixed split role.

**Force one more component.** Let $f_q(s)$ be signed distance from $\gamma(s)+q$ to the curve, positive inside. For a dense set of vectors every zero is approached by both signs. Indeed, for each rational closed parameter interval exclude the boundary of the closed set of vectors with $f_q\ge0$ on that interval, and likewise for $f_q\le0$. A zero on an interval of one weak sign puts the vector on the excluded boundary, since arbitrarily small changes of the vector can move that point to either side. Baire gives the assertion. Choose such a vector in the sector.

For short forward chords the degree of $(s,h)\mapsto\gamma(s+h)-\gamma(s)-q$ on the parameter cylinder $0\le h\le1/2$ is odd. The lower boundary is constant, and the upper boundary has the winding of the antipodal chord for small $|q|$. This winding is odd by sign reversal after a half turn. The same holds for the other type using $1/2\le h\le1$. If the split type had only two starts they would be isolated crossings, each of local degree of absolute value one. To check this last assertion isolate a start in a small interval and allow the second parameter to range over the entire circle. There is only one root there, since the opposite type is compact and disjoint in start parameter and the translated endpoint is unique. The degree is the difference of the winding numbers of the Jordan curve about the two endpoint translations, up to sign. Its absolute value is one by the change of side. Two such local degrees cannot add to an odd integer.

Hence at least three starts of the split type exist and at least one of the other type. Take four disjoint small windows with opposite strict signs at their endpoints, using the two-sided sign property. The signs persist in a smaller open sector, and the chord types stay fixed there by compactness and the gap bound. No component can connect two windows across their nonzero endpoints. This proves the sector statement. It supplies repeated genuine starts, without claiming that their differences include the required quarter-turn vector.

## 4. A consequence even when the base turns all the way around

Here is a paper improvement of the earlier three-placement average. It allows additional actual chords. It does not give the shared base in §1.

Orient the curve positively. Choose a closed disk of radius $\rho$ centered at $c$ inside the domain. For each sufficiently small vector $q$ put $n=iq/|q|$. There is a forward $+q$ chord below the line of $n$-height $n\cdot c-\rho/2$, and a forward $-q$ chord above the line at $n\cdot c+\rho/2$.

For the lower chord, take a continuous argument of the curve around $c-\rho n/2$ in the frame of $q$. It gains a full turn per period. Between a last visit to angle $\pi$ and the subsequent first visit to $2\pi$ there is an arc strictly below the line except at its ends. These run left to right with separation at least $\rho$. On the parameter triangle $s\le t$ of the arc $A$, the map $A(t)-A(s)$ traces a path from zero to the endpoint displacement below the real axis, returns above it, and is zero on the third side. This winds once up to sign around the prescribed positive length $r<\rho$, giving a chord. Reverse the normal and the directed axis for the upper chord. The two subarcs of the curve lie on opposite sides of a strip of width $\rho$, so their chord endpoints occur in the required cyclic order. The gaps are uniformly short for small $r$ by inverse continuity, since neither complementary arc can have small diameter.

Adjoin all such distant placements to $S$ using closed height inequalities, length $r$, parallelogram matching and short gaps. This is compact, and their signed errors satisfy
$$
 \operatorname{Im}((Y-X-aq)\overline q)\le -r(\rho-r)<0.
$$
If every fixed-vector error hull excluded zero, choose a strict separating normal locally over each attained $q$. The strict test persists by compactness, and a partition of unity combines the normals into a nonzero continuous one, which we normalize. The distant pair at each vector prevents this normal from being $+i$. Thus it has an argument even on the whole circle. The signed error divided by that normal is in the right half-plane, lifting $F$ on $S$, a contradiction.

Consequently **at most three actual pairs at one physical vector always suffice for the convex average** $\sum\lambda_j p_j=aq$. This uses planar affine dependence to remove any further terms. At least one pair is from $S$. Convex averaging can still leave $A_q$.

## 5. Keep both diagonal equations throughout a connected family

This section gives a separate **paper proof**. It starts with the two actual chords that coincide in vector on the parallelogram set. It allows the second vector to vary through a controlled family of translations. This bypasses the invalid assumption of a path inside a disconnected $A_q$.

Set
$$
 k=W-X,\quad A=W-Y,\quad B=X-Z,\quad
 D=X+Z-Y-W=q-k,\quad A-B=q+k,
$$
$$
 U=-\operatorname{Re}(A\overline B)+\tfrac i2(|B|^2-|A|^2).
$$
On ordered distinct marks $U=0$ gives equal perpendicular diagonals. Their midpoints differ by $D/2$. A square is exactly $U=D=0$. On $U=0$ put $\tau=D/(A-B)$. The denominator is nonzero.

**Fixed-size statement.** Under square exclusion, for every sufficiently small fixed $r>0$ there is a compact connected family of ordered quadruples with $|q|=r$, all six distances bounded below by a positive number, and $U=0$ throughout. In this family one of the two projected midpoint differences changes sign and vanishes, while the other keeps a strict sign. There is such a family with $|k|<r$ throughout, and another with $|k|>r$ throughout. They need not meet.

### A path of translation ratios

Use $y\in\mathbb R/\mathbb Z$ for the initial parameter of $Y$. Use the four nonnegative successive gaps $\alpha,\beta,\delta,\epsilon$ from $Y$ around the four marks, with sum one. Restrict to $\alpha+\delta\le1/2$. This is an oriented compact four-dimensional parameter domain with boundary. Use $b$ to denote its points, including those on its boundary.

Suppose $h_t(b)$ is any continuous complex-valued function with $h_0=1$, $h_1=-1$, $|h_t|\le L$, and $h_t\notin\{0,i,-i\}$ on the whole parameter domain. Take $L\ge1$. Then at some $0<t<1$ there must be an ordered configuration satisfying
$$
 E_t=k-h_t q=0,\qquad |q|=r,\qquad U=0. \tag{2}
$$
Here $r$ can be chosen arbitrarily in a sufficiently small positive interval depending only on the embedding and $L$.

To prove this, choose $r$ so that $Lr$ is smaller than the minimum chord length at forward gaps in $[1/4,1/2]$. On the compact locus $E_t=0$, $|q|=r$, both $\alpha$ and $\delta$ are positive and less than $1/4$. Thus the only remaining boundary faces are $X=Y$ and $W=Z$. They cannot occur together. On them the values of $U/r^2$ are respectively
$$
 \operatorname{Re}h_t+\tfrac i2(1-|h_t|^2),\qquad
 \operatorname{Re}h_t-\tfrac i2(1-|h_t|^2).
$$
These never vanish. At $t=1$ we have $A=B\ne0$ and $U<0$. At $t=0$ a zero of $U$ on this locus would give a square.

If (2) failed, the phase $\phi=U/|U|$ would be defined near the whole constrained locus. On each of the two faces use the displayed formula, evaluated even away from the constrained locus, to lift the argument of its *negative* normalized value backward along $t$ from angle zero at $t=1$. The covering homotopy property of the exponential gives continuous lifts also for placement-dependent $h_t$. On the constrained parts of these two faces the lifts paste with zero on the constrained terminal slice. These pieces are closed and the faces are disjoint there. Extend the resulting real function to the entire parameter product by Tietze extension, obtaining $g$.

The local oriented degree of
$$
 (E_t,\ |q|-r,\ \phi e^{-ig})
 \quad\text{at}\quad (0,0,1)\in\mathbb C\times\mathbb R\times S^1
$$
is constant. All preimages lie on the compact constrained locus where the phase is defined, and the last coordinate is $-1$ on its boundary faces. Equivalently use excision in the open set $U\ne0$ and homotopy invariance for a compact preimage disjoint from the parameter boundary. The terminal degree is zero. At $t=0$ there are no constrained points on the boundary, so the real correction can be removed by a homotopy. The initial degree is nonzero, as checked next.

### Check of the initial degree

When $E_0=0$ and $0<\alpha+\delta<1$, none of the gaps vanishes. For example, $Y=Z$ forces $W=X$ and hence $\alpha+\delta=0$, while $Z=W$ forces $X=Y$ and hence $\alpha+\delta=1$. The other cases are cyclic. On these interior roots $U$ is nonzero under square exclusion.

Replace $|q|-r$ by $\alpha+\delta-1/4$ by straight interpolation. On $E_0=0$ the two readings are strictly negative at spacing zero and strictly positive at spacing $1/2$. The zero set stays in a compact interior band. Enlarge the domain to spacing at most $3/4$ and move the new level to $1/2$. Slicing by this regular coordinate reduces the initial degree up to overall sign to the degree of $(E_0,\phi)$ on the solid torus with coordinates $(y,\alpha,\beta)\in S^1\times[0,1/2]^2$ and $\delta=1/2-\alpha$, $\epsilon=1/2-\beta$.

Cyclic relabeling acts freely and preserves orientation there. On the gap square it sends $(\alpha,\beta)$ to $(\beta,1/2-\alpha)$, while $y$ advances by $\alpha$. It negates both $E_0$ and $U$. Perturb $E_0$ slightly and equivariantly to a smooth map transverse to zero near its compact interior zero set. This is ordinary transverse approximation of the associated real two-plane bundle section on the free finite-group quotient, pulled back and kept away from the boundary. Choose the change small enough that all new zeros stay in $U\ne0$ and off the boundary. There is no smoothness requirement on the original embedding. The resulting oriented union of circles carries the degree being computed as the total winding of $\phi$.

Let $m$ be the mean of the four successive real parameter lifts modulo one. Cyclic relabeling adds $1/4$ to $m$. Thus $\phi\exp(-4\pi i m)$ descends to the quotient of the zero circles. Its total winding is a multiple of four, since the action preserves their orientation. The total winding of $m$ is odd. Indeed $m$ is homotopic to $y$ by subtracting a continuous function of the gaps. The degree over $y$ equals the winding of the boundary of a gap square under $E_0$, up to sign. At fixed $y$ let $J(s)=\gamma(s+1/2)-\gamma(s)$. Two edges give constants. The other two traverse $J(y+\alpha)$ and $-J(y+\beta)$ in decreasing order of the free parameter, together traversing the antipodal chord once backward. Since $J(s+1/2)=-J(s)$ and $J$ never vanishes, this winding is odd. Small perturbations preserve the boundary winding. Hence the total winding of $\phi$ is $2$ modulo $4$. This proves (2).

### One exact midpoint coordinate

Take a closed interval $J$ inside an open quadrant and a continuous angle request $\theta$ with values in $J$. Use
$$
 h_t=\frac{1-t-te^{i\theta}}{1-t+te^{i\theta}} .
$$
The denominator stays nonzero and the three forbidden ratios are avoided. There is a common bound $L$ by compactness of $[0,1]\times J$. At each solution of (2),
$$
 \tau=\frac{1-h_t}{1+h_t}=\frac{t}{1-t} e^{i\theta}.
$$
The sign of $\operatorname{Re}\tau$ distinguishes $|k|<r$ from $|k|>r$, since $\operatorname{Re}((q-k)\overline{(q+k)})=r^2-|k|^2$.

Keep all solutions for some $t$ and some angle in $J$. This compact projection avoids both endpoint slices and all collisions. Every continuous request on the parameter domain has a witness there. A minimal compact subset retaining this property is connected by the same pasting argument as in [the earlier proof](opposite-arcs.md). Indeed, two disjoint compact parts with failing requests could be assigned those requests simultaneously using a continuous scalar cutoff and convexity of $J$. Project to the actual marks. The result is compact, connected and covers every angle in $J$. All pair distances have a common positive minimum. Throughout this set either $B=iA$ or $B=-iA$ with one fixed choice, since $A\ne0$.

Write $\tau=j+ik$. In the next table only, $k$ denotes the imaginary coordinate of $\tau$. Normalize the two projections by $|A|^2$.

| Diagonal orientation | $D\cdot A/\lvert A\rvert^2$ | $D\cdot B/\lvert A\rvert^2$ |
|---|---|---|
| $B=iA$ | $j+k$ | $k-j$ |
| $B=-iA$ | $j-k$ | $-(j+k)$ |

Choose $J=[\pi/8,3\pi/8]$. One projection has a strict sign there and the other crosses zero at $\pi/4$. At that angle $D$ is a multiple of $A$ or $B$, so one diagonal's supporting line passes through the midpoint of the other. This does not assert that the intersection lies inside both segments. Choosing $J=[5\pi/8,7\pi/8]$ yields the other strict length comparison and a projected zero at $3\pi/4$. This proves the fixed-size statement.

The formula also identifies the exact obstacle. The surviving absolute normalized projection at either zero is $\sqrt2\,|\tau|$. A family may cover the entire requested angular interval with $|\tau|$ bounded away from zero. Connectedness of the angular passage does not force its radius to vanish.

### A whole interval of sizes with one projection identically zero

The argument also gives a **positive-size alternative for every Jordan curve**. Fix a parametrization of period one and define
$$
 m_*=\min_{y,\,1/4\le u\le3/4}|\gamma(y+u)-\gamma(y)|>0 .
$$
For any $0<r_0<m_*$, either the curve contains a square of side at least $r_0$, or there is a single compact connected family of cyclically ordered quadruples with all of the following properties.

- The actual diagonals are equal and perpendicular throughout.
- The same diagonal line passes through the midpoint of the other diagonal throughout. The other projected error has one strict sign.
- $|q|\ge r_0$ everywhere. Its values include **every length in $[r_0,m_*]$**. A member has $\alpha+\delta=1/2$.
- All six distances have one strictly positive lower bound on this family.

The bound $m_*$ depends on the parametrized curve. No limit as $r_0$ tends to zero is needed. Here is the proof.

Suppose there is no square of side at least $r_0$. Use $s=\alpha+\delta\le3/4$ as domain restriction, and take the path above with the **fixed** angle $\pi/4$. Thus $0<|h_t|\le1$ with strict upper inequality for interior $t$. In place of $|q|-r$ use
$$
 P_\lambda(b)=(1-\lambda(b))(|q|-r_0)+\lambda(b)(s-1/2)
$$
for any continuous request $\lambda$ on the domain with values in $[0,1]$.

On $E_t=0$ with $s\ge1/2$, one of $\alpha,\delta$ lies in $[1/4,3/4]$, so $|q|\ge|k|$ implies $|q|\ge m_*$. Thus $P_\lambda>0$ there if $s>1/2$. At $s=0$ it is strictly negative. At a joint zero of $E_t,P_\lambda$ we have $0<s\le1/2$ and $|q|\ge r_0$. Indeed for $s<1/2$ the second term cannot cancel a strictly negative first reading. Both chord gaps are positive. The same two collision faces and the same terminal phase calculation apply, now dividing by $|q|^2$. At $t=0$ any zero of $U$ under these constraints would be a square of side at least $r_0$.

If there were no joint zero with $U=0$, apply the boundary correction and degree argument above. To compute the initial degree, deform $\lambda$ linearly to the constant one. The same bounds apply throughout, so only squares of side at least $r_0$ could obstruct this step. The resulting level is exactly $s=1/2$, where the degree is $2$ modulo $4$. The terminal degree is zero. Hence every request has a witness.

Keep the compact set of $(b,t)$ satisfying $E_t=U=0$ and $P_c(b)=0$ for some constant $c\in[0,1]$. It misses both time endpoints and all collisions. At a witness, $1+h_t\ne0$, and $\tau$ determines $t$ uniquely via $|\tau|=t/(1-t)$. Thus projection to $b$ loses no information. Every continuous interval-valued request on this projected compact set extends to the whole domain by Tietze. Apply the minimal compact set argument to the requests $\lambda$ on the projected set. The resulting connected set meets $|q|=r_0$ by the constant zero request and $s=1/2$ by the constant one request. At the latter member $|q|\ge m_*$. Connectedness gives every intermediate length, and compactness gives the common separation bound. The fixed ray and constant choice of diagonal orientation give the same zero projection everywhere by the table.

This keeps three real equations exact together while the physical size varies. The remaining signed projection is nonzero on this entire family. A sign change would have to come from an additional argument beyond this ray.

## 6. A check and the next target

Take $Y=(-1,0)$, $Z=(2/5,-1)$, $W=(1,0)$ and $X=(2/5,1)$. The two diagonals have length two and are perpendicular. Their intersection is the midpoint of $ZX$, but is $2/5$ away from the midpoint of $YW$. Here $\tau=(1+i)/5$. These are four genuine marks of the polygon through them. This calculation illustrates the bisection statement at one placement. It makes no claim about square exclusion elsewhere.

The next objective on the diagonal family is to keep the first projected error identically zero while changing the sign of the other, with fixed labels and positive separation. Simply swapping the labels to change a sign would not prove this. On the original family the corresponding target is to make one predicted start an actual member of $A_q$. Neither the placement average nor the one-coordinate result proves that step.

**Verification.** The [audit](../scripts/lean/ContactChecks.lean) checks the three strengthened spacing theorems in [PhysicalLevel](../SquarePeg/PhysicalLevel.lean) and [ContactTurn](../SquarePeg/ContactTurn.lean) and the eighteen theorems of [ChordSplit](../SquarePeg/ChordSplit.lean). The scalar comparison, connected relative phase, shared-base alternative and projection identities are formalized. The countability and open-sector arguments, distant chord argument and the degree proof of the diagonal family are on paper. In particular `one_bisection` is a geometry lemma with hypotheses. The existence proof for those hypotheses in §5 is separate.

Four assignments combined the planned research roles. The lead derived the paired phase proof, recombination, translation countability and Lean integration. The chord assignment proved persistent separation over sectors and gave another proof of a two-placement average. The rigidity assignment supplied the distant chords, and the filling assignment developed the path degree argument. The proof uses no generic simplicity assumption on translation intersections.
