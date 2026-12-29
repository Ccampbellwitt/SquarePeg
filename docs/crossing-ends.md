# Endpoint restrictions on global exact triangle families

Paper argument, December 28, 2026. Uses [protected transfers](protected-transfers.md) §§1–7. No supporting corners, regularity, or other geometric hypotheses are used.

## 1. Statements

Assume a square-free Jordan parametrization $\gamma:\mathbb R/\mathbb Z\to\mathbb C$. Write a genuine right-isosceles triangle as
$$
 X-Y=i(Z-Y),\qquad W=X+Z-Y.
$$
The geometric order of the square is $X,Y,Z,W$. The marks $X,Y,Z$ lie on the curve. Its **sign** is the sign of $\rho(W)$, where signed distance is positive inside. Its **order** $\sigma$ is positive or negative according as $X,Y,Z$ occur in that cyclic order or the reverse on the parametrized curve. The sign and order are constant on connected families.

For an ordered pair $I,J$ of distinct marks, write $h_{IJ}$ for the forward parameter gap in the original parametrization. A **crossing** of $XY$ is an increasing union $K$ of compact connected sets of exact triangles on which $h_{XY}$ ranges over $(0,1)$. A crossing of $YZ$ is defined in the same way. The two **landing sets** of a crossing are the sets of all limiting parameters of its marks as its prescribed gap tends to 0 and to 1, respectively. The three marks converge together whenever one pair coalesces. These two sets are compact and nonempty. The gap need not move monotonically.

There are crossings for both legs and both signs. This is the exact crossing argument of protected transfers §7, applied to the four rays of the nonzero side test. Its generator degree is odd by [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340). One can rotate the target to work in a quadrant adjacent to any required ray.

**Finite set theorem.** Choose a crossing of each leg of one sign. In each crossing choose one landing parameter at each end, arbitrarily. Denote the resulting set of at most four parameters by $S$. For **every** crossing of **either** leg of the opposite sign, at least one of its two landing sets is contained in $S$.

If a single crossing of the first sign has two chosen limits at which the respective long gaps are $XY$ and $YZ$ in the triangle's cyclic order, its two chosen parameters alone suffice for $S$. The definitions of long gaps and the endpoint choices are made precise in §2.

**Arc coverage.** Each crossing with its two chosen limits determines complementary open parameter arcs. On one arc two specified vertices each visit the full arc, and the third vertex visits the full complementary arc. At any prescribed point of the repeated arc there is a compact connected subfamily straddling it, from equality at the first repeated vertex to equality at the second. Side length and distance of $W$ from the curve have positive minima on this subfamily. The exact roles are in §5. One arc can be empty, in which case the other is a once-punctured circle.

The finite set conclusion concerns the entire set of accumulation points at one end, even when no continuous choice of exact triangles is known. It gives no lower bound for the side length at a common limiting parameter.

## 2. Lifts and choices of ends

Use the parameter direction $\sigma$ of a given crossing, so there are real lifts with
$$
 x<y<z<x+1.
$$
Here $X=\gamma(\sigma x)$ and similarly for the other vertices. Put $g_A=y-x$, $g_B=z-y$, $g_C=x+1-z$. We name the limits $A,B,C$ according as $g_A,g_B,g_C$ tends to 1. Any limiting triple with a vanishing gap has all three marks equal, so exactly one gap is 1. The possible triples of real lifts are
$$
 A(a)=(a,a+1,a+1),\qquad
 B(b)=(b,b,b+1),\qquad C(c)=(c,c,c).
$$
The actual landing parameters are $\sigma a,\sigma b,\sigma c$ modulo one. Thus an $XY$ crossing supplies $A$ and either $B$ or $C$. A $YZ$ crossing supplies $B$ and either $A$ or $C$. If a chosen landing parameter arises by more than one label, choose a sequence and pass to a single label.

**Bounded lifts on the entire crossing.** Write $D=S^1\times(0,1)$ for the ordered-pair cylinder, with coordinate $u$ of the first mark and gap $h$. Its side predictions are $P=I+i(J-I),Q=J+i(J-I)$. The normalized phase $f$ of $(\rho(P),\rho(Q))$ has nonzero degree $m$ on a generator. Consequently
$$
 f(u,h)=\exp(2\pi i(mu+r(u,h)))
$$
for continuous real $r$, by the lifting criterion applied after division by the degree-$m$ factor. On the $XY$ image of $K$ the phase is a constant $\exp(2\pi i\theta)$, since $(P,Q)=(W,Z)$. The difference $u-(\theta-r)/m$ modulo one takes only finitely many values and is constant by connectedness. This gives a continuous real lift of $u$ on $K$, hence of $x$ and of $y,z$ by the gap formulas.

The lift is bounded. Protected transfers §§5–6 give a path in the open first quadrant of the side test, tending to single parameters at the two ends of the cylinder. With these endpoints adjoined, lift it to a compact path joining the horizontal edges of the closed strip. The lifted $XY$ image is disjoint from every integer translate of this path. It cannot have points strictly to the left and right of the whole path, since a compact connected piece contains any two chosen points and would have to meet the path. This is the planar crossing lemma in a rectangle. Equivalently, approximate the compact connected piece inside an open neighborhood disjoint from the path by a connecting polygonal path and use planar separation. Applying this to translates on either side of a fixed point bounds the lifted image.

Thus every chosen sequence approaching an end admits a subsequence tending to a finite real triple in the table. Independent choices at the two ends use the same lift on $K$.

## 3. Access to specified limiting triples

We will use all four ordered-pair images
$$
 XY,\quad YZ,\quad XZ,\quad ZX.
$$
The first two use the side chart. The last two use a separate copy of $D$, the diagonal chart. For a diagonal $I,J$ its two predictions are
$$
 \tfrac{1+i}{2}I+\tfrac{1-i}{2}J,\qquad
 \tfrac{1-i}{2}I+\tfrac{1+i}{2}J.
$$
For $XZ$ these are $Y,W$, and reversing the diagonal exchanges them. The corresponding side predictions for $XY,YZ$ are $(W,Z),(X,W)$. In either cylinder the two images belonging to a given sign lie on two distinct ray preimages. The images for opposite signs use the other two rays. All four preimages are relatively closed and disjoint in the open cylinder by square exclusion. Give them pairwise disjoint open neighborhoods, separately for each cylinder. This separation is required only in the open cylinder.

**Access lemma.** In the open space of lifted triples $x<y<z<x+1$, choose an open neighborhood $U$ of the relative closure of the lifted $K$. Each of its chosen limiting triples can be approached by a continuous path in $U$ starting at a fixed point of $K$. In particular one may join two such limits through $U$, keeping every interior time in $U$. We take $U$ to impose the four open image conditions just described. The paths may then be compared in both charts at once. They need not themselves consist of exact roots.

Here is the proof. Set $\tau=1-\max(g_A,g_B,g_C)$. It vanishes precisely at the three types of collapsed ends. At small $\tau$ every connected subset of exact roots lies at one label and in an arbitrarily short common arc of parameters, uniformly as $\tau$ decreases. This is the disk barrier of protected transfers §6. Its proof also covers either missing sign and either order, since the middle mark of a right-isosceles triangle has angle at most $\pi/2$ and the argument uses only the three genuine vertices. Since $x$ is a continuous real lift, on any such connected subset its real range is arbitrarily short.

Fix a limit $L$ with $x$ coordinate $a_0$ and a sequence $v_n\in K$ tending to it in the lifted space. Choose $t_j\downarrow0$ less than $1/4$, with the real range bound $2^{-j-2}$ on connected exact sets in $\tau\le t_j$. Use the nested neighborhoods
$$
 U_j=U\cap\{\tau<t_j,\ \text{label of }L,\ |x-a_0|<2^{-j}\},
$$
where the label means the index of the largest gap. For large $n$, join $v_n$ and a fixed point of $K$ with $\tau>t_j$ in one compact connected member of the exhaustion. Its intersection with $\tau\le t_j/2$ has a component containing $v_n$ that meets $\tau=t_j/2$. Indeed otherwise a clopen neighborhood of that component in the compact intersection would avoid the level and disconnect the original continuum. We may take all $t_j$ below the value at the fixed point.

This component lies in $U_j$ and its level point has $|x-a_0|\le 2^{-j-1}$ for sufficiently large $n$. The possible level points lie in a compact subset of $U_j$, obtained by imposing these closed restrictions on the closure of the bounded lifted $K$. No further boundary of the triple space can arise at fixed positive $\tau$ by injectivity and the triangle equations. Hence only finitely many components of $U_j$ can contain such $v_n$, since the components of an open Euclidean set are open. Pass to nested infinite subsequences lying in one component for each $j$. Joining successive diagonal choices within the corresponding open components gives a path tending to $L$. A path to the fixed starting point exists in $U$ by connectedness of $K$. This proves the lemma.

## 4. Paths in the two cylinders

For a fixed comparison choose the same direction of parameter on both charts. Reversing that direction replaces $(u,h)$ by $(-u,1-h)$ and interchanges the two horizontal boundary circles, called the lower and upper rims. For the following table first use the crossing's own order $\sigma$. A spanning path is listed by the real first-mark coordinates of its lower and upper endpoints, in that order. A return path has both ends on one rim.

| Ends chosen | Two spanning paths in one chart | Other paths |
|---|---|---|
| $A(a),B(b)$ | Side $XY(b,a)$ and $YZ(a+1,b)$ | Diagonal $ZX$ returns on the lower rim at $a+1,b+1$, and $XZ$ on the upper at $a,b$ |
| $A(a),C(c)$ | Diagonal $XZ(c,a)$ and $ZX(a+1,c)$ | Side $XY(c,a)$ spans, $YZ$ returns on the lower rim at $a+1,c$ |
| $B(b),C(d)$ | Diagonal $XZ(d,b)$ and $ZX(b+1,d)$ | Side $YZ(d,b)$ spans, $XY$ returns on the lower rim at $b,d$ |

This follows by substituting the three limit triples of §2. In the reverse ordered diagonal $ZX$ the second coordinate in the real lift is $x+1$. The chart paths come from the same triple path of §3. The two rays of each chart remain separated throughout.

We use four elementary consequences of planar separation.

1. If two spanning paths in the closed strip are disjoint in its interior and otherwise meet the boundary only at their endpoints, the weak left-to-right orders at the two rims agree. The same holds after any integer translations of lifts of two paths disjoint in the open cylinder. In particular the real spans in the three rows satisfy respectively
   $$
   0\le b-a\le1,\qquad 0\le c-a\le1,\qquad 0\le d-b\le1.
   $$
   Indeed the two displayed spanning paths have endpoints $(v,u),(u+1,v)$, so $(v-u-1)(u-v)\ge0$.
2. For disjoint paths spanning the cylinder with pairwise different endpoints on each rim, the cyclic orders of the two endpoint lists agree. This follows by comparing lifts and their integer translates. Two spanning paths interchanging distinct parameters $u,v$ therefore require any third spanning path with endpoints off $u,v$ to have its two ends on opposite complementary arcs of $u,v$. If the interchanged parameters coincide modulo one, the two lifts in the table can be translated to start together with upper coordinates differing by one. A third disjoint spanning path cannot have both endpoints off that parameter. Indeed place its lower lift strictly between consecutive copies of the common start. Its upper lift must be between consecutive copies of both upper endpoints, forcing equality modulo one.
3. Two disjoint paths returning on the same rim cannot have four distinct alternating endpoints. Fill the opposite boundary with a disk and use planar separation. This argument applies to continuous paths by taking disjoint thin neighborhoods and polygonal approximations with the same endpoints.
4. A return joining $u,v$ on one horizontal boundary of the lifted strip blocks every path from a point strictly between $u,v$ on that boundary to the opposite boundary. This is again the rectangle crossing lemma. In particular two spanning paths whose endpoints on that rim alternate with a return's endpoints cannot both miss the return, whatever lift of the return occurs.

## 5. The exact marked arcs

Use the following table in the crossing's order $\sigma$ and the real lifts of §2.

| Chosen ends | Repeated arc | Ordered repeated coordinates | Complementary arc and third mark |
|---|---|---|---|
| $A(a),B(b)$ | $(a,b)$ | $z-1<x$ | $(b,a+1)$, $Y$ |
| $A(a),C(c)$ | $(c,a+1)$ | $y<z$ | $(a,c)$, $X$ |
| $B(b),C(d)$ | $(b,d)$ | $x<y$ | $(d,b+1)$, $Z$ |

All lengths lie in $[0,1]$ by §4. At the chosen limiting triples the two repeated real coordinates coalesce at the two respective endpoints of the repeated arc. The third coordinate has the two complementary limits, up to an integer shift. Connectedness of the exact $K$ gives the stated coverage.

For a prescribed $s$ in the repeated arc, write $l<r$ for its ordered coordinates. A compact connected set of the exhaustion contains one point with $r<s$ and one with $l>s$. Restrict $(s-l)/(r-l)$ to $[0,1]$ and take a compact connected crossing there by compact separation as in protected transfers §7. This proves the straddling assertion for genuine roots, with positive minima by compactness. No lifts of approximate paths enter the marked-arc conclusion except to establish the bounds in §4.

## 6. Proof of the finite set theorem

Call the first row of §4 direct and the other rows indirect. All comparisons below are between opposite signs unless stated otherwise. They therefore use disjoint chart neighborhoods as in §3. We say two choices are disjoint at the boundary when their two sets of chosen parameters are disjoint, allowing repetitions within one choice.

**A direct choice meets every opposite choice at the boundary.** Otherwise the side interchange of the direct choice and a spanning side path of the other choice force the two pairs to alternate by §4(2), including the exclusion of coincident endpoints. For another direct choice the diagonal returns on the same rim contradict §4(3). For an indirect choice its side return contradicts §4(4) applied to the two direct side paths.

**Two indirect choices of the same order meet at the boundary.** If disjoint there, their diagonal interchanges force alternation. Both side returns use the same rim, contradicting §4(3).

**Two indirect choices of different leg types and the same order together meet every opposite-sign choice.** Write their endpoints as $A(a),C(c)$ and $B(b),C(d)$. The only remaining case is an opposite-sign indirect choice of opposite order. Use the shared order of the first two choices for both charts. The third side spanning path goes from a lower endpoint $u$ to an upper endpoint $v$. Its side return joins $u,v$ on the upper rim. Assume its boundary pair misses both of the first two pairs.

Each first pair alternates with $u,v$ by the diagonal interchanges. The two lower returns in the table block the intervals between $c,a+1$ and $b,d$ respectively. By §4(4), $u$ lies on the open arc $(a,c)$ and on the open arc $(d,b)$ modulo one. Cutting the circle at $u=0$, alternation then gives
$$
 0<c<v<a<1,\qquad 0<b<v<d<1
$$
for representatives in that cut. In particular $a,b$ lie on opposite sides of $u,v$. They are the two upper endpoints of the first two side spanning paths. The third upper return blocks one of these paths by §4(4), a contradiction. This argument has made no disjointness assumption between the two same-sign choices.

Now choose the two crossings and their parameters defining $S$ in §1. A direct choice suffices alone. Otherwise we have one $A,C$ and one $B,C$ choice. Any opposite-sign direct choice meets them at the boundary. An opposite-sign indirect choice either has the same order as one of them, or has opposite order to both. The last two arguments cover these cases. Thus **every independently chosen pair of landing parameters of any opposite-sign crossing meets $S$**. If each of its two landing sets contained a point outside $S$, choosing both would contradict this statement. This proves the theorem.

## 7. Scope

One may exchange the two missing signs throughout. In particular a fixed finite set controls one end of every global crossing of the opposite sign, regardless of the crossing's cyclic order. The result concerns crossings of full ordered leg gaps. A family over only small physical scales need not be such a crossing. Common terminal parameters do not imply a common nondegenerate root. The remaining obstruction is compatible with opposite signs approaching the same point while all four vertices merge.
