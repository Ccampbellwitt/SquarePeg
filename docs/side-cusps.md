# Two continuous graphs at a possible second collapse

This extends [the side continuation](side-passage.md), §5. In a positively oriented orthonormal chart at a proposed second point $Z=0$, suppose the entire local boundary consists of two continuous graphs
$$
 y=L(x),\quad y=U(x),\qquad 0\le x\le a,\qquad
 L(0)=U(0)=0,\quad L(x)<U(x)\quad (x>0).
$$
The description is local, so we can restrict to a smaller rectangle at will. No limiting slopes or limiting directions are assumed. If the domain lies between the graphs, the upward segment at each upper point and the downward segment at each lower point give the two sequences of §5. We prove that the other possibility, **exterior between the graphs**, also excludes $Z$. This includes two arms leaving in exactly the same limiting direction.

## 1. A chart for both observer lifts

Keep the side notation and the angle labels $V_A=405$, $U_A=315$, $W_C=270$. Take all marks sufficiently close to zero. Each path needed to compute these turns can be kept in the graph chart, by using the image of a straight segment in the parametrizing disk. Its open part is in the interior and misses the observer. These statements are uniform as the configurations approach zero.

For a boundary observer $R$ use the following branch of the argument of $Y-R$ for domain points other than $R$.

| Position of $Y$ | Angle in degrees |
|---|---|
| $x_Y<x_R$ | $(90,270)$ |
| $x_Y>x_R$, on or above the upper graph | $(-90,90)$ |
| $x_Y>x_R$, on or below the lower graph | $(270,450)$ |
| $x_Y=x_R$ | 90 above the observer and 270 below |

These assignments are continuous. To the right the two portions are separated by the open exterior interval. At the vertical through $R$, a domain point strictly above $R$ can only be approached from the upper portion on the right, and a point below it only from the lower portion. This includes $R=Z$. Thus the differences along the short paths compute the original observer readings, with their integer turns.

## 2. The order and heights

At $A$ write $\alpha$ for the chart angle of $Q-A$. The reading $V_A=405$ means that $C-A$ has chart angle $\alpha+405$. The table forces $-90<\alpha<45$, with $Q$ right upper and $C$ right lower. At $C$ the point $A$ is strictly to the left. Subtracting $W_C=270$ from its angle puts $Q-C$ in $(-180,0)$. The chart only allows $(-90,0)$ there. In particular $x_Q>x_C$.

Now $Q-C=B-A$ and $Q-A=(1+i)(B-A)$, so $-45<\alpha<45$. The angle $\alpha+315$ at $A$ places $B$ on the lower graph strictly to the right. The two horizontal comparisons also give $y_B<y_A<y_C$ by the quarter turn. The lower graph is traversed toward decreasing $x$, since the domain is below it. If $x_B<x_C$, the lower subarc from $C$ to $B$ would omit $A$, contrary to cyclic order $B,C,A$. Equality would give $B=C$. Hence
$$
 0\le x_A<x_C<x_B,\qquad L(x_A)\le y_A< L(x_C),\qquad L(x_B)< L(x_C). \tag{1}
$$

## 3. Why the two projections cover a common initial interval

Take the compact crossings and low points of [§5](side-passage.md) with $A$ tending to $Z$. All other marks there tend to $Z$ as well. Cut out a fixed small open boundary arc around $Z$ inside the chart by two marks admitting positive-length exterior segments. Such marks are dense by the [nearest exterior disk argument](side-observers.md). Choose the arc small enough and then a fixed side $t>0$ small enough that the apex cannot hit the two cuts at sides at most $t$, and every triangle anchored in the arc at such sides has all required points and disk paths in the chart.

For each sufficiently late crossing, the component through its low point in $s\le t$ reaches $s=t$ by the clopen argument of §5. It keeps $A$ in that arc, so (1) holds throughout. At the upper face $x_C$ is bounded below by a fixed positive number. Otherwise $0\le x_A<x_C\to0$ would give $A,C\to Z$, contrary to $|A-C|=t$. The same bound holds for $x_B$. Both abscissas tend to zero at the low points. By connectedness, each projection therefore attains every value of some common interval $(0,r]$ across this sequence. The witnesses for a given value can be different.

With $x=x_C$, formula (1) supplies an earlier value $L(x_A)<L(x)$. With $x=x_B$, it supplies an earlier value $L(x_C)>L(x)$. On $[0,r]$ both a maximum and a minimum exist. Neither could occur at any positive argument, so both occur at zero. Constancy contradicts the strict inequalities.

Thus a return point cannot have this two-graph description. The [Lean file](../SquarePeg/SidePassage.lean) includes the height comparison and the compact extrema contradiction. The angle chart and the projection argument are on paper.
