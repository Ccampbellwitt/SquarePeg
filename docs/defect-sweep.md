# One family of equal perpendicular diagonals

**December 28, 2026.** The new Lean theorem applies to every continuous injective map from the circle into the plane. Either the image has a nondegenerate square, or it contains a compact connected family of distinct ordered quadruples with equal perpendicular diagonals realizing all of the shapes described below. The second alternative is still possible in the proof.

## Reading the geometry

Use curve order $A,B,D,C$. Normalize each configuration by taking $A=0$, $C=1$ and choosing the same orientation throughout the family. For any $u\in[0,1]$ there is some $m>0$ such that, with $j=m(1-u)$ and $k=mu$,
$$
             B=(-j,1+k),\qquad D=(1+k,1+j).
$$
The other orientation reflects both points in the horizontal axis. These formulas describe witnesses. The proof provides no continuous choice of a witness as $u$ varies.

- At $u=0$ there is a right angle at $C$, and at $u=1$ there is one at $A$.
- At $u=1/2$ the figure is the isosceles trapezoid from the earlier width argument.
- The two diagonals are equal and perpendicular. Their midpoint distance in these units is $\sqrt{(j+k)^2+(k-j)^2}/2$. It is zero precisely at $m=0$.

The same family handles any continuous request $u$ depending on the four points. The chart theorem gives such a family for every sufficiently small prescribed spacing $\beta=(b-a)+(c-d)>0$ in short order. The circle theorem needs no graph, smoothness or exterior-support hypothesis. Compactness gives a positive minimum separation between distinct vertices **within a fixed family**. There is no bound uniform as $\beta$ tends to zero.

## Proof of the direction sweep

Put $U=D-A$, $V=C-B$, $w=C-A$, and $F=B+C-A-D$. The two diagonal midpoints differ by $F/2$. The existing [moving midpoint theorem](../SquarePeg/RayPatch.lean) lets us prescribe a continuous complex displacement $W$ in short order. Under square exclusion, it finds an exit with $|U|=|V|$, $U\cdot V\le0$, and $F=tW$ for $0\le t\le1$. The alternatives at the exit are a collision, perpendicular diagonals, or $F=W$.

Take $W=F+v w$ with $v$ a continuous nonzero function of the tuple satisfying $\mathrm{Re}(v)\le c|\mathrm{Im}(v)|$ for a fixed $c<1$. The order and spacing guarantee $w\ne0$. Thus $F=W$ and $t=1$ are impossible, and $F=\frac{t}{1-t}v w$.

If $B=D$, then $F=w$. If $A=B$ or $D=C$, then $F=w-v'$ with $|v'|=|w|$ and $v'\cdot w\le0$. In these cases $F\cdot w>0$ and $|\det(w,F)|\le F\cdot w$. This contradicts the sector inequality. The only remaining exit has equal perpendicular diagonals. Here $F\ne0$ by square exclusion. The strict inequality $c<1$ matters because the boundary at 45 degrees can meet a collision.

For $-1\le y\le1$, take $v=(1+c)|y|-1+iy$. These directions cover the sector. Apply [component selection](../SquarePeg/ForceComponent.lean) to the compact set of short tuples with the given spacing, equal perpendicular diagonals and the sector inequality. Each continuous test has a closed witness locus by compactness of the auxiliary $t$ interval. One connected component therefore answers every continuous request. As $c$ increases to one, the allowed sectors approach the open interval of angles from 45 to 315 degrees. A different component can be obtained at a different $c$.

At $c=-1$, $F/w=m(-1+iy)$ for the chosen witness. Write $K=U+V$ and $H=U-V$. The diagonal equations imply $H=\pm iK$. The sign is fixed along the connected family because simultaneous signs would give both diagonals zero. Substitution gives the coordinates above with $y=2u-1$ or its negative.

**Formal sources.** [Collision bounds](../SquarePeg/DefectSector.lean), [sweep](../SquarePeg/DefectSweep.lean), [templates and circle alternative](../SquarePeg/DefectTemplate.lean) and [audit](../scripts/lean/DefectSweepChecks.lean).

## Why a turn of the offset does not finish the proof

An explicit family illustrates the problem. In complex coordinates take $e=1/1000$, $Z=e\exp(i\theta)$, $A=2e\theta$, $C=A+1$ and
$$
 B=A+i+(1-i)Z/2,\qquad D=A+1+i-(1+i)Z/2
$$
for $0\le\theta\le2\pi$. Then $U=(1+i)(1-Z/2)$, $V=(1-i)(1-Z/2)$ and $F=Z$. Even through a full turn, the midpoint distance is always $e/2$. Each coordinate arc has strictly increasing real part and the four arcs lie in disjoint small neighborhoods of the four unit-square vertices. They can be joined in order into a Jordan curve. In detail, a finite disjoint union of simple smooth arcs has connected complement. Join successive free tips by simple arcs otherwise avoiding that union, keeping a finite union of arcs until the last join closes the curve. Allocate equal parameter lengths to the four original arcs and synchronize their parametrizations. This realizes a fixed spacing, which can be made small in the chosen parametrization. Each trimmed sector is crossed, including continuous direction requests by the intermediate value theorem. This example concerns the designated family at one spacing. It makes no assertion about other tuples or all spacings of that curve.

The next issue is to use the motion of the underlying marks across spacings or additional contacts on the same curve to force a zero at positive size. Direction data and compactness of a single separated family alone cannot supply it.

## Separate graph calculations

The [index transfer](../research/2026-12-28-defect-sweep/index-transfer.md) removes the independent inner lift from the earlier graph result. The [mixed-depth argument](../research/2026-12-28-defect-sweep/mixed-depths.md) proposes a way to get opposite signs without smooth failed cuts under the index-one graph hypotheses. Its last section gives a Lean-checked secant test and a limitation. The existence of the needed geometric input for arbitrary Jordan curves remains open.
