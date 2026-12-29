# Opposite signs at positive size

December 28, 2026 · Research summary and proof roadmap

**The general Square Peg Conjecture remains open.** This checkpoint excludes the repeated sharp bends forced by an accurate two-ray approximation. It also gives connected families of four boundary contacts after allowing the square to deform. The remaining equality is stated explicitly below. The new topological arguments are paper proofs with selected Lean checks.

## What would settle it

Take two distinct boundary points $X,Y$. The two predictions for the counterclockwise square with those ordered base marks are
$$
 Z_*=Y-i(X-Y),\qquad W_*=X-i(X-Y).
$$
If one family realizes $Z_*$ on the curve and another realizes $W_*$ on the curve at the **same ordered pair**, the square follows. All distances are at least $|X-Y|>0$. Two opposite signs measuring $W_*$ in the *same* role cannot share a base, since that base determines $W_*$ uniquely. One needs a complementary contact or a zero of the missing reading.

## What the new arguments force under square exclusion

| Step | Result | Limitation |
|---|---|---|
| Repeated bends | At a sufficiently accurate two-ray scale a single arm would have to carry a connected family through two disk tangencies. One winding number would have to take two different integer values. | Arbitrary points need not admit these approximations. |
| Location | Two fixed parameters suffice to contain one whole set of limits of each global crossing of the other sign. | The side can vanish at the common terminal mark. |
| Opposite signs | In every neighborhood of a single point, the two signs occur in one cyclic order with the same integer winding data for every sufficiently small prescribed side length. | Equal lengths leave the base positions and directions free. |
| Order | At a common short parameter gap, a complementary contact is strictly between the two original bases in one real parameter interval. | The middle base may stay distinct on every positive band. |
| Four contacts | A continuous change in triangle shape gives connected families of parallelograms with four genuine, distinct contacts and the diagonal identities below. | These can be collinear. Equality of adjacent side lengths is open. |
| Three square vertices | At a fixed side length there are also three exact square vertices and a fourth distinct boundary point on an explicit circle. | That point can miss the required square vertex. |

The paired point can be chosen to fail the ordered two-ray test at every sufficiently small scale. The global endpoint and local pairing arguments make separate selections. The matching of physical lengths and the matching of parameter gaps are separate statements as well.

## A single equality remains on the deformed family

Write $X,Y,Z,W$ for the four genuine marks in parallelogram order. For each sufficiently small prescribed $L>0$ the proof gives
$$
 W=X+Z-Y,\quad |X-Y|=L,\quad |Y-Z|=M,\quad
 |X-Z|=\sqrt2\,M,\quad |Y-W|=\sqrt2\,L .
$$
Every pair of vertices is separated by at least $(\sqrt2-1)L$. For consecutive edge vectors $u=Y-X$ and $v=Z-Y$ the first diagonal identity is
$$
 2u\cdot v=M^2-L^2 .
$$
Thus $M=L$ would give equal, perpendicular sides at positive size. The proof gives examples on both sides of equality at every sufficiently small $L$. It permits relabelling and passage to different families. An intermediate value argument needs both inequalities on **one connected set of genuine four-contact configurations** retaining the diagonal law and positive side lengths.

The second route keeps the square geometry. After translating $Y$ to zero and dividing by $X-Y$, three actual square vertices are $0,1,1-i$. A fourth distinct mark $z$ lies on $|z+1|=\sqrt2$. The target is $z=-i$. The circle condition alone follows from the intermediate value theorem on any arc joining $0$ to $1$ and does not force the target.

## How to read the proofs

1. [The disk obstruction](bend-barrier.md) rules out a sweep of acute triangles on one arm. Its radial variant permits repeated returns and slowly turning directions. [The cusp argument](landing-cap.md) uses the selected straddling contacts and one graph when the directions agree.
2. [The matching proof](matched-ends.md) gives opposite signs at prescribed size, the positive-size deformation, interlacing and the extra circle contact. [The interval proof](odd-interval.md) joins the two-ray and matching conclusions at one point.
3. [The global endpoint proof](two-landings.md) sharpens the earlier bound from four parameters to two. It uses the two comparison cylinders from [the previous endpoint argument](crossing-ends.md).

The common input is [Hugelmeyer's Lemma 1](https://arxiv.org/pdf/2301.01340) together with the [previous leg degree calculation](arms-at-small-scales.md). The accompanying source package contains the earlier calculations, updated roadmap, focused Lean project, audit and test results. No claim of priority over other work is made.

**Verification and review.** The [new audit](../scripts/lean/PairChecks.lean) checks twelve declarations. It includes the acute chord inequality, connected winding and maximum contradictions, shared-base geometry, diagonal law, side bounds, normalized equality and intermediate value steps. It does not formalize Brouwer degree, the construction of the continua, the comparison of windings on Jordan arcs, or the area map argument. The research work was divided among four concurrent assignments. The lead combined the local and global results, checked the arguments and ran the formal verification. Independent assignments covered the matching and cut arguments, cyclic-order comparisons and degree checks, and the disk and cusp geometry. The order reviewer also examined the matching and cap arguments. The local reviewer tested the extension to repeated radial folds. The planned roles were combined for these assignments.
