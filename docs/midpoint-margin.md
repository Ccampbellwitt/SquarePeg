# Keeping four vertices distinct while bringing the midpoints together

December 28, 2026 · The unrestricted square peg conjecture remains open.

## A bound for all six distances, verified in Lean

Use labels $A,B,D,C$ for points in the image of the curve. In this argument there is no required order along the curve. Write
$$
 U=D-A,\quad V=C-B,\quad K=U+V,\quad H=U-V,\quad F=B+C-A-D .
$$
Work on the compact set of all quadruples satisfying $|U|=|V|$ and $U\cdot V=0$. Allow collisions at this stage. The distance between the two diagonal midpoints is $|F|/2$. Define
$$
             S_b=|K|-b|F|,\qquad b\ge1.
$$
**If $S_b\ge a>0$, every pair of vertices is at distance at least $a/2$.** Indeed $|K|=|H|$. Twice the four side vectors, up to signs, are $K+F,K-F,H+F,H-F$. Their lengths are at least $|K|-|F|$. Twice either diagonal length is at least $|K|$. If $F=0$ at such a configuration, the equal perpendicular diagonals bisect each other and the resulting square has positive side length. See [MidpointMargin](../SquarePeg/MidpointMargin.lean).

### Why the protected set is nonempty

Assume the Jordan curve has no square. The repository's [trapezoid theorem](../SquarePeg/Trapezoid.lean) supplies a configuration with the diagonal conditions and $|F|<|K|$. Thus the maximum $R$ of $S_1$ is positive. For any $0<a<R$, maximize
$$
       b(a)=\max_{S_1\ge a}\frac{|K|-a}{|F|}.
$$
The floor on all distances excludes collapse, and square exclusion rules out $F=0$ there. The maximum exists and exceeds one. Rearranging gives, over **all** equal perpendicular chord pairs on the curve,
$$
                |K|\le a+b(a)|F|.
$$
Outside the band the inequality already follows from $S_1<a$. Equality holds at an optimizer. This determines $b(a)$ uniquely and it decreases strictly as $a$ increases. For $0<a<a'<R$, the optimizer at $a'$ gives a strictly larger quotient at $a$, because its denominator is positive. Equivalently, each $a$ specifies a supporting line to the set of attainable $(|F|,|K|)$. See [MidpointThreshold](../SquarePeg/MidpointThreshold.lean).

### The exact move blocked at an optimizer

At an equality point $q$ let $e=K(q)/|K(q)|$ and $L(p)=\operatorname{Re}(K(p)/e)$. Set
$$
 k=\frac{F(q)}{L(q)-a}.
$$
Then $L(q)>a$, $|k|=1/b(a)<1$, and $q$ solves
$$
               F=k(L-a).
$$
No equal perpendicular chord pair with $L>a$ solves this equation for **any** coefficient of smaller magnitude. Such a solution would violate $L\le|K|\le a+b(a)|F|$. See [MidpointSupport](../SquarePeg/MidpointSupport.lean). This is a restriction on an entire search over the curve. It supplies neither the forbidden improvement nor a continuously varying optimizer.

A useful consequence on paper concerns an isolating box of four disjoint parameter arcs. Fix the sign $J=\pm i$ satisfying $U=JV$ at the optimizer. The map
$$
         (U-JV,\ F-k(L-a))
$$
is affine in the four plane points. In any open box with closure in $L>a$ and zero-free boundary, its Brouwer degree at zero must vanish. A sufficiently small change from $k$ to $(1-\epsilon)k$ preserves the boundary condition by compactness, and the new map has no zero anywhere in that box. This makes the search for a nonzero local degree a precise possible way to contradict square exclusion. No regularity of the optimizer has been established.

## What can already be matched, verified in Lean

For every continuous real reading $h$ nonconstant on the curve, there are equal perpendicular positive-length chords $x,y$ for which **each** endpoint sum of $h$ equals $\min h+\max h$. Choose a minimum and maximum, use the two arcs between them, and on their product impose this scalar equation. Its opposite edge signs give a connected zero set joining the two mixed corners. Only the two shared ends might produce a zero-length chord, and the strict difference in their readings excludes both. Adjoin the reversed chords. The repository's quarter-pair theorem on this connected space, applied to the difference in lengths, gives the result. See [ScalarChords](../SquarePeg/ScalarChords.lean) and [ScalarMidpoints](../SquarePeg/ScalarMidpoints.lean).

For a projection, both midpoints lie on the support midline. For $h(z)=|z-o|^2$ the identity
$$
    4|m(x)-o|^2+|x|^2=2\big(|x_1-o|^2+|x_2-o|^2\big)
$$
gives $|m(x)-o|=|m(y)-o|$, where $|x|$ denotes chord length. If the reading is constant use any nonconstant reading to get the two equal perpendicular chords, then the identity still applies. The prescribed point $o$ is arbitrary. Different choices can produce different pairs. Two equal radii do not determine one midpoint, and these scalar tests alone permit a shared endpoint.

## A specific remaining target on paper

The [support-gap argument](../research/2026-12-28-defect-sweep/support-gap.md) uses an integer degree, separate from the Lean results. Subject to that argument, a hypothetical counterexample must have a missing segment of its convex hull boundary. One endpoint of a shorter trapezoid base is on the recessed arc behind that segment. The other is at a true opposite support maximum. With the base normalized to $0,1$, the remaining vertices are
$$
     (-r,\ \pm(1+r)),\qquad (1+r,\ \pm(1+r)),\qquad r>0
$$
with the same sign. The physical base length stays positive uniformly for this fixed gap. Thus it would suffice to drive $r$ to zero on this gap. The argument does not provide that sequence. The separate [common rectangle argument](../research/2026-12-28-defect-sweep/anchor.md) couples intermediate levels, while the [example across all small spacings](../research/2026-12-28-defect-sweep/spacing-counterexample.md) shows why the earlier direction sweeps alone can shrink without centering. The example curve has a square elsewhere.
