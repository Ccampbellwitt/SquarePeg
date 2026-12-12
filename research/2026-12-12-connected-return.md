# A square-free connected hollow return with two affine arms

Paper-level C4 obstruction, 2026-12-12. The [earlier hollow construction](2026-12-11-winding-turnaround-consolidation.md) uses a radial connector between separated tips. Here the two flanks share a genuine tip. Even a connected simple arc with persistent paired winding, a hollow core and a thin strip can be square-free. The two external continuations of a Jordan curve remain essential to the open problem.

## Local theorem

Fix any $k,\eta>0$. For all sufficiently small $\delta>0$ depending on both parameters, the union of the two arms

$$
\gamma_j(s)=\sqrt{s}\exp(i(k+j)(s-1)),\qquad
1\le s\le1+\eta,\quad j\in\{0,\delta\}
$$

contains no nondegenerate square. Traverse the first arm inward and the second outward. Equal positions require equal $s$ by radius, and $0<\delta\eta<2\pi$ ensures that only $s=1$ is shared. This is a simple arc with a narrow corner at its inner tip.

First recall the single-arm argument. In a square with opposite pairs $w\pm v,w\pm iv$ and $v\ne0$, the two sums of opposite squared radii coincide. On the first arm the corresponding products of complex vertices must therefore have the same argument. Their ratio is $((w/v)^2-1)/((w/v)^2+1)$. Reality forces $(w/v)^2$ real, so one opposite pair has equal radii. This is impossible on a single radial graph.

Suppose now that squares occur for a sequence $\delta\downarrow0$. By compactness pass to converging vertex parameters and fixed arm labels, assigning a shared tip to either arm. Uniform convergence and the single-arm result force the limiting square to collapse. By injectivity all parameters tend to the same $s_*$. Use orthonormal coordinates with positive horizontal direction $\gamma_0'(s_*)/|\gamma_0'(s_*)|$ and positive vertical direction its counterclockwise quarter turn. Extend the formulas past the endpoints if needed. On a fixed neighborhood of the limiting horizontal coordinate $x_*$ the local arms are smooth graphs $g_j(x)$ depending smoothly on $j$, by the inverse function theorem. Write $g=g_0$, so $g'(x_*)=0$.

The left normal component of the variation at $j=0$ is

$$
f(s)=\frac{\det(\gamma_0'(s),i(s-1)\gamma_0(s))}{|\gamma_0'(s)|}
=\frac{(s-1)\sqrt{s}}{\sqrt{1+4k^2s^2}}.
$$

It has strictly positive derivative even at the tip. Indeed the numerator of $f'$ over $2\sqrt{s}(1+4k^2s^2)^{3/2}$ is $3s-1+4k^2s^2(s+1)$. Taking the variation at fixed $x$ only adds a tangent vector, so

$$
\left.\partial_j g_j(x)\right|_{j=0}
=f(s(x))\sqrt{1+g'(x)^2},
$$

where $s(x)$ inverts the first arm's horizontal coordinate. The derivative in $x$ at $x_*$ is $f'(s_*)s'(x_*)>0$. Thus on a smaller fixed neighborhood there are constants $c,C>0$ with
$g_\delta'-g'\ge c\delta$ and $|g_\delta-g|\le C\delta$, by continuity and integration in $j$.

All chords between vertices on the same local graph have slope tending to zero. Three vertices on one graph would include perpendicular edges, and opposite pairs on separate graphs would give perpendicular diagonals. Hence two adjacent vertices lie on each graph. The edge on $g$ translates to the other by $(a,b)$ perpendicular to that edge, with $|a|=o(\ell)$ and $|b|/\ell\to1$ for side length $\ell$. At either horizontal endpoint $x$ we have $g_\delta(x+a)-g(x)=b$, so $|b|\le C\delta+O(|a|)$. Consequently $\ell=O(\delta)$ and $a=o(\delta)$. But between these endpoints the function $g_\delta(x+a)-g(x)$ has derivative at least $c\delta-\sup|g''|\,|a|>0$. It cannot take the same value twice. This contradiction proves the theorem.

## Winding and scale

Scale all positions by $R\downarrow0$, take $0<\eta\le1$ possibly tending to zero, $N=\lceil R^{-2}\rceil$, and $k=2\pi N/\eta$. Choose $\delta$ separately at each scale small enough for the theorem and $\sqrt{1+\eta}\cos(\delta\eta)>1$ with $\delta\eta<\pi$. The open disk of radius $R$ is empty. Closing each flank by its straight chord gives opposite indices $-N,N$ throughout that disk. Indeed the first chord is radial. For the second, the chord from the outer endpoint to the tip stays in $x\ge R$ and removes exactly the excess angle $\delta\eta$. Each absolute winding integral is therefore at least $\pi R^2N\ge\pi$.

Closing the two flanks together by the short outer circular arc gives a simple strip. At squared radius $R^2s$ its angular width is $\delta(s-1)$, so its area is $R^2\delta\eta^2/4$. Truncation to any internal radial interval gives nested strips with disjoint circular end crosscuts. All closing segments and circular crosscuts are auxiliary. The square exclusion concerns the genuine arc alone.

This rules out forcing a square solely inside such a connected return. No uniform lower bound on the pitch difference is available here. The argument does not exclude squares using the external continuations, or provide a square-free Jordan curve.
