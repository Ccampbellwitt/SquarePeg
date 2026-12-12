# C4 · Arbitrarily many genuine returns before escape

Paper-level obstruction to a local counting argument. The
[polynomial excursion bound](2026-12-12-cluster-degree.md) and
[middle traversal bound](2026-12-12-phase-returns.md) put lower bounds
on returns of genuine continuations. Even together, the counts alone
are compatible with a square-free simple arc. The construction below
retains both original arms of the [shared-tip example](2026-12-12-connected-return.md)
and adds genuinely connected passages at **both** outer endpoints.

## Statement

Write \(s=|z|^2\), \(u=s-1\), and fix \(0<h\le .01\), \(k>0\).
Start with the two arms
\[
 \gamma_j(s)=\sqrt{s}\,e^{i(k+j)(s-1)},\qquad
 1\le s\le1+h,\qquad j\in\{0,\delta\},
\]
for any \(\delta>0\) small enough that their union is a square-free
simple arc as in the shared-tip theorem. For any integer \(N\ge1\),
\(0<\rho<.05h\), and \(\epsilon>0\), there is a square-free simple
arc containing these arms unchanged with the following properties.

* At each outer endpoint an added continuation consists of \(N\)
  consecutive arms. Each has an affine angle lift in \(s\) and
  traverses the entire interval \([\rho,h-\rho]\) of \(u\) strictly
  monotonically, with successive traversals in opposite directions.
  All added points satisfy \(0<u\le h\).
* On each side use the angle lift continued from its own original
  arm. Throughout the corresponding continuation
  \[
    |(k+j)u-\arg z|<\epsilon.
  \]
  Each added slope differs from \(k+j\) by less than \(\epsilon\).

Thus both continuations provide at least \(N\) proper crossings with
disjoint parameter interiors of **each** of
\([.05h,.10h]\), \([.49h,.51h]\) and \([.90h,.95h]\).
For the excursion convention of the polynomial bound, successive
turns visit opposite edge regions, so visits to the same edge
separated by an opposite turn belong to distinct components. The
inner turns can also approach the original tip as closely as desired
in squared radius by the choice of \(\rho\).

## A single fold with an interior trim

Let \(K\) be any compact square-free simple arc whose terminal piece
has the form
\[
   g(s)=\sqrt{s}\,e^{i(K_0s+\theta_0)}
\]
on the closed interval between \(a\) and \(b\) in \([1,1+h]\), with
terminal point \(g(b)\). Either order of \(a,b\) is permitted. Pick
\(c\) strictly between them. Append the following arm from \(b\)
back to \(c\), with \(t>0\):
\[
       g_t(s)=g(s)e^{it(s-b)}.
\]
For all sufficiently small \(t\) the enlarged arc is simple and
square-free. The threshold may depend on the whole earlier arc
and on the trim.

Indeed, the compact portion of \(K\) up to and including \(g(a)\)
is disjoint from the compact subarc from \(g(c)\) to \(g(b)\).
Their distance is positive by injectivity. Uniform convergence
keeps \(g_t\) away from that earlier portion, including any corner
at \(g(a)\). On the terminal piece a coincidence forces equal \(s\)
by radius and then \(s=b\) since \(t|b-c|<2\pi\). The added arm
itself is injective by radius. This proves simplicity.

Suppose there are squares for \(t_n\downarrow0\). Each must use
at least one new point. Pass to convergent vertices and fixed labels
(old or new, assigning the common endpoint to either). All limits
lie on \(K\). Since a positive limiting side would give a square
there, the squares collapse at a single \(g(s_*)\) between \(g(b)\)
and \(g(c)\), endpoints allowed. By the separation above and
injectivity, all old vertices eventually lie on the terminal piece
and all their parameters, and the new parameters, tend to \(s_*\).
In particular the old piece remains smooth even if \(s_*=c\).
At \(s_*=b\) there was no other old branch.

For completeness, the local derivative argument of the shared-tip
theorem works at either end of the radial interval. Use orthonormal
coordinates with positive horizontal direction \(g'(s_*)/|g'(s_*)|\)
in **increasing** \(s\), and vertical direction its counterclockwise
quarter turn. By the inverse function theorem the curves are smooth
graphs \(y=G_t(x)\) on a common neighborhood of the limiting
coordinate \(x_*\), smooth also in \(t\). Extend the formulas
locally for the estimates at endpoints. Only actual vertices are used.
Put \(G=G_0\), so \(G'(x_*)=0\). The left normal component of
the variation is
\[
 f(s)=\frac{\det(g'(s),i(s-b)g(s))}{|g'(s)|}
     =\frac{(s-b)\sqrt{s}}{\sqrt{1+4K_0^2s^2}},\qquad
 f'(s)=\frac{3s-b+4K_0^2s^2(s+b)}
 {2\sqrt{s}(1+4K_0^2s^2)^{3/2}}>0.
\]
Here \(3s-b>0\) throughout the given band. At fixed horizontal
coordinate the parameter adjustment adds a tangent vector, so
\(\partial_tG_t(x)|_{t=0}=f(s(x))\sqrt{1+G'(x)^2}\).
Its derivative at \(x_*\) is \(f'(s_*)s'(x_*)>0\).
After shrinking the neighborhood, continuity and integration in
\(t\) give constants \(d,C>0\) such that
\[
 G_t'-G'\ge dt,\qquad |G_t-G|\le Ct.
\]

Every chord joining two vertices with the same label has slope
tending to zero. Three vertices of one label would include perpendicular
edges, and two opposite pairs with separate labels would give
perpendicular diagonals. Consequently each graph contains two adjacent
vertices. Translate the old edge to the new one by the perpendicular
side vector \((p,q)\). With side length \(\ell\) we have
\(|p|=o(\ell)\), \(|q|/\ell\to1\). At both distinct horizontal
endpoints of the old edge,
\[
                     G_{t_n}(x+p)-G(x)=q .
\]
The graph bounds give \(|q|\le Ct_n+O(|p|)\), so
\(\ell=O(t_n)\) and \(p=o(t_n)\). Yet the derivative of the
left side between the endpoints is at least
\(dt_n-\sup|G''|\,|p|>0\) for large \(n\). This contradicts
the two equal values and proves the fold assertion.

## Iteration and limits of the obstruction

On each side use \(N\) successive folds. For the \(i\)-th fold
on that side take the new terminal value of \(u\) to be
\[
 \begin{cases}
   i\rho/(N+1) & i\text{ odd},\\
   h-i\rho/(N+1) & i\text{ even}.
 \end{cases}
\]
Each is strictly inside the preceding arm's radial interval and on
the opposite side of \([\rho,h-\rho]\) from the current endpoint.
In particular each duplication stops short of the preceding corner.
At every step apply the single-fold assertion to the **entire**
existing arc, choosing \(0<t<\epsilon/(2N)\) sufficiently small.
After finishing one side reverse the parametrization and do the other
side, retaining the first side in the compact old arc. No common
positive perturbation threshold over an infinite family is required.
Each fold adds \(t\) to its inherited slope and adds \(t(s-b)\)
to its inherited angle formula on a nested interval. Since
\(|s-b|\le h\), summing proves both estimates. The unchanged original
arms retain their original winding and strip area.

For example take \(kh=2\pi\lceil R^{-2}\rceil\) as in the shared-tip
example, choose \(N\) above any prescribed polynomial in \(kh\),
and take \(\epsilon\) below the phase tolerance of the excursion
estimate. The construction is finite at each scale. It contains
neither an exit from the original band nor the rest of a fixed
Jordan curve. It therefore does not contradict the excursion estimate
or resolve C4. A contradiction must use more than the number of
these local traversals, for instance their geometry during escape.
