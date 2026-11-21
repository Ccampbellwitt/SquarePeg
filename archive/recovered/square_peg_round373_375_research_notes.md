# Square Peg Conjecture — Rounds 373–375
## Cantor-set localization and the 45-degree graph exclusion

**Date:** October 20, 2026. **Status:** New deductions from previously published odd bad-wrapping theorem (Hugelmeyer, arXiv:2301.01340, Lemma 1), not a solution of the Square Peg Conjecture. No four-point square enumeration.

### Definitions

Let \(\gamma:\mathbb R/\mathbb Z\to\mathbb R^2\) be an oriented Jordan parametrization; \(J(x,y)=(-y,x)\). For \(\delta\in(0,1)\), set
\[
 a_\delta(t)=\gamma(t),\quad b_\delta(t)=\gamma(t+\delta),\quad
 c_\delta(t)=a_\delta(t)+J(b_\delta(t)-a_\delta(t)),\quad
 d_\delta(t)=b_\delta(t)+J(b_\delta(t)-a_\delta(t)).
\]
Let \(\rho\) denote signed Euclidean boundary distance, negative on the bounded Jordan domain, positive outside; \(G_\delta(t)=(\rho(c_\delta(t)),\rho(d_\delta(t)))\).

Under the hypothetical assumption that the curve has no inscribed square, \(G_\delta\) never vanishes for any positive \(\delta\), and the established bad-wrapping theorem says that \(\operatorname{wind}(G_\delta,0)\) is odd.

### Proposition 373: a persistent odd-index neighborhood for a zero-dimensional singular set

Assume the nonsmoothness of \(\gamma\) is confined to a **closed totally disconnected set** \(F\subset S^1\), and \(\gamma\) is a regular \(C^1\) embedding on \(S^1\setminus F\). Suppose toward a contradiction that \(\gamma\) contains no square.

For every closed proper interval \(I=[a,b]\subset S^1\) whose endpoints are regular (and outside \(F\)), choose a small \(\delta\) such that both endpoints of \(G_\delta|_I\) lie in \(Q=\{(x,y):x<0,y<0\}\). Close \(G_\delta|_I\) from its terminal point to its initial point along the line segment in \(Q\). The loop is nonvanishing because the curve is assumed square-free; define \(\nu(I)\) as its integer winding. This integer is independent of sufficiently small \(\delta\), as the loops form a zero-free homotopy.

For a compact set \(E\subset S^1\setminus F\), regular \(C^1\) geometry and positive local separation from other arcs show that \(G_\delta(t)\in Q\) for all \(t\in E\) and all sufficiently small \(\delta\). (The estimate follows uniformly from tangent-line approximation and compactness.)

Zero-dimensional compactness gives, for any \(\varepsilon>0\), finitely many disjoint closed parameter intervals \(I_1,\dots,I_m\), each of diameter \(<\varepsilon\) and with endpoints outside \(F\), whose interiors cover \(F\). For sufficiently small \(\delta\), \(G_\delta\) maps all complement arcs to \(Q\). Replace their image paths with straight chords inside convex \(Q\). Consequently
\[
 \operatorname{wind}(G_\delta,0)=\sum_j\nu(I_j),\qquad \sum_j\nu(I_j)\equiv1\pmod2.
\]
At least one interval has odd \(\nu\). Partition its intersection with \(F\) again by finitely many disjoint smaller intervals with regular endpoints. The same additivity shows that an odd-index child exists. Recursing produces nested closed intervals \(I_n\) with diameters tending to zero and \(\nu(I_n)\) odd. The unique point of intersection \(p_*\) belongs to \(F\): if it were regular then for sufficiently large \(n\), all of \(I_n\) would be within a regular patch and its index would be zero.

For **every** \(n\), the corresponding closed target path has odd winding for every sufficiently small \(\delta\). It therefore meets both rays \(\{(0,y):y>0\}\) and \(\{(0,y):y<0\}\). The closing chord in \(Q\) meets neither ray. Hence the parameter arc \(I_n\) contains both types of triangle contact: \(c\) on \(\gamma\) with \(d\) outside, and \(c\) on \(\gamma\) with \(d\) inside.

**Important quantifier limitation:** the critical upper bound for \(\delta\) can depend on \(I_n\); this produces contact sequences \(t_n\to p_*\), \(\delta_n\to0\), but does **not** show a canonical integer index of the single point \(p_*\), or a lower bound on \(\beta_C(\gamma(p_*),s)\) at scales centered exactly at the limit point.

### Proposition 374: a strict-Lipschitz graph excludes triangle contacts

Let a portion of the oriented curve be the graph \(y=h(x)\) over an open interval and suppose \(|h(x)-h(y)|\le L|x-y|\) throughout, for some \(0\le L<1\). Consider two points \(a=(x,h(x))\) and \(b=(y,h(y))\) with \(x<y\), contained in a smaller subinterval of the graph. Write \(\Delta x=y-x>0\), \(\Delta h=h(y)-h(x)\). Then
\[
 c=(x-\Delta h,h(x)+\Delta x),\qquad
 d=(y-\Delta h,h(y)+\Delta x).
\]
For sufficiently close points, the x-coordinates of c,d remain in the larger graph interval. By the Lipschitz property,
\[
 c_y-h(c_x)\ge\Delta x-L|\Delta h|\ge(1-L^2)\Delta x>0,\\
 d_y-h(d_x)\ge\Delta x-L|\Delta h|\ge(1-L^2)\Delta x>0.
\]
If the oriented curve traverses x from right to left, the same proof with reversed signs places both completed corners strictly below the graph. Since interior always lies locally on the left of the counterclockwise-oriented boundary, these corners are inside the domain for sufficiently short chords in a compactly nested graph patch (other portions of the Jordan boundary are separated from that compact patch).

One can also bound Euclidean separation from this graph by \((1-L^2)\Delta x/\sqrt{1+L^2}\), provided the relevant completed corner lies in the local coordinate window. The estimate follows by minimizing \(t^2+(H-Lt)^2\) over horizontal displacement \(t\), with \(H=(1-L^2)\Delta x\).

**Sharpness for triangle-contact exclusion:** when \(L=1\), let \(h(x)=|x|\), \(a=(0,0)\), \(b=(1,1)\). Then \(c=(-1,1)\) lies exactly on the graph. Thus replacing \(L<1\) by \(L\le1\) invalidates this no-contact argument. This is not a counterexample to square existence or to local cancellation by other mechanisms.

### Corollary 374.2: a finite atlas of local strict-slope graphs suffices

In fact the graph calculation gives a **more general global criterion not requiring any singular-set hypothesis**. Suppose **every** point of a positively oriented Jordan curve has a parameter/spatial neighborhood where the curve is a *single* graph after some rotation, with a Lipschitz constant \(L_p<1\) (the rotations and constants may vary from point to point). Choose a smaller neighborhood at each point whose compact closure stays in the graph chart. For sufficiently small positive \(\delta\), every chord starting in that smaller neighborhood has both completed corners within the larger spatial patch and strictly on the interior side, by the preceding inequality. A finite subcover of the parameter circle gives one \(\delta_0>0\) for which \(G_\delta(S^1)\subset Q\) for every \(0<\delta<\delta_0\). Thus \(\operatorname{wind}(G_\delta,0)=0\). In the hypothetical square-free case, the bad-wrapping number would have to be odd. Contradiction. Therefore this class inscribes a square. This is a special case of known locally monotone-style results, expressed via a quantitative slope gap; it is not a universal proof.

### Corollary 375: an explicit Cantor-singular class

Suppose \(\gamma\) is regular \(C^1\) away from a closed totally disconnected set \(F\), and at every point of \(F\), a neighborhood of the curve can be represented after some rotation as a single graph of Lipschitz constant strictly smaller than 1. The graph orientation and Lipschitz constant may depend on the point. Then \(\gamma\) inscribes a square.

**Proof:** If square-free, Proposition 373 produces nested odd-index intervals converging to \(p_*\in F\). The local strict-Lipschitz graph at \(p_*\) puts both completion corners on the interior side of the graph for all sufficiently short forward chords from a sufficiently small neighborhood, so the local index of the nested intervals is zero, contradiction. This is a sufficient class (and related to existing locally monotone results), not a theorem for all Jordan curves.

A model singular graph is \(h(x)=\frac12\operatorname{dist}(x,C)\) with \(C\) the middle-third Cantor set. The singular set can be included in \(C\) plus the midpoint of each removed gap, a compact totally disconnected set. Off this set, the graph is straight; it is everywhere 1/2-Lipschitz. Attaching a regular upper arc makes a Jordan curve (with any additional finitely many corners added to F). This class may have infinitely many nondifferentiable points, but the proof needs neither counting squares nor choosing a positive uniform spacing between singular points.

### Numerical/exact check

`square_peg_round373_375_graph_test.py` tests 5,000 exact rational chord pairs against the stage-6 Cantor distance graph (64 retained intervals), verifying both strict interior-sided margins \(\ge\tfrac34\Delta x\). The smallest observed ratio is \(7/8\). It also confirms the exact \(L=1\) threshold example. These checks are illustrative: the all-chords statement is proved algebraically above.

### What remains open

The argument imposes a localized necessity on a hypothetical square-free Jordan curve, but arbitrary Jordan curves can have connected singular sets or points that are not locally single Lipschitz graphs. A slow double-spiral tip is not a local graph; infinitely many returning strands enter every sufficiently small neighborhood. Nothing above prevents two opposite-polarity contacts from persisting there. We should next analyze whether additional ordering properties of those returning strands force a zero or even winding locally, with an explicit term for contacts approaching zero-size chords.

**References:** C. Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths*, arXiv:2301.01340 (2023), especially the bad wrapping number lemma. X. Li and Y. Pan, *Rectangular Pegs on Jordan Curves of Finite p-Variation*, arXiv:2609.04918 (2026), establishes the finite-p-variation case and does not prove unrestricted existence.