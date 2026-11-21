# Square Peg Research — Round 200
## Two-lobe geometry, a unique neck-only square, and the exact gluing obstruction
**Status:** Exact elementary results for one explicitly constructed family of piecewise-smooth Jordan curves; reproducible symbolic checks. Not a proof of the Square Peg Conjecture. The census of mixed cap–neck squares has **not** been performed.

### Research motivation and published context
Previous Rounds 198–199 treated one enclosing circular or quadratic shell, where a global forbidden square-size band could trap the type I class. Here we deliberately abandon global shell confinement: the curve has two large exposed elliptical caps joined by a thin long neck. The main problem is not existence (we explicitly show three squares), but **gluing local square counts across boundaries of geometric charts**. Squares may have vertices in a cap and a neck simultaneously. A geometric localization theorem must exclude or count these interface configurations rather than simply summing local degrees.

A relevant published configuration-space trapping framework is Matschke, *On the Square Peg Problem and Its Relatives*, Lemma 2.5 (arXiv:1001.0186): for an ambient planar open set, an odd intersection count in a component of square configuration space separated from degenerate squares persists under an appropriate homotopy. The exact computations here are a test of additional **verifiable geometric interface conditions**, not a claim that the gluing concept or parity theorem is new.

### 1. A specific nonconvex Jordan curve
Fix elliptic semiaxes

\[a=\frac{13}{12},\qquad b=\frac{13}{20}.\]

Take ellipses centered at \((-5,0)\) and \((5,0)\). For \(0<h\le1/4\), define

\[A(h)=5-a\sqrt{1-(h/b)^2},\quad \kappa(h)=\frac2{125}h^2.\]

The upper and lower attaching points on the *exposed* ellipse caps have coordinates \((\mp A(h),\pm h)\). Keep the major exposed portions of each ellipse: the left cap from \((-A,h)\) around the leftmost point back to \((-A,-h)\); the right cap from \((A,-h)\) around the rightmost point back to \((A,h)\). Join them with

\[\Gamma_h^{\rm bottom}:y=-h,\quad -A(h)\le x\le A(h),\]
\[\Gamma_h^{\rm top}:y=h+\kappa(h)(A(h)^2-x^2),\quad -A(h)\le x\le A(h).\]

These four arcs form a simple closed curve. The cap interiors lie horizontally outside the neck slab, except at the four endpoints. The top and bottom neck curves are disjoint: their difference is \(2h+\kappa(A^2-x^2)\ge2h>0\). Thus every \(h>0\) gives a nonconvex Jordan curve. The joints are generally corners and can be smoothed if the explicit witnesses' neighborhoods are preserved.

At \(h=1/4\), \(A=4\) and \(\kappa=1/1000\), so the neck is exactly \(y=-1/4\) and \(y=1/4+(16-x^2)/1000\).

### 2. Exactly one cap-only square on each exposed ellipse
Any square with four vertices on an ellipse \(p^TMp=1\), with \(M=\operatorname{diag}(a^{-2},b^{-2})\), can be written as \(C+u,C+Ju,C-u,C-Ju\). Opposite-vertex equality forces \(C^TMu=C^TMJu=0\), hence \(C=0\) for \(u\ne0\). The remaining equations give \(u_x^2=u_y^2\) because \(a\ne b\). There is therefore exactly one geometric square on the complete ellipse, with corners at \((\pm t,\pm t)\), where

\[t=\frac{ab}{\sqrt{a^2+b^2}}=\frac{13}{4\sqrt{34}},\qquad s_{\rm cap}=2t=\frac{13}{2\sqrt{34}}\approx1.114740803426.\]

For both cap centers, the four corners lie in the exposed major arc for every \(0<h\le1/4\). Hence the whole dumbbell curve has **one explicit cap-only square on each side**, and no other square with all four vertices contained in a single cap. With counterclockwise cyclic vertex order, the Jacobian of the four square equations in the four cap angle parameters is exactly \(-28561/30600\ne0\) for each. They are transverse type I configurations.

### 3. Unique square having all four vertices within the neck
The upper bridge is a graph of Lipschitz constant \(\le 2\kappa A<0.01<1\), while the bottom is horizontal. No three vertices of a square can lie on a graph of Lipschitz constant below 1: among three vertices are two perpendicular adjacent sides, but perpendicular nonzero side vectors cannot both have slope magnitude less than 1. The bottom line likewise cannot contain three square vertices.

Consequently a neck-only square uses exactly two points from the top and two from the bottom. The bottom points cannot be opposite square vertices: then the upper opposite vertices would share a horizontal coordinate, impossible for a graph. Thus the bottom points are adjacent and the square is axis-aligned.

Write its bottom vertices \((-u,-h),(u,-h)\). Both top vertices must have the same height; since \(y_{\rm top}=h+\kappa(A^2-x^2)\), their horizontal coordinates must be symmetric. Equality of width and height gives the exact scalar equation

\[2u=2h+\kappa(A^2-u^2),\quad \kappa u^2+2u-(2h+\kappa A^2)=0.\]

Its left side is strictly increasing for positive \(u\); at zero it is negative and at \(A\) is positive (because \(A>h\)). Therefore there is **exactly one** admissible neck-only square, with

\[u=\frac{2h+\kappa A^2}{1+\sqrt{1+\kappa(2h+\kappa A^2)}}.\]

At \(h=1/4\), \(u=\sqrt{1000516}-1000\approx0.257966727\), so its side is \(\approx0.515933453\). In the parameterization by the horizontal x-coordinate of each of the four boundary points, the exact Jacobian determinant at this square is

\[\det DH=-4\kappa u(1+\kappa u)\ne0,\]

negative for positive \(\kappa,u\). This is an isolated transverse type I configuration. Its square vertices lie strictly in the neck interior for all \(0<h\le1/4\).

### 4. A global theorem ruling out squares touching both caps
Every square has equal x and y spans. Its edge vectors can be written \((p,q)\), \((-q,p)\), and both axis-aligned bounding spans equal \(|p|+|q|\).

The entire dumbbell stays within \(|y|\le b=13/20\), so the vertical span of any square is at most \(13/10\). The left exposed cap has \(x\le-A(h)\) and the right exposed cap has \(x\ge A(h)\). Since

\[2A(h)\ge2\left(5-\frac{13}{12}\right)=\frac{47}{6}>\frac{13}{10},\]

no square can simultaneously use vertices from both exposed caps. This holds **for every** \(h\in(0,1/4]\), including rotated squares.

**Complete classification by support-region type:** every square lies exclusively on the left cap, exclusively on the right cap, exclusively on the neck, or has vertices in one cap and the neck. The first three types contribute exactly one known square each. The fourth type has not been enumerated or excluded. At the four attaching points, cap and neck classifications overlap; a full interface census must use disjoint arc interiors or an explicit corner convention.

### 5. Shrinking a neck does not shrink the cap squares
As \(h\to0^+\), \(\kappa=O(h^2)\) and \(A(h)\to 47/12\). From the exact equation for \(u\),

\[s_{\rm neck}(h)=2u=2h+O(h^2)\to0,\quad s_{\rm cap}=\frac{13}{2\sqrt{34}}\quad\text{(fixed)}.\]

For \(h\le1/4\), one easy explicit estimate is \(s_{\rm neck}(h)\le2h+\frac25h^2\), because \(A(h)<5\). Thus the known neck square can flow all the way to the diagonal in the limit while the two cap squares remain macroscopic.

But **the limiting boundary is not Jordan**: both upper and lower neck paths collapse onto the same horizontal segment, traversed twice in the limit. This family cannot disprove the square peg conjecture. It instead pinpoints an interface-degeneration mode that a multichart theorem must avoid or control.

### 6. What can and cannot be inferred about parity
All three exhibited square configurations have type I boundary order and nonzero local Jacobians. Upon a sufficiently small generic smooth perturbation preserving their local neighborhoods, these three type I squares persist. The global type I count is odd for generic smooth Jordan curves (Hugelmeyer, Prop. 1). Therefore any **other** type I squares on such a generic perturbation must come in an even total number. This conditional parity implication **does not** prove that the unexamined cap–neck mixed configurations are absent, nor that each chart possesses an individually invariant parity.

A multichart localization method needs more than separate local flatness estimates: it needs a **cross-interface certificate** ruling out all solutions of the four-vertex equations involving more than one region at the chosen cutoff, or an explicit flux accounting for such configurations. Our separation inequality proves this for pairs of *distant caps* but not for *cap–neck* interactions.

This restriction mirrors the already published square-configuration-component trapping principle (Matschke, Lemma 2.5), whose components must stay away from degenerate squares. The desired advance is a genuinely effective way to verify its hypotheses for new families, not a reinterpretation of its existence conclusion as new.

### 7. Next target
**Round 201:** Exhaustively classify the *mixed cap–neck* square configurations in this explicit family, first for rational \(h=1/4\), then as \(h\to0\). Use the cap conic equations, bridge parabola, and four-vertex square equations to eliminate variables and isolate admissible real roots. Determine their type I signs and whether their side lengths can cross a fixed gap between the collapsing neck square and the two cap squares. A certified real-algebraic root isolation, rather than sampling alone, is needed for completeness.

### Exact verification
`verify200.py` uses SymPy to verify: (i) cap square membership; (ii) cap determinant; (iii) exact neck square equations; (iv) neck determinant; (v) cap horizontal separation > global vertical span; (vi) nine sampled exact neck-side formulas and bounds. `neck_square_ledger.csv`, `exact_certificate.json`, and `verification_log.txt` record the outputs; `two_lobe_exact_squares.png` and `neck_collapse.png` provide illustrations. **No mixed cap–neck census is claimed.**

### References
- Cole Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths*, arXiv:2301.01340, Proposition 1.
- B. Matschke, *On the Square Peg Problem and Its Relatives*, arXiv:1001.0186, Lemma 2.5 and annular examples.
- Gregory R. Chambers, *On the square peg problem*, arXiv:2203.02613 (near-smooth-reference results).