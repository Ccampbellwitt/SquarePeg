# Actual affine degree loops and the signed-area defect

**Conditional paper continuation of fixed-narrow-vertex-support.** Assume square exclusion and the earlier actual odd, globally clopen, distinct-wide-cell selection. Its two wide true marks U,R lie in adjacent open support-free cells C,D meeting at p, and the true narrow vertex V has odd fixed-V recut at every boundary parameter except p. The missing square corner Q has INSIDE sign throughout the selected class. In the actual cyclic order U,R,V, both U,R collapse to p uniformly as V tends to p from either arm. We use actual exact affine completion maps on the closed parameter rectangle:
\[
 F(u,r)=a\gamma(u)+b\gamma(r)=V,\qquad
 G(u,r)=c\gamma(u)+d\gamma(r)=Q.
\]
If V is right-angle, \(a=(1+\eta i)/2,\ b=(1-\eta i)/2,\ c=b,\ d=a\), where \(\eta=\pm1\) according to the oriented roles. If V is acute and U is right-angle, \(a=1-\eta i,\ b=\eta i,\ c=-\eta i,\ d=1+\eta i\); the other assignment swaps U and R. All statements concern independent parameters of the two actual boundary arcs. They do not replace these arcs by their convex hulls.

## 1. Actual affine degree on polygonal parameter loops

Let \(K\) be a prescribed compact subset of the Jordan interior \(\Omega\), and \(E_{\rm out}\) a prescribed compact subset of \(\mathbb C\setminus\overline\Omega\). For sufficiently small \(\epsilon>0\), the actual fixed-V degree yields a compact CONNECTED root crossing over the V interval \([\epsilon,1-\epsilon]\), using a circle lift starting at p in its actual order direction. No path-connectedness or continuous point selection is assumed.

Take a finite sufficiently fine chain \(x_0,\ldots,x_m\) in this connected crossing, with x_0 on its first V face and x_m on its last face. Such chains exist in a connected compact metric space at every positive step bound. Regard \(x_j=(u_j,r_j)\) as points of the actual parameter rectangle. Join them by straight segments in that rectangle; the segments need not be triangle roots. Along each segment interpolate the V lift linearly between the two actual root values \(s_j,s_{j+1}\). Uniform continuity of the actual completion F, the lifted V parameter on the compact crossing, and \(\gamma\) ensure that F on the joined path is uniformly close to \(\gamma(s(t))\). No monotonicity of these interpolated V lifts is required. Because Q is strictly inside \(\Omega\) with a positive margin on the compact crossing, sufficiently fine interpolation also keeps G of the open joined path in \(\Omega\).

Both endpoints are uniformly near the same rectangle corner \((p,p)\) when \(\epsilon\) is small. Close the polygonal path by a segment in that small corner neighborhood, on which both F and G are uniformly near p. On this closing segment compare F with \(\gamma(s(t))\) as s passes from \(1-\epsilon\) to \(1+\epsilon\) across p. Consequently the F-image of the closed polygonal parameter loop is homotopic, by small straight interpolations avoiding K and \(E_{\rm out}\), to ONE traversal of the original Jordan curve (possibly with backtracking on the open path). Its winding is \(\eta_0=\pm1\) on K according to traversal orientation, and zero on \(E_{\rm out}\). Reverse the parameter loop if necessary so that \(\eta_0=1\).

The G-image of the open path lies in \(\Omega\). Its small closing path near p can, for winding about \(E_{\rm out}\), be replaced by a path wholly inside \(\Omega\) and near p connecting the same endpoints. Existence of such a small inside path follows from the disk homeomorphism of the closed Jordan domain: choose a small connected inside neighborhood at the preimage boundary point and its image within a prescribed ball about p. The endpoints converge to p inside \(\Omega\). The two closing paths lie in this ball, so interpolating between them avoids \(E_{\rm out}\). Thus G of the same closed parameter loop has winding zero about every point of \(E_{\rm out}\).

Choose the loop sufficiently fine (and perturb polygon vertices within its clearance if needed) so it has finitely many transverse self-intersections and no overlapping edges. Split it into a finite oriented sum of simple polygon cycles, all lying in the convex parameter rectangle. For their polygonal bounded interiors \(D_j\) and orientations \(\nu_j=\pm1\), the ordinary planar boundary-degree identity gives
\[
 \sum_j\nu_j\deg(F;D_j,z)=1\quad(z\in K).
\]
The corresponding sum of G degrees is zero on \(E_{\rm out}\). Since every boundary cycle avoids K under F, each individual degree is constant on connected K. Enlarge an arbitrary compact K to a compact connected subset of \(\Omega\) if needed (cover it by finitely many small closed disks in \(\Omega\), connect those by finitely many compact paths). At least one polygon interior has odd F degree on the ENTIRE enlarged K. This is an actual affine-product degree strengthening of mere image coverage, although one cannot assert the G degree separately for that individual polygon; the G assertion concerns the oriented sum.

No triangle equation or label is asserted on the interpolating paths or polygon interiors. The actual root crossing is used to build the degree loop and its prediction-side margins; in particular the weighted class is not extended to true vertices V in \(\Omega\). Distinct adjacent cells and common-corner collapse are essential here. For C=D, the previous fixed-V cut gives coverage outside the common cell but does not provide this full traversal with a common collapse corner; the same closing construction is not justified.

## 2. One fixed missing region for the other completion

The closure of the Q images of the WHOLE selected inside class intersects \(\Gamma\) only at p. On every compact V band away from p, its exact selected roots are compact with positive Q clearance; at both V ends, all corners converge uniformly to p. Hence for each \(s_0\in\Gamma\setminus\{p\}\), a small open ball about \(s_0\) misses this entire Q closure. It also misses the G images of all sufficiently accurate polygonal loops just constructed (including the tiny corner closing segment).

Choose one such ball, small enough to exclude p, and a nonempty open subregion \(E\subset\Omega\) in it with compact closure there and positive planar area. The ball also contains an exterior point. On the ball the G winding is constant (its loop misses the ball), and is zero at an exterior point by §1. Consequently the G winding is identically zero on this SAME fixed interior region E for all sufficiently fine loops. This is stronger than simply asserting that G stays inside \(\Omega\): it cannot wind once with negative orientation around the entire Jordan interior.

## 3. Exact finite-approximant signed-area relation

Approximate the two actual parametrized arcs uniformly by piecewise-linear maps \(U_n(u),R_n(r)\) on their fixed parameter intervals. They need not yield a new square-free Jordan curve. Apply the same affine coefficients to obtain \(F_n,G_n\) on the parameter rectangle. For any fixed polygonal parameter loop \(\lambda\), sufficiently accurate approximation preserves all foregoing compact-target windings and the fixed missing-ball margin. The composed paths \(U_n\circ\lambda,R_n\circ\lambda\) are piecewise linear after subdivision at the arc mesh. Each is a closed path through one parametrized interval, so its signed area integral vanishes: the pulled-back one-dimensional form has a primitive on that interval and the parameter begins and ends at the same value.

For V right, the coefficient matrix \(\begin{pmatrix}a&b\\ b&a\end{pmatrix}\) is unitary since \(|a|^2+|b|^2=1\) and \(\overline a b+\overline b a=0\). Thus along each piecewise-linear path
\[
 \overline F_n\,dF_n+\overline G_n\,dG_n
   =\overline U_n\,dU_n+\overline R_n\,dR_n .
\]
Taking half of the imaginary integral on the closed loop gives the EXACT zero signed-area sum. For V acute the corresponding identity is
\(\overline F_n\,dF_n-\overline G_n\,dG_n
=\overline U_n\,dU_n-\overline R_n\,dR_n\)
(or its negative after swapping the input labels), so their signed areas agree. At a differentiable piece the two planar Jacobian determinants are respectively negatives in the diagonal case and equal in the leg case: for the former \(\overline a b=-\eta i/2\) and \(\overline c d=\eta i/2\); for the latter both equal \(-1+\eta i\). This is a finite-approximant orientation identity, not an assertion that the original Jordan arcs are rectifiable.

For a closed polygonal image its signed area integral equals the integral of its integer winding function \(w(z)\) with respect to planar Lebesgue area, even for self-intersections (decompose into oriented simple cycles or use the polygonal degree formula). These functions have finite integrals and compact support. Consequently for each such polygonal loop and affine approximation:
\[
 \int w_{F_n}\,dA+\int w_{G_n}\,dA=0\quad (V\text{ right}),
 \qquad
 \int w_{F_n}\,dA=\int w_{G_n}\,dA\quad (V\text{ acute}).
\]
Equivalently these are signed-degree-area relations for the oriented sum of parameter polygon domains. No original-curve signed area primitive has been invoked.

## 4. Measure-zero boundary and an exact finite area-defect inequality

Square exclusion implies planar Lebesgue measure \(|\Gamma|=0\). Indeed if a compact measurable A has positive measure, continuity of translations of its indicator in \(L^1\) gives arbitrarily small nonzero t for which
\[
 A\cap(A-te_1)\cap(A-te_2)\cap(A-t(e_1+e_2))
\]
has positive measure: the measure lost from A is at most the sum of the three translation symmetric differences, tending to zero. Any point in that intersection gives four distinct square vertices in A. Apply to \(A=\Gamma\). Thus the area of shrinking metric collars \(N_\delta(\Gamma)\) tends to zero.

Choose sequences of loops from §1 with shrinking corner neighborhoods and arbitrarily fine interpolation, then polygonal arc approximations accurate enough that:
- \(w_F=1_\Omega\) outside \(N_\delta(\Gamma)\), by the straight homotopy to one entire positive boundary traversal;
- \(w_G=0\) outside \(\Omega\cup N_\delta(\Gamma)\), by the inside-open-path and small-closing homotopy;
- \(w_G=0\) on the fixed positive-area interior patch E from §2.

Here \(w_F,w_G\) refer to the FINITE polygonal approximants, and \(\delta\to0\). All support margins can be imposed simultaneously at each step. These are winding assertions away from the shrinking collar, not convergence of signed-area integrals on the collar.

For V right define the three nonnegative, finite quantities
\[
 A_\delta=\int_{N_\delta(\Gamma)}(w_F)^-\,dA,\quad
 B_\delta=\int_{\mathbb C\setminus\Omega}(w_G)^-\,dA,\quad
 C_\delta=\int_{\Omega\setminus E}\big((w_G)^--1\big)_+\,dA
\]
where \(w^-=\max(-w,0)\). The exact area relation of §3 implies the genuine finite inequality
\[
 A_\delta+B_\delta+C_\delta
 \ \ge\ |E|-|\Omega\cap N_\delta(\Gamma)|.
\]
Indeed \(\int w_F\ge|\Omega|-|\Omega\cap N_\delta|-A_\delta\), and
\(\int w_G\ge-(|\Omega|-|E|)-B_\delta-C_\delta\), since G winding vanishes on E. Add and use zero signed-area sum.

The right-hand side tends to the strictly positive area of E. Thus every such approximating sequence must have persistent negative F collar winding mass, or negative exterior G winding mass, or excess negative multiplicity of G inside (integer winding at most -2), in the quantitative sum sense. This is a necessary oriented-area obstruction on actual affine degree data, not merely convex relaxation. It does not use an unproved signed-area convergence assertion.

For example, if one could establish uniformly bounded absolute F and G winding multiplicities, with \(w_G\ge-1\) on \(\Omega\), the collar measure-zero conclusion would make A and B tend to zero and C vanish, giving contradiction. More minimally it suffices to prove small negative F collar mass, small negative exterior G winding mass, and small excess negative G multiplicity integral. A bare degree-one F sheet or a curve G inside \(\Omega\) gives none of these three bounds. Even an area identity with no collar loss would force excess negative G multiplicity rather than immediately prove impossibility: a path within a Jordan disk can wind clockwise repeatedly. It must NOT be assumed simple or orientation-preserving. The leg case has equal signs of signed areas, and the specific negative-area argument above is for the diagonal/right-angle case.

## 5. Why the limiting area step is not automatic

A boundary of measure zero alone does not bound winding multiplicities on a thin collar, or the signed area primitive of tiny boundary subarcs. For a finite illustration, take a simple inward polygonal spiral making m turns in an annulus of radii r/2 to r, followed by a disjoint close outward return branch (a thin spiral strip). Its Jordan boundary consists of polygon segments and has measure zero. The inward branch closed by the radial endpoint segment winds m times around the central disk of radius r/2 (split at the radial closures into successive simple loops), so its winding mass there is \(m\pi(r/2)^2\), despite total diameter at most 2r. One may insert countably many such disjoint thin strips in disks tending to a support point, with \(m_nr_n^2\) arbitrarily large, preserving a simple boundary by disjoint local arc replacements and shrinking diameters. The boundary is a countable union of polygonal arcs and its limit point, still measure zero. These examples do not claim square exclusion; they refute only deducing uniform winding integrability from area-zero/support geometry.

An alternate regularization idea is to approximate \(\gamma\) smoothly and solve the perturbed exact affine equation \(F_n(u,r)=\gamma_n(s)+\xi\) on a compact actual isolator, with a small generic constant residual shift \(\xi\). Degree and Sard for the smooth approximant can give regular root crossings, and the open crossing's F signed-area integral is exactly that of the target arc by the one-dimensional pullback, even with arbitrary backtracking in s. But the near-p closing segments then contribute area primitives of the small U,R subarcs. Their diameters tend to zero, not necessarily their signed winding-area integrals. Choosing the approximation after the compact band does not furnish a uniform primitive bound. This avenue has the same missing quantitative requirement unless an extra geometric estimate is proved.

Finally, extending the two arcs to their complete exterior-pocket Jordan loops by hull chords does not automatically permit a protected intersection-degree comparison. The chord interiors are NOT on \(\Gamma\). A configuration on an added chord face can have both predictions on \(\Gamma\) without being a four-contact square on the original curve, so square exclusion no longer supplies that face clearance. The inherited marker/weight also need not extend over the new faces. Likewise a convex hull inequality or even set-level affine coverage does not control the winding defect A,B,C. A separate actual geometric obstruction is required.

The remaining research target is to prove one of the missing winding/multiplicity constraints using the actual disjoint pocket arcs, inside-sign geometry and original selected continuation, or derive another contradiction without these area bounds. Neither the unrestricted square-peg conjecture nor the ordinary degree topology has been Lean-verified here.
