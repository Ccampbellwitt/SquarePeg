# Square Peg research — Round 287–288: 2D winding reduction

**Scope:** This is a correct two-variable encoding of mixed-strand squares on the explicitly constructed double-spiral curve, plus finite local numerical tests. It is **not** an exhaustive local type-I parity calculation and **not** a solution of the unrestricted Square Peg Conjecture.

## The canonical mixed-strand side

The curve runs inward along \(A(t)=r(t)e^{it}\), \(r(t)=1/\log(e+t)\), then outward along \(B(u)=q(u)e^{iu}\), \(q(u)=(r(u)+r(u+2\pi))/2\), and is closed by the radial segment between its exterior endpoints. In the cyclic boundary order, every four-vertex type-I square involving both strands has **one and only one adjacent pair** whose first vertex is on \(A\) and second vertex on \(B\). For the three respective strand distributions, this pair is the third-to-fourth in AAAB, second-to-third in AABB, and first-to-second in ABBB.

Use this unique pair \(a=A(t)\), \(b=B(u)\) as the starting side and form \(c=b+i(b-a)\), \(d=a+i(b-a)\). Any continuous defining function \(f\) with \(f=0\) precisely on the curve yields a two-variable zero map

\[G(t,u)=(f(c(t,u)),f(d(t,u))).\]

Every type-I square involving both strands is a zero of \(G\), and gives **exactly one** such parameter pair. Conversely, \(G=0\) always gives an inscribed geometrical square, but its four corners need **not** appear in the same cyclic order along the boundary as around the square. Consequently **a degree of \(G\) counts all its zeros, including potentially non-type-I configurations**; one must verify the boundary-order condition before equating the degree modulo two with type-I parity.

## Explicit near-tip defining function

For a radius \(0<R<q(0)\), define inverse radial parameters \(T_A(R)=r^{-1}(R)=e^{1/R}-e\) and \(T_B(R)=q^{-1}(R)\). The two boundary intersections with the radius-\(R\) circle lie at polar angles \(T_A(R)\) and \(T_B(R)\) (modulo \(2\pi\)). The difference satisfies \(0<T_A-T_B<2\pi\). The intervening angular strip in the proper orientation is inside the Jordan domain. Thus for \(z=Re^{i\phi}\) the function

\[f_*(z)=\cos\left(\frac{T_A-T_B}{2}\right)-\cos\left(\phi-\frac{T_A+T_B}{2}\right)\]

is continuous and has precisely the required sign and boundary zeros for \(0<|z|<q(0)\). We use \(f_*\) for local winding computations, avoiding unreliable signed radial-distance values that become exceptionally small deep in the spiral. Note that \(f_*\) does **not** extend continuously across the singular origin, where the polar phase oscillates infinitely.

## Two-dimensional degree

For a compact parameter rectangle \(R_0\) where the square-completion vertices stay in the domain of \(f_*\) and \(G\neq0\) on \(\partial R_0\), the Brouwer degree satisfies

\[ \deg(G,R_0,0)=\operatorname{wind}(G(\partial R_0),0). \]

If the zero set is finite and transverse, this equals the sum of the signs of \(\det DG\) at all zeros. Its reduction modulo two counts all zeros of \(G\) in the box. **For type-I parity specifically**, we must exclude/segregate non-cyclic zero types before applying the count.

## Numerical tests

The accompanying Python program evaluates local \(G\) and its Jacobian at eight roots previously interval-verified via the original four-equation map. Three AAAB and two AABB roots have \(\det DG>0\); three ABBB roots have \(\det DG<0\). Local sampled windings are +1 and −1 respectively. All 79 previously recorded AABB roots have positive sampled two-dimensional Jacobians. These are local numerical checks, **not exhaustive or interval-certified global winding numbers**.

Sampling \(G\) on the boundaries of large rectangles fails to produce stable winding counts at practical sample resolutions; oscillatory near-zero features lead to phase jumps approaching \(\pi\). **A complete local charge would require validated boundary nonvanishing and a certified winding calculation**, e.g. interval subdivision of the entire boundary or a homotopy with explicit error bounds, together with the order-preserving classification.

## Next analytical target

At fixed large cutoff \(T\), use the canonical map on a parameter annulus/rectangle and certify its winding. Then send \(T\to\infty\), accounting for the sides of the rectangle approaching the singular origin. A stable local mod-2 charge has **not** been established. The difficulty is genuine: the normalized near-tip angular defining function oscillates, and a square-free Jordan curve could force any odd obstruction to be carried entirely by the collapsing boundary.