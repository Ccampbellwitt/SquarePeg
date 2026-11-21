# Square Peg research — Round 294–297: certified nested degree and an extra non-type-I square

## Goal and caution
This concerns the explicit Jordan curve made of two nested spiral strands, **not** a proof for arbitrary Jordan curves. It provides a computer-assisted, boundary-based Brouwer-degree calculation on nested regions and uncovers a square whose boundary order differs from the square's cyclic vertex order. All certified results depend on accurate execution of the included `mpmath.iv` implementation, which uses outward-rounded interval bounds and interval-validated inverse brackets.

## Definitions
For `t,u≥0`, let

\[r(t)=(\log(e+t))^{-1},\quad q(u)=\tfrac12(r(u)+r(u+2\pi)),\quad A(t)=r(t)e^{it},\ B(u)=q(u)e^{iu}.\]

Take `a=A(t)`, `b=B(u)`, `c=(1+i)b-ia`, `d=(1-i)a+ib` and define `G(t,u)=(f(c),f(d))`. For `0<|z|<q(0)`, the smooth local zero-set function is

\[ f(z)=\cos\tfrac{T_A(|z|)-T_B(|z|)}2-\cos\left(\arg z-\tfrac{T_A(|z|)+T_B(|z|)}2\right),\]

where `T_A(R)=exp(1/R)-e` and `T_B(R)=q^{-1}(R)`. The zeros of `f` in the punctured disk are exactly the two spiral strands; `f` can be used for degree computations on regions where the completed corners avoid the origin and remain below `q(0)`.

Introduce `v=u-t` and the nested domains

\[D_T=\{(t,v): 27<t<T,\; 1.65<v<1.95\},\qquad T\in\{29,35,42\}.\]

On the largest domain, `27≤t≤42`, `28.65≤u=t+v≤43.95`. By triangle and reverse-triangle inequalities, using monotonicity of `r,q`, the completed corners satisfy **for every point of the domain**

\[0.06730<|c|<0.69493,\qquad 0.08921<|d|<0.69987<q(0)=0.7275429263\ldots .\]

Hence `G` is defined and continuous throughout each nested domain, and topological degree applies if `G` avoids zero on its boundary.

## Interval-winding certification
Each of the four oriented boundary edges is adaptively divided into intervals in `(t,v)` coordinates. For varying `t` at fixed `v`, the `(t,u)` interval enclosure includes the correlation `u=t+v` conservatively; similarly for varying `v`. On an accepted segment `I`, the program proves by outward-rounded interval arithmetic that the entire `G(I)` lies inside a convex rectangle in the target plane that excludes the origin. Thus the actual image arc is homotopic to the chord between endpoint images through maps avoiding zero. Summing chord argument increments therefore computes the *exact* integer winding/degree for that boundary, subject to verified interval arithmetic implementation.

Results from `square_peg_round294_three_nested_degrees.py`:

| Domain | Certified degree | Accepted boundary intervals | Subdivisions |
|---|---:|---:|---:|
| `D_29` | +1 | 926 | 670 |
| `D_35` | +2 | 3,851 | 3,595 |
| `D_42` | +3 | 7,530 | 7,274 |

The internal boundaries `t=29`, `t=35` also avoid zero by the interval certificates, so degree additivity gives:

\[\deg(G,D_{35}\setminus\overline{D_{29}},0)=+1,\qquad \deg(G,D_{42}\setminus\overline{D_{35}},0)=+1.\]

This is degree flux over **parameter strips**, not a proof of an intrinsic parity charge at the spiral singularity.

## Three isolated zeros inside `D_42`

The following approximate `(t,u)` coordinates are roots of `G` (all numerical centers; the first and third are previously certified exact-square roots and the middle was additionally certified by a new interval degree +1 in a small box):

| Root | t | u | t/u region | Pattern | Local degree |
|---|---:|---:|---|---|---:|
| 1 | 27.438856003134 | 29.246120210218 | `D_29` | type I, pattern AABB | +1 |
| 2 | 30.843733473022 | 32.551503088805 | `D_35\setminus D_29` | NOT type I, alternating placement | +1 |
| 3 | 40.960704444102 | 42.737091885649 | `D_42\setminus D_35` | type I, pattern AABB | +1 |

For the middle root, completed corners have strand coordinates approximately:

- `a=A(30.84373347)`
- `b=B(32.55150309)`
- `c=A(21.57976886)`
- `d=B(19.52776547)`

The Jordan-curve traversal goes inward along A and outward along B, so the four vertices occur in boundary cyclic order `c,a,b,d`. But the vertices of the geometric square occur in plane cyclic order `a,b,c,d`. These orders are **not cyclically equivalent**. The two-point completion map thus counts an extra geometrically valid, non-order-preserving square. Local interval degree +1 was verified around `(t,u)=(30.8437334730,32.5515030888)` in a box of halfwidth `0.01` and also `0.02`.

These three isolated zeros provide index `+3`, consistent with the certified total +3. **They do not establish that there are only three roots in `D_42`**: additional zeros could occur with total signed degree zero, and the computed degree counts all zero types, not only type I.

## Research significance
1. Nested degree flux is **actually calculable** on a scale-limited region of this rough spiral, using certified boundary evaluations rather than enumerating all roots.
2. A non-order-preserving square can contribute odd integer degree between consecutive type-I square roots; raw degree does not equal the mod-2 count of type-I squares.
3. Broader unstructured parameter rectangles approach tiny completed-corner radii; the spiral defining function then oscillates extremely rapidly, explaining why coarse sampled windings previously gave contradictory integers.
4. To build a type-I parity law, the next step is to define an order-preserving subset of the two-point parameter space or subtract the non-type-I contributions rigorously, while controlling its new boundary terms.

## Reproduction
Run `python /mnt/data/square_peg_round294_three_nested_degrees.py`; dependencies are scipy and mpmath. The core interval routines are in `square_peg_round291_certified_winding.py`, and the correlated-coordinate interval subdivisions are in `square_peg_round294_strip_certificate.py`.