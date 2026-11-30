# Zero-area critical curves and the winding-concentration obstruction

## Scope and known results

Li–Pan, arXiv:2609.04918, prove rectangle existence for finite p-variation p<2. Asano–Ike, Liouville regular Jordan curves, arXiv:2609.11598, Theorem 1.1 and Definition 1.2, use uniform convergence of smooth embeddings and locally uniform convergence of their Liouville primitives; Theorems 1.6–1.7 give more general sufficient criteria. Their paper explicitly discusses spirals with divergent signed area and small coils with unbounded primitive variation. We use their theorem as an external result, not a new proof of it. See also their earlier arXiv:2412.21057.

Positive planar measure is independently sufficient for square existence (a standard density argument, also discussed in the rectangular-peg literature). For a compact measurable set A of finite positive measure m, write u=(s,0), v=(0,s), and let C=A ∩ (A-u) ∩ (A-v) ∩ (A-u-v). Then |C|>=m-|A \ (A-u)|-|A \ (A-v)|-|A \ (A-u-v)|. Continuity of translation in L1 implies that the right hand side tends to m as s->0. Thus every sufficiently small positive s occurs as the side of an axis-aligned square in A. Rotating this proof gives any fixed orientation, and the convergence is uniform in orientation. This proves ordinary existence, not necessarily cyclic order along a Jordan curve.

The remaining target for ordinary existence is zero-area Jordan curves outside Liouville regularity, not merely curves with a high variation exponent. No novelty claim is made for this reduction.

## 1. Chord-closed winding representation

Let gamma_n be any sequence of smooth Jordan embeddings converging uniformly to a continuous Jordan parametrization gamma, with consistent orientation. Such smooth approximations exist classically. Write gamma_n=(x_n,y_n) and f_n(t)=integral_0^t y_n dx_n on [0,1]. For 0<=a<=b<=1 close the oriented subarc gamma_n|[a,b] by the directed straight segment gamma_n(b) -> gamma_n(a), obtaining a closed piecewise smooth path C_n(a,b). Let w_n(a,b;z) be its winding number about z outside its image, defined as zero on the path (a null set).

The winding-number form of Green's theorem gives
 f_n(b)-f_n(a) = (x_n(b)-x_n(a))*(y_n(a)+y_n(b))/2 - integral_R² w_n(a,b;z) dz.
Indeed the integral of y dx around the closed path equals minus its signed winding area; the closing segment contributes (x_n(a)-x_n(b))*(y_n(a)+y_n(b))/2. The formula applies to piecewise smooth loops with self-intersecting closing chords via the generalized Green theorem. Alternatively take simple polygonal interpolants, for which the identity follows from the oriented triangle area formula, and round the finitely many corners with arbitrarily small primitive error.

Let D_n(a,b)=diam gamma_n([a,b]). The winding function is supported inside the convex hull of the subarc: the chord is in the hull, and any exterior point admits a separating line, so the closed path has index zero there. In particular the support is contained in the disk of radius D_n about gamma_n(a), with area <=pi D_n².

Uniform convergence to gamma implies that sup_n D_n(a,b) ->0 as b-a->0, by uniform equicontinuity. All coordinate values are uniformly bounded.

## 2. A local uniform-integrability criterion

For M>0 split w into its low-multiplicity and high-multiplicity parts on |w|<=M and |w|>M. Then
 |integral w| <= M*pi*D_n² + integral_{|w|>M} |w|.
Suppose
 lim_{M->infty} sup_{n,a,b} integral_{|w_n(a,b)|>M} |w_n(a,b)| = 0.
Then the primitives f_n are equicontinuous: for a desired error choose M to control the second term uniformly, then a sufficiently short parameter span to control the first term and the straight chord contribution. They are uniformly bounded on [0,1] because f_n(0)=0 and equicontinuity over a compact interval allows a fixed finite subdivision. Arzela–Ascoli supplies a uniformly convergent subsequence with continuous limit. On R the primitives extend by f_n(t+k)=f_n(t)+k*f_n(1), so convergence is locally uniform. Hence gamma is Liouville regular and inscribes every rectangular similarity class by the external Asano–Ike theorem.

One sufficient quantitative condition is a uniform L^q bound, q>1, on the chord-closed winding functions, since the high-multiplicity tail is at most M^(1-q) times the uniform integral of |w|^q. Another is a uniform absolute bound on winding multiplicity. Neither condition follows merely from the simplicity of the open subarcs: closing with a chord can produce large winding multiplicities.

In fact only small-arc uniform integrability is needed, namely the same condition restricted to all spans <=some fixed positive delta. No assumption of finite p-variation is used in this derivation. We have not shown that this criterion covers a new class beyond Asano–Ike's existing sufficient conditions.

## 3. Necessary concentration for a hypothetical square-free curve

Suppose gamma is not Liouville regular. For *every* smooth Jordan approximating sequence, its primitives cannot be equicontinuous, since equicontinuity would give the subsequence just described. Thus there exist c>0, indices n_j->infinity and intervals [a_j,b_j] with b_j-a_j->0 such that |f_{n_j}(b_j)-f_{n_j}(a_j)|>=c. The indices can tend to infinity because any finite family of continuous primitives is uniformly equicontinuous.

Let d_j=D_{n_j}(a_j,b_j)->0. The straight chord contribution tends to zero, and for all sufficiently large j, |integral w_j|>=c/2. Consequently the essential supremum of |w_j| is at least c/(2*pi*d_j²). Moreover, for every fixed M, the signed high-multiplicity contribution satisfies
 |integral_{|w_j|>M} w_j| >= c/2 - M*pi*d_j²,
and therefore has liminf at least c/2. By passing to a subsequence one can fix the sign of the signed integral. Compactness of the parameter circle allows a_j,b_j to converge to the same parameter t*, and the spatial supports then shrink to gamma(t*). This concentration is signed: mere large absolute oscillations with cancelling signs are not enough.

Equivalently a hypothetical square-free Jordan curve must have zero image area, must be non-Liouville-regular by the cited theorem, and must exhibit such concentration for every smooth Jordan approximation sequence. This is necessary, not sufficient, for square-freeness. No contradiction with Jordan injectivity has been established: spirals and coils can have large signed winding in small neighborhoods.

## 4. Stronger zero-area convergence statement (fixed arcs)

If gamma has zero image area, for each fixed a,b the limiting chord-closed loop C(a,b) also has zero image area. For almost every z outside this image its distance from C(a,b) is positive by compactness. The straight-line homotopy between C_n(a,b) and C(a,b), with common parametrization of the chord segment, avoids z for all sufficiently large n; hence w_n(a,b;z) eventually equals w(a,b;z). If the uniform-integrability hypothesis holds, the winding integrals converge to the limiting winding integral for each fixed a,b, by Vitali convergence on a common bounded disk. This identifies the primitive limit uniquely with the limiting chord-closed winding formula; no canonical limit is asserted without uniform integrability. The equicontinuity proof above does not require zero area.

## 5. Next mathematical obligation

Connect the square-specific normalized detector to concentration of chord-closed winding. The desired result would force a nondegenerate square when shrinking arcs have winding multiplicity on the order of inverse squared diameter and retain nonvanishing signed winding area. This has not been proved. The concentration statement is not itself an index cancellation theorem and does not settle arbitrary Jordan curves. The complete argument above is paper-level, uses external measure/topology theorems, and is not Lean formalized.
