# Local negative prediction degree with actual adjacent pockets

**Exact local countermodel, NOT a square-free curve or globally odd continuation.** This tests the missing winding bound in affine-degree-area-defect. Use right-angle completion
\[
 a_0=(1+i)/2,\ b_0=(1-i)/2,\quad F=a_0U+b_0R,\quad G=b_0U+a_0R .
\]
On the radius interval \(I=(.71,.72)\), put \(r_1=.712,r_2=.715,r_3=.718\) and
\[
 \Delta(r)=\pi/2+(r-r_1)(r-r_2)(r-r_3).
\]
All terminating decimals are exact rationals. Let \(\varphi\) be affine with \(\varphi(r_1)=-2\pi/3,\ \varphi(r_3)=-5\pi/9\); its derivative is \(500\pi/27<60\). We will realize independent branches \(U(r)=re^{i\varphi(r)}\), \(R(s)=se^{i(\varphi(s)+\Delta(s))}\) on two adjacent support-free arcs of a single Jordan curve.

## 1. Hull and actual pockets

Set \(\alpha=\pi/12,\ P_-=e^{-i\alpha},P_+=e^{i\alpha},p=.99\) (real). Let H be the convex hull of the unit-circle major arc with angles \([\alpha,2\pi-\alpha]\), p, and two spikes \(F_j=(1+i)U(r_j)\), \(j=1,3\). These spikes have radii in (1,1.02), angles \(-75^\circ,-55^\circ\). Each is exposed in its own radial direction: the other spike projects by at most \(1.02\cos20^\circ<1\), and all unit-circle points and p have projection at most 1. The supporting segments \(P_-p,pP_+\) persist after adding spikes. Their outward normals are \(n_\pm=(\sin\alpha,\pm(.99-\cos\alpha))\). Spike projections are bounded by \(1.02(.26\cdot .6+.03)<.19\), less than face value \(.99\sin\alpha>.24\). Before adding spikes these faces are supporting because their normal angles lie on the missing circular cap, with the corresponding nearer cap endpoint giving the maximum on the major arc. H contains the disk of radius \(\cos\alpha>.96\).

Form an initial Jordan curve by:
- C from \(P_-\) radially to \((1/2)e^{-i\alpha}\), along radius-1/2 circle to angle \(-\alpha/2\), radially to \(.9 e^{-i\alpha/2}\), then straight to p.
- D from p radially to \(1/2\), along radius-1/2 circle from angle 0 to \(\alpha\), then radially to \(P_+\).
- The remaining convex-boundary arc from \(P_+\) to \(P_-\) through the two spikes.

These detours are simple and disjoint except at p: C angles strictly negative except p, D angles nonnegative; within C its last segment lies in the sector \([-\alpha/2,0]\) and meets the preceding ray only at its start. Their open arcs lie strictly in H by radius bounds and segments from interior points to prescribed supporting endpoints. The outer hull arc is disjoint from them except at endpoints, so this curve is Jordan with hull H. C,D are adjacent maximal support-free cells, with common closure exactly p. Their respective hull-chord Jordan loops bound exterior pockets with disjoint interiors. The curve avoids the open radius-1/2 disk, and its lifted polar angle about 0 gains \(\alpha,\alpha,2\pi-2\pi/12\) on these respective paths, totaling \(2\pi\); therefore that disk belongs to its interior.

Apply a radial circle-family homeomorphism \(re^{i\theta}\mapsto re^{ih_r(\theta)}\), identity for \(r\notin[.6,.85]\). On I send the rays \(-\alpha,0\) to the real lifted angles \(\varphi(r),\varphi(r)+\Delta(r)\), interpolate linearly and strictly increasingly on the complementary angle intervals, and extend with lift periodicity \(2\pi\). Extend the target functions continuously to \(-\alpha,\alpha\) (base angle, angular gap) at .6,.85 by interpolation outside I. The gap stays in (0,2π), so the circle maps and inverses depend continuously on r and give an ambient homeomorphism. Its support is strictly inside H. Thus all supporting contacts and actual exterior pockets persist, and the two inward radial branches now give the prescribed U(r),R(s) on I. Both radius parameters are reversed relative to positive boundary motion, preserving the product orientation. The open disk \(|z|<1/2\) stays inside.

## 2. Exact local negative degree and genuine true triangles

On \(I^2\) consider \(G(r,s)=b_0 U(r)+a_0R(s)\). A zero requires r=s by equal coefficient magnitudes, then \(e^{i\Delta(r)}=-b_0/a_0=i\). In this range the three exact zeros are \((r_j,r_j)\). At a zero \(R=iU\) the real Jacobian sign follows from
\[
 \det_{\mathbb R}(G_r,G_s)
 =\operatorname{Im}\left[-|b_0|^2(1-ir\varphi')(1+ir(\varphi'+\Delta'))\right]
 =-|b_0|^2r\Delta'.
\]
The three local signed degrees are -1,+1,-1 in increasing j. Choose a simple polygon dogbone domain \(D_{\rm par}\Subset I^2\) enclosing first and third zeros and excluding the middle one (two small polygon disks joined by a thin corridor off the diagonal). Its boundary is clear. Then ordinary signed degree gives
\[
 \deg(G;D_{\rm par},0)=-2
\]
and the same value throughout a neighborhood of 0 by compact boundary clearance.

In fact the WHOLE image of \(I^2\) under G lies inside the actual Jordan interior, not merely the convex hull: \(|U(r)-U(s)|<(1+.72\cdot60).01=.442\), and \(|G(s,s)|\le |a_0|s|\Delta(s)-\pi/2|<10^{-6}\). Thus \(|G(r,s)|\le |b_0||U(r)-U(s)|+|G(s,s)|<.32<1/2\). The simple parameter dogbone boundary maps to a loop wholly inside the Jordan domain with winding -2 about 0.

At the first and third zeros, \(F=(1+i)U(r_j)\) is the exact spike \(F_j\), which belongs to the actual curve as a supporting vertex. These are genuine positive right-isosceles triangles with wide-role candidates U,R, true right angle V=F_j and strictly inside prediction Q=0. No assertion about true V at the middle zero is needed.


## 3. Make both true observers wide without changing the degree

Apply a further ambient annular twist \(T(z)=e^{2\pi i f(|z|)}z\) with f equal to an integer m for radius at most .87, 0 for radius at least .92, linear between. This homeomorphism is identity on the inner disk (integer full turn) and on the outside. Its support is strictly in H; support contacts and the two adjacent pockets persist. All points used on I, all V=F_j, and Q=0 are fixed. The entire G map on I² and degree -2 persist.

At the two genuine triangles Γ has positive cyclic order U,R,V. The opposite arc R→V missing U crosses the twisting annulus once outward on D's return branch; its positive-boundary true winding about U changes by -m. The opposite arc V→U missing R crosses once inward on C's first radial branch, changing its true winding about R by +m. Indeed compare each twisted annular arc piece to the original; endpoints and straight closing chords are fixed. Difference loops remain outside the disk containing the true observer and 0, so have its same winding as about 0. The full angular twist increment on an outward or inward passage is respectively \(-2\pi m\) or \(+2\pi m\). The remaining observer V is support, hence narrow. Choose sufficiently large positive integer m so both modified true-observer integers are nonzero at both triangles. The inside prediction 0 and all local exact degrees are unchanged.

Consequently pointwise/local disjoint-pocket geometry, an actual INSIDE G image on a whole parameter disk, and actual wide observations at positive-size genuine triangles do NOT imply \(\deg(G;D_{\rm par},\cdot)\ge-1\) for arbitrary simple subdomains of the parameter product. There is a persistent negative-degree-two target neighborhood. (The preceding exact construction used an analytic/piecewise Jordan arc, not a numerical approximation.)

**Scope.** This dogbone is an independently chosen local parameter subdomain. Its F image does NOT supply the retained globally odd class or its connected full boundary traversal, and the curve is not asserted square-free. The polygon loop in the conjecture's finite area-defect argument instead arises from the actual global V crossing and has F winding one on compact interior targets. That extra continuation may restrict multiplicity. Thus this example refutes the local-only bound, not such a global bound, and does not close the positive-size fourth-contact problem. See also the independent set-level affine-coverage countermodel in Erdős's note: actual arc-product coverage and inside-Q support feasibility do not themselves provide a global odd selection.
