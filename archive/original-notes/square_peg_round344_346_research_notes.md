# Square Peg Conjecture research — Rounds 344–346

19 October 2026. **Status:** rigorous mathematical deductions plus reproducible outward-rounded interval *computations* for an explicit family. These are conditional on correct implementation and are not independently formally verified. The Toeplitz Square Peg Conjecture for all Jordan curves remains open. We do not enumerate inscribed squares.

## Reference theorem and main experiment

Use C. Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths*, arXiv:2301.01340: for a Jordan curve containing no inscribed square, the map obtained by testing both corners of a completed square on any fixed nonzero boundary-parameter separation has **odd winding** about the origin. Any even, zero-free fixed-separation map therefore proves an inscribed square exists.

Let

    gamma_e(t) = (3(1+e sin(3t)) cos t, (1+e sin(3t)) sin t),
    t in R/(2pi Z), 0 <= e < 1,

and pair `a=gamma_e(t)`, `b=gamma_e(t+pi/2)`; set `w=b-a`, `c=a+Jw`, `d=b+Jw`, `J(x,y)=(-y,x)`.

For a point `z=(x,y)`, write `X=x/3`, `Y=y`, `r=hypot(X,Y)`; for `r>0` write `S=(3X^2Y-Y^3)/r^3=sin(3 arg(X+iY))`. Put

    f_e(z) = r / (1+e*S) - 1; and f_e(0)=-1.

This is continuous, strictly negative inside the Jordan domain, zero on gamma_e, and positive outside (because the radial boundary function is strictly positive). Continuity at the origin follows from `1+e*S>=1-e>0`. Define the completed-corner target map

    G_e(t) = ( f_e(c_e(t)), f_e(d_e(t)) ).

For e=0 this has the same winding as the ellipse's quadratic defining-function target `(X_c^2+Y_c^2-1, X_d^2+Y_d^2-1)`, because each quadratic coordinate is the radial coordinate times a positive factor `r+1`. Direct algebra gives

    G0_quadratic(t) = ((52+24 cos(2t)+56 sin(2t))/9,
                     (52-24 cos(2t)+56 sin(2t))/9).

The target ellipse encircles zero **twice**, with winding `+2`. Its components never vanish simultaneously.

### Interval homotopy certification

`square_peg_round344_interval_homotopy.py` covers the entire rectangle `[0, 6.283185307179587] x [0,E]` by adaptive closed boxes using `mpmath.iv` outward-rounded interval evaluation. The angle interval includes one full period. On each accepted box the program proves either `f_e(c)>margin`, `f_e(c)<-margin`, `f_e(d)>margin`, or `f_e(d)<-margin` everywhere on that box. Therefore G has no simultaneous zero over the entire homotopy. For region boxes where r may include zero, the code uses a safe `sin(3 theta) in [-1,1]` enclosure, or the radial inequality `r < 1-e` to prove strict interior. It does **not** mistake the origin for a boundary point.

Verified program outputs:

* `E=0.95`, `margin=0.1`: **7,858 accepted interval boxes**, maximum refinement depth 20. On every `(t,e)` at least one coordinate of the target has absolute value strictly greater than 0.1. Computed minimum local certified component clearance > 0.100106.
* `E=0.9999`, `margin=0`: **5,640 accepted boxes**, maximum depth 21, and no simultaneous zero.
* Homotopy invariance therefore gives `wind(G_e,0)=+2` for each `0<=e<=0.9999` (and the full range e<0.9999 by containment), with the stronger uniform target clearance for `0<=e<=0.95`.

The family loses its Jordan property at `e=1`, so the computation does **not** cover that endpoint or automatically establish a theorem for all `0<=e<1`.

### Uniform rough-neighborhood corollary (E <= .95)

For `0<=e<=0.95`, set `R(theta)=1+e sin(3theta)`. Its minimum is >=0.05, and `|R'|<=2.85`. The defining function f_e, expressed in elliptic coordinates `(x/3,y)`, has gradient norm bounded by

    |grad f_e| <= 1/R + |R'|/R^2 <= 20+1140=1160.

This extends to a global Lipschitz bound, including the origin. Since f_e vanishes on the boundary, any point with `|f_e(z)|>.1` lies Euclidean distance strictly greater than `.1/1160` from the boundary (with its interior/exterior sign encoded by f_e). Consequently the **signed Euclidean distance** completed-corner map has norm strictly greater than `.1/1160`, uniformly over `t,e`.

If two positively oriented Jordan parametrizations alpha,beta satisfy `||alpha-beta||_infty<=eta`, their signed Euclidean boundary distances at any fixed point differ by at most `3 eta`. Justification: unsigned distance-to-boundary functions differ by <=eta; if the signs differ, the point is within eta of the first boundary because the straight-line homotopy of parameter-matched curves avoids any point farther than eta, so inside/outside membership agrees there. The second boundary is then at distance at most 2eta, giving a signed difference <=3eta.

Both completed corners move by at most `(1+sqrt(2))eta`. Hence for the 2D signed-distance target the uniform perturbation bound is

    ||G_signed,beta - G_signed,alpha|| <= sqrt(2) (4+sqrt(2)) eta.

At `eta=10^-5`, RHS < 0.0000766, whereas `.1/1160` is > 0.0000862. Thus target maps remain zero-free under straight-line target homotopy, and retain the same even winding `+2`.

**Conditional explicit theorem**: every positively oriented Jordan parametrization beta with

    ||beta-gamma_e||_infty < 0.00001

for *some* `e in [0,0.95]` contains a nondegenerate inscribed square, with no assumption of smoothness, bounded variation, star-shapedness, nesting of domains, or central symmetry for beta.

For a concrete highly irregular beta, take the shear homeomorphism `(x,y) -> (x+h(y), y)` where h is continuous, supported in a small interval of y values around 0, and `||h||_infty <= 10^-6`. Choose h to have disjoint zigzag supports approaching y=0, with amplitude `10^-6/n` and 2^(n^2) oscillations in its n-th support. Then h has infinite p-variation on the support for every finite p>=1, while gamma_e has a parameter subarc with strictly increasing y through that support. The sheared Jordan curve has infinite p-variation for every finite p but retains the certified winding +2. The small support and amplitude guarantee the shear is a homeomorphism; it does not preserve central symmetry or nesting in general.

### Antipodal target pairing and its limit

**Lemma:** For any zero-free continuous loop `G:S1->R2\{0}` of odd winding, some antipodal starting parameters have negatively collinear target vectors:

    exists t and lambda>0: G(t+pi)=-lambda G(t).

Proof: choose a continuous angle lift phi(t) to the universal cover, `phi(t+2pi)=phi(t)+2pi k`. Let `D(t)=phi(t+pi)-phi(t)`. Then `D(t)+D(t+pi)=2pi k`. By the intermediate value theorem, there is t with `D(t)=k pi`. If k is odd, the target directions oppose. Contrapositively, if no antipodal pair points along opposite rays, winding is even.

The stronger (easy to certify) condition `G(t) dot G(t+pi)>0` for all t also implies even winding. `square_peg_round345_antipodal_audit.py` verifies this via interval arithmetic for the family `0<=e<=0.05` using 264 accepted boxes and strict positive certified lower bound >0.000216.

The antipodal-positive-dot test fails for larger distortions (e.g. e=0.1, numerically some dot products become negative), **even while the validated winding homotopy remains +2 as far as e=0.9999**. Therefore direct zero-avoiding homotopy is a substantially stronger computational strategy than insisting on approximate central symmetry or positive antipodal dot products.

## Significance and limitations

This is not a universal proof and is not a new proof of the fact that each smooth curve gamma_e contains a square (known by existing smooth-curve theorems). The specific **uniform zero-free homotopy and even winding**, certified for almost the full range of large noncentral distortions, is the quantitative result, and the rough-neighborhood theorem extends it beyond smooth/finite-variation settings.

A general strategy would find *curve-dependent paths* in the space of chord configurations (or controlled reference curves) along which the completed-corner target avoids zero. The major missing fact is that arbitrary Jordan curves need not admit such paths from a reference of even winding, and the clearance may vanish at tiny features. This is a precise limitation; a deformation of curves can cross target zeros before reaching the desired endpoint, which does not prove a square on that endpoint.