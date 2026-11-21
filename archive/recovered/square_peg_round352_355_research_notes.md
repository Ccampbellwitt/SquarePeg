# Square Peg Conjecture research — Rounds 352–355
**Date:** October 19, 2026. **Status:** Exact analytic one-scale winding / long-chord certificates, NOT a proof of the unrestricted conjecture. No square enumeration.

## 352. Counterexample to the proposed universal two-scale-difference principle
For the CCW unit circle `gamma(t)=(cos t,sin t)` and quadratic defining function `f(z)=|z|^2-1`, take `a=gamma(t)`, `b=gamma(t+d)`, `c=a+J(b-a)`, `z=b+J(b-a)`. Then exactly

`G_d(t)=(2-2(cos d+sin d), 2-2(cos d+sin d))`, constant in t.

This target loop is zero-free and has winding 0 for every `d in (0,2*pi)` except `d=pi/2`, where the target vanishes for ALL t and the unit circle inscribes squares. Thus the proposed universal claim that every square-inscribing Jordan curve must have *two zero-free separation loops with different winding numbers* is false. The **one-scale even-winding** criterion remains valid through Hugelmeyer's odd bad-wrapping theorem (2023).

## 353. Sharp metric, winding-zero certificate
Let `Gamma` be a positively oriented Jordan curve with Euclidean diameter `D` and `K=conv(Gamma)`. Fix an essential continuous selection of ordered boundary pairs `a(t),b(t)` (e.g. `a(t)=gamma(t)`, `b(t)=gamma(t+d)`, with `0<d<2*pi`). Let `s(t)=|b-a|`. For the left-side completed corners `c=a+J(b-a)` and `z=b+J(b-a)`,

`|c-b|=|z-a|=sqrt(2)*s(t)`.

The convex hull has the same diameter D as Gamma. Therefore **if `min_t s(t)>D/sqrt(2)`**, both corners are outside K for every t, and the signed-distance target loop is in the positive quadrant; its winding is zero. A hypothetically square-free Jordan curve would have odd winding; hence Gamma contains an inscribed square. The 1/sqrt(2) distance threshold is optimal for this argument (the four vertices of a square of side s lie in a convex set of diameter exactly sqrt(2)s).

Sharper, define `e(x)=max_{y in Gamma}|x-y|`. A sufficient condition is

`sqrt(2)|b-a| > max(e(a),e(b))` for all t.

For fixed pairing, this is stronger than using global D and also does not require signed-distance calculations. Continuous selections are allowed as long as the pair loop represents degree one around the ordered-pair cylinder. The metric criterion may fail even for standard ellipses, however (see section 355).

Quantitative robustness: if `s_min>D/sqrt(2)` and `||beta-gamma||_infty<eta`, then `s_beta,min>=s_min-2eta`, `D_beta<=D+2eta`, so it still satisfies the same certificate whenever

`eta < (s_min - D/sqrt(2))/(2+sqrt(2))`.

## 354. Exact quarter-turn winding for *all* noncircular ellipses
Let `E_q(t)=(q cos t,sin t)` with q>1, and `f_q(x,y)=x^2/q^2+y^2-1` (negative inside). Fix angle separation `d=pi/2`. Put

`K0=(q-1)^2(q^2+q+1)/q^2`,
`A=(q^2-1)/q`,
`B=(q^2-1)(q^2-q+1)/q^2`.

Direct square-completion algebra yields

`f_q(c(t))=K0+A cos(2t)+B sin(2t)`,
`f_q(z(t))=K0-A cos(2t)+B sin(2t)`.

In coordinates `U=(f_q(c)+f_q(z))/2`, `V=(f_q(c)-f_q(z))/2`, the target is the ellipse

`(U,V)=(K0+B sin 2t,A cos 2t)`.

The identities

`B-K0=2(q-1)/q^2 >0`,
`A^2-B(B-K0)=(q-1)^3(q+1)(q^2+2)/q^4 >=0`

prove the origin lies strictly inside this target ellipse and the closest target point in the *original (f(c),f(z)) coordinate norm* is at `sin 2t=-1`, with exact clearance

`min_t ||G_{q,pi/2}(t)||_2=2sqrt(2)(q-1)/q^2`.

Its winding is **+2**, since the (U,V) parameter circle is traversed clockwise twice and the linear change (F_c,F_z)->(U,V) reverses orientation. This is a one-scale *even* winding certificate for every ellipse q>1. It degenerates at q=1 because every t directly yields a square at d=pi/2.

## 355. A two-chart **uniform** even-winding atlas across aspect ratios 1:1 to 3:1
A single uniform quarter-turn clearance fails as q->1, but a DIFFERENT separation works near the circle. This is a finite-atlas argument, not the now-disproved universal two-scale-difference claim.

**Chart A (`1<=q<=2`, separation pi):** `b=-a`, normalized square-completed coordinates are

`M_c = [[1, 2/q],[-2q,1]]`, `M_z=[[-1,2/q],[-2q,-1]]`.

Each symmetric matrix `N=M^T M-I` has

`trace N=4(q^2+q^(-2))<=17`,
`det N=16-4(q-q^(-1))^2>=7`.

Since N is positive definite, its least eigenvalue >=det/trace >=7/17. Consequently, **both corners are strictly outside** the ellipse, with `f_q(c),f_q(z)>=7/17`. Their Euclidean *signed boundary distances* are both >=`sqrt(24/17)-1`, and the signed-distance target has norm at least

`m_A=sqrt(2)*(sqrt(24/17)-1)=0.266122538...`.

**Chart B (`3/2<=q<=3`, separation pi/2):** the exact quarter-turn norm is `2sqrt(2)(q-1)/q^2`, at least `4sqrt(2)/9` on this range. Hence at least one completed corner has `|f_q|>=4/9`. Since `q>=1`, the normalized radius `r_q=sqrt((x/q)^2+y^2)` is 1-Lipschitz in Euclidean distance, so the corresponding *signed Euclidean boundary distance* has absolute value >=`sqrt(13)/3-1`. Thus the signed-distance target has norm at least

`m_B=sqrt(13)/3-1=0.201850425...`.

The signed-distance loop has the same winding as the f_q loop, since the target coordinates have the same zeros/signs and componentwise straight-line interpolation is zero-free when either target avoids zero.

**Uniform perturbation:** For two parameter-matched, positively oriented Jordan curves gamma, beta at sup distance eta, their signed boundary distance functions differ at every point by <=3eta; each completed corner moves by <=`(1+sqrt(2))eta`. Therefore their 2-component completed-square target maps differ by <=`sqrt(2)(4+sqrt(2))eta` in Euclidean norm.

At `eta=1/40=0.025`, this is `0.191421356...`, strictly below `m_B` by `0.010429...`, and also below `m_A`. Hence:

**THEOREM (exact analytic deduction from Hugelmeyer 2023):** Every positively oriented Jordan parametrization beta satisfying

`min_{q in [1,3]} sup_t |beta(t)-(q cos t, sin t)| < 1/40`

**contains a nondegenerate inscribed square**. For q<=2 take d=pi, target winding zero. For q>=1.5 take d=pi/2, target winding +2. The ranges overlap so they cover all q in [1,3]. No square counting, finite regularity, or explicit square location is needed. The result improves this project's previous `0.01` guarantee around the 3:1 ellipse, but should not be represented as stronger than all known C0-neighborhood results such as Chambers 2022.

**Why the metric certificate is not enough:** On the ellipse q=3, fix `a=(0,1)` and write an arbitrary partner `b=(3 cos u,sin u)`, `c=cos u`, `s=sin u`. The boundary point `x=(-3 sign(c),0)` satisfies

`|b-x|^2-2|b-a|^2=8s^2+18|c|+4s-2 >0`

for all u (by cases `|c|>=1/4` and `<1/4`). Therefore `e(b)>=|b-x|>sqrt(2)|a-b|` for every possible partner b. Not even an adaptive chord pairing can pass the local eccentricity-escape criterion at this starting point! Yet the one-scale winding+2 certificate still succeeds. This confirms that geometric escaping and even winding are complementary mechanisms.

### General finite-atlas lemma
If a compact family F of positively oriented Jordan parametrizations has the property that for each reference curve there is at least one zero-free fixed-separation completed-square map of even winding, then F admits finitely many reference loops covering it by open C0-neighborhoods, hence a *uniform positive* C0-thickness around F in which every Jordan curve inscribes a square. The proof is the continuity of the signed-distance target, compactness of F, and finite-subcover arguments. This is a useful certificate scheme; it does NOT prove that every Jordan curve admits such a loop (which would solve the conjecture).

## Next research target
Implement a certified parameterized **scale atlas for geometrically complicated, not-nearly-smooth families**, using interval estimates for `(t, curve-shape parameters)` and allowing more than one chord separation. Find conditions guaranteeing such an atlas from the chord geometry, not simply assuming each reference curve already has even winding. The universal problem remains open.

## Sources
- Cole Hugelmeyer, *Inscribed Squares and Relation Avoiding Paths*, 2023, https://arxiv.org/abs/2301.01340. Odd bad-wrapping theorem.
- Gregory R. Chambers, *On the square peg problem*, 2022, https://arxiv.org/abs/2203.02613. Existing quantitative C0-neighborhood result.
- Survey by Benjamin Matschke, *On the Square Peg Problem and Its Relatives*, https://pure.mpg.de/rest/items/item_3398432_3/component/file_3398433/content . Existing open dense classes and other geometric conditions.