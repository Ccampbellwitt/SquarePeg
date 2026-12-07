# Radial profile compatibility and winding audit

Paper-level conditional geometry; Lean certifies only scalar implications.

## Tubular charge
For each nonexceptional charged strip of PR171, radial crosscuts have length >= delta(s). For 0<h<delta(s)/2, their two end pieces of length h lie in the h-neighborhood of the genuine curve. Polar Fubini gives weighted tubular cost >=4 pi h per complete turn. Disjoint strip interiors permit summation. Thus the scale winding integral is bounded by 5|E_s| plus C s^2/h times the sum over chord endpoints q of the integral of 1/|z-q| over the tubular neighborhood in B(q,2s). If local tubular area is <= C r^d h^(2-d), 1<d<2, dyadic annuli give a bound C s^2 (s/delta(s))^(d-1) with h=delta(s)/4. A power bottleneck delta(s)>=c s^k gives summability for k<(d+1)/(d-1). All geometry depends on the PR171 strip hypotheses.

## Radial phase
For a monotone-radius arc with locally absolutely continuous phase theta(x), x squared radius, radial closure at zero has absolute winding <= (1/2) integral_0^b x|theta'(x)| dx. For monotone phase equality holds. Fixed logarithmic pitch has tail O(b). This does not control families with diverging pitch.

For normalized monotone phase limits, the PR176 anticoncentration bound iterates to a local Holder bound with additive 144 pi before normalization, provided the enlarged comparison intervals have bounded normalized angular budget. If a continuous nonatomic limiting measure obeys the padded reflection inequality, its support is locally closed under a,b -> 2a-b. An interior support boundary adjacent to a gap has support points approaching from the other side by nonatomicity; reflecting these contradicts the gap. Thus nonzero measures have full support on a connected domain with all sufficiently local reflections admissible.

## Conditional derivative-free classification
Let h be the inverse of a continuous strictly increasing normalized phase. Assume the radial balance B(t)=h(t+u)+h(t)-h(t+v)-h(t+w) cannot have opposite strict signs on admissible local windows. A zero at one t and a nonzero at another would yield opposite strict signs after a small perturbation of u. Thus zeros are preserved. Taking v=w and the initial radial midpoint yields midpoint preservation for T_k(x)=h(g(x)+k). Continuous midpoint-preserving maps are locally affine. The local composition law gives A(k+l)=A(k)A(l), C(k+l)=A(k)C(l)+C(k), hence h affine or exponential and g affine or logarithmic. The geometric sign-invariance premise is NOT certified: genuine padded radial windows and angular lattice offsets require a full degree proof.

If g'(u)=1/(au+b)>0 on [1/2,4], then a*u+2*b>=0 for u in [1,2]: for a>=0 use a/2+b>0; for a<0 use 4a+b>0. Hence 2/(2au+b)>=(2/3)/(au+b). Integration gives outer/inner angular advance >=2/3. Under regular normalized-profile compactness this yields eventual lambda(2x)>=(3/5)lambda(x) whenever lambda(x) is large, and dyadic weighted advances contract by 5/6 inward. This is conditional and does not replace the earlier monotone spiral transfer theorem.

## Direction-field audit
The four-contact matrix has rows (cos phi_j,sin phi_j, cos(phi_j-j*pi/2),sin(phi_j-j*pi/2)). Prior exploratory trigonometric determinant and differential classification are not certified here; recompute before use. Independently, two fields arg(z-q)+alpha agreeing on an open set have identical centers and angles modulo pi by the open mapping theorem. For unit complex fields C*(bar z-bar q)/(z-q), logarithmic derivative difference is |q1-q2|/(|z-q1||z-q2|). Derivative compatibility controls center drift, not pitch.

## Local obstruction
The two antipodal strands +/-sqrt(A+Bt) exp(it), B nonzero, contain no square: radial balance implies opposite products have real ratio, forcing the square center parallel or perpendicular to its diagonal, hence an equal-radius opposite pair. The only such pair is antipodal, forcing center zero and four equal-radius contacts, impossible. These strands are not a Jordan loop. Arbitrarily high winding in a thin annulus alone cannot force a square.

## Next target
For dyadic x_n=2^-n x_0 and nonnegative angular advances L_n, divergent sum x_n L_n implies L_n/rho^n unbounded for every 1<rho<2, since otherwise geometric summation applies. Record indices give L_{n-1}<=L_n/rho, contradicting an eventual outer/inner bound >=3/5 if rho>5/3. But record selection gives no upper bound on L_{n+1}/L_n. Do not claim it supplies two-sided compactness. A direct one-sided transfer or an extraction of genuine monotone-radius strands from arbitrary winding pockets remains needed.
