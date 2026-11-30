# Nonhomogeneous inverse-radius tangent profiles

## Conditional theorem (paper proof)

Let psi:(0,s0]->R be continuous and strictly decreasing with psi(s)->+infinity as s->0. The embedded spiral has point sqrt(s)*exp(i*psi(s)) at squared radius s. Suppose eps_n->0 and A_n->+infinity, and
  f_n(z)=[psi(eps_n*z)-psi(eps_n)]/A_n -> f(z)
locally uniformly on a nonempty open interval I of positive real numbers. Assume f is C^3 on I and at some t0 in I,
  f'(t0)!=0 and f'(t0)*f'''(t0)-2*f''(t0)^2 !=0.
Then there are exact squares on the original spiral with diameters comparable to sqrt(eps_n) for every sufficiently large n.

### Square geometry and angular equations

Choose a small neighborhood of (t0,u0,0), with u0>0 small and all t±u,t±v in I. Let q²=(t+sqrt(t²-u²-v²))/2, q>0, C=(u/(2q),v/(2q)). The four complex vertices W_j=C+q*i^j form a square with squared radii t+u,t+v,t-u,t-v, in this order. All vertices are nonzero near the base point, and we choose continuous local arguments beta_j. Multiplication by sqrt(eps_n) and a common rotation gives vertices of the original spiral if and only if
  psi(eps_n*s_j)-psi(eps_n*s_0)-(beta_j-beta_0) in 2*pi*Z, j=1,2,3,
where s_j are the four stated squared radii. The rotation is fixed modulo 2pi by the first vertex. This is the same exact lattice membership test as in the power-law note.

### Full rank for a general profile

After dividing the three differences by A_n, their map converges locally uniformly to the differences of f at the four radii. Make the invertible linear change of output coordinates (d1,d2,d3) -> (d2/2,(d3-d1)/2,(d2-d1-d3)/2). The limit in these coordinates is
  (U(t,u),U(t,v),V(t,u)-V(t,v)),
where U(t,w)=[f(t-w)-f(t+w)]/2 and V(t,w)=[f(t-w)+f(t+w)]/2.
At v=0 the second row of the derivative in (t,u,v) is (0,0,-f'(t)). The relevant two-by-two minor is
  U_t(t,u)*V_u(t,u)-U_u(t,u)*[V_t(t,u)-f'(t)].
Taylor's theorem, at fixed t=t0, gives
 U_t=-f''(t)*u+o(u), U_u=-f'(t)+o(1),
 V_u=f''(t)*u+o(u), V_t-f'(t)=f'''(t)*u²/2+o(u²).
The minor is therefore
  [f'(t)*f'''(t)/2 - f''(t)^2]*u²+o(u²).
By the two nonvanishing assumptions the derivative is invertible for sufficiently small u0>0. These computations require C^3 regularity of the limiting profile only, not of psi or the approximating maps.

Return to the original (untransformed) difference coordinates, which also have invertible derivative. Choose a closed ball K in a local inverse-function neighborhood of the leading difference map, with center y0 its base image and radius h>0. On the inverse image of K the normalized exact difference maps converge uniformly to the leading map. Choose a lattice point k_n in (2*pi/A_n)Z³ within sqrt(3)*pi/A_n of y0. In the leading map coordinates, the continuous map y -> k_n + y - H_n(D^{-1}(y)) sends K into itself for all sufficiently large n by the uniform convergence. Brouwer gives a fixed point, hence the required exact congruences. The diameter is 2q*sqrt(eps_n), with q bounded above and away from zero on the compact parameter box. No artificial closing segment or limiting approximant square is used.

## Classification of the leading differential degeneracy

On a connected interval on which f' never vanishes, set g=1/f'. Direct differentiation gives
 g''=[2(f'')²-f'f''']/(f')³.
Thus if the rank coefficient vanishes identically, g is affine there. Integrating 1/g shows that f is either affine (when g is constant) or of the form A*log|z+B|+C (with A!=0 and the pole outside the interval). This is a classification of failure of this *local differential sufficient condition*; it is not a classification of all square-free spirals, nor does it rule out other rank mechanisms or square constructions for the exceptional profiles. The previously proved affine inverse law is an actual obstruction; the logarithmic case has not been resolved by this criterion.

## Divergent-area example with no global power scaling limit

For 0<s<=1 let psi(s)=s^(-2)*(2+sin(log(1/s))). This is positive and strictly decreasing: its derivative equals s^(-3)*[-4-2*sin(log(1/s))-cos(log(1/s))], strictly negative since 4>sqrt(5). It diverges at zero. Its angular law satisfies s>=theta^(-1/2) (because theta=psi(s)>=s^(-2)), so its swept area diverges by comparison with the integral of theta^(-1/2).

There is no global regular-variation power limit: for z=exp(pi/2), the ratio psi(e*z)/psi(e) along e=exp(-2*pi*n) has factor (2-1)/2, whereas along e=exp(-(2*pi*n+pi)) it has factor (2+1)/2, both multiplied by z^(-2). Nevertheless take eps_n=exp(-2*pi*n) and A_n=eps_n^(-2). The normalized difference profiles are exactly f(z)=z^(-2)*(2-sin(log z))-2 wherever defined. At z=1, f'=-5, f''=17, f'''=-73; the rank coefficient is 365-578=-213. Hence the theorem gives squares on this fixed spiral at arbitrarily small positive scales. This example is genuinely outside the full scaling hypothesis of the preceding power-law argument.

## Scope and next step

The profile criterion makes no general assertion that arbitrary monotone inverse radial laws admit a smooth nondegenerate tangent. Even infinite winding and divergent swept area do not automatically provide such compactness. The exceptional affine/logarithmic tangent profiles, nonsmooth profiles and escape of normalized profiles remain separate issues. Nor does an arbitrary Jordan curve with concentrated winding need to contain a radial spiral graph. A further argument must establish usable profiles or replace the tangent method by finite differences and topological degree on actual arcs.

The Lean additions in BoundedTurning.lean certify the scalar leading rank coefficient, reciprocal derivative numerator (from product-rule equations), and numerical coefficient in the example. The Taylor estimates, calculus classification, inverse-function/Brouwer argument and geometric theorem are paper-level only. No priority or general Square Peg proof is claimed.
