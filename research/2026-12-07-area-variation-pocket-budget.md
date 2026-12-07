# Area-sensitive and shared-variation winding budgets

Status: conditional paper-level deductions from PR165, PR171 and PR175,
with scalar Lean certificates only. No unrestricted square inscription
claim. This audit records selected robust results from the subsequent
radial-contact and transport discussion.

## 1. Actual pocket area

Use the pocket forest, signed scale winding W_s, maximal scale roots P,
union E_s, short chord endpoints a,b and bottleneck delta(s) from PR171.
For A=|P|, layer cake gives integral_P |x-q|^{-1} <= 2 sqrt(pi A):
the integrals of the superlevel sets are bounded by min(A,pi/t^2).
Thus PR171's pointwise endpoint charge bound gives

 integral |W_s| <= 5|E_s| + 2/(sqrt(pi) delta(s)) sum_P |P|^(3/2).

Writing Phi(s)=sup_P |P|/s^2, the endpoint-localized integrals also give

 integral |W_s| <= 5|E_s| + 4 Phi(s) s^3/delta(s).

The second bound uses disjointness of roots and the integral of 1/r
over the two endpoint disks of radius 2s. Uniform dyadic summability
with vanishing tails suffices via PR165. If Phi<=Cs^beta and
delta>=c s^kappa, kappa<3+beta suffices.

## 2. Packing and p-variation: audited parameter budget

Fix z off the boundary and chord, and its finite chain of separating
pockets. Count N_s nonexceptional equal-sign consecutive transitions
in its scale block; PR171 gives (|W_s(z)|-5)_+<=N_s.
For each transition choose one charged endpoint q, and take the radial
crosscut along the ray from q opposite the cap ray. PR171's lifted
rectangle crossing applies to this intermediate angle (choose any
appropriate lifted copy for each strip). Crosscuts of different strips
have disjoint interiors and lengths >=delta(s). If N_{s,q} such
crosscuts are ordered by distance, the farther endpoint of the jth
has radius >=j delta(s). The genuine side containing that endpoint
also meets the cap ray; its diameter is therefore >=j delta(s).

The side arcs of transitions along ONE nested chain have disjoint
parameter interiors. Each lies in the genuine arc of the outermost
pocket of its block, which need not be contained in the original
chord-closed parameter interval I. Use the p-variation of that
genuine arc, or of the entire curve, not automatically V_p(I).
For p>=1, variation is superadditive on adjacent intervals, hence
sum of diameters^p of disjoint parameter intervals <= V_p.
With V_s(z) the sum of the selected side diameter powers,

 V_s(z) >= delta(s)^p/(p+1) * (N_{s,a}^{p+1}+N_{s,b}^{p+1})
          >= delta(s)^p N_s^{p+1}/(2^p(p+1)).

This uses sum_{j=1}^N j^p >= integral_0^N t^p dt and convexity.
The sides used for different scale blocks of this same chain are
also disjoint. Thus NEW shared budget

 sum_s delta(s)^p N_s(z)^{p+1} <= 2^p(p+1) V_p(Gamma).

No analogous unweighted sum over all branches is asserted: differences
from a common parent to distinct children can overlap in parameter.
The bound is for each z, not simultaneous choices of chains at
different z. Weighted Holder gives, for any finite set of scales H,

 sum_(s in H) N_s(z)
 <= [2^p(p+1) V_p(Gamma)]^(1/(p+1))
    [sum_(s in H) 1/delta(s)]^(p/(p+1)).

Only scales with z in the two endpoint disks can contribute charges.
At critical exponents this pointwise bound alone may be nonintegrable.

## 3. NEW hybrid root estimate

Let V_P be p-variation on the genuine arc bounding a maximal scale
root P. Let C_s consist only of roots that admit a charged descendant
(or a charged transition from the root itself). By PR171 every such
root is contained in one of the two endpoint disks, so
sum_(P in C_s) A_P <= 8 pi s^2. Within each complementary domain,
distinct maximal scale roots have disjoint genuine parameter
interiors (laminarity of the rooted crosscuts); across the two
domains count twice. Therefore sum_(P in C_s) V_P <= 2 V_p(Gamma).
For p finite and V_p finite the previous pointwise bound gives

 integral |W_s| <= 5 |E_s| +
 C_p delta(s)^(-p/(p+1)) sum_(P in C_s) A_P V_P^(1/(p+1)).

Holder with weights A_P implies

 sum A_P V_P^(1/(p+1))
 <= (sum A_P V_P)^(1/(p+1)) (sum A_P)^(p/(p+1)).

In particular this yields the HYBRID estimate

 integral |W_s| <= 5|E_s| +
 C'_p s^2 [Phi(s) V_p(Gamma)/delta(s)^p]^(1/(p+1)).

It combines shape and variation in a single term, rather than merely
taking the minimum of separate bounds. One can retain the exact
root-weighted sum for stronger data-dependent bounds. If a local
variation budget V(s) bounds the sum of V_P, replace the global
variation by V(s). For Phi<=Cs^beta, V(s)<=Cs^nu and
delta>=c s^kappa, the new term is summable with vanishing tails for
kappa<2+(2+beta+nu)/p. Compare with the independent area bound
kappa<3+beta and the independent variation bound
kappa<2+(2+nu)/p; choose the strongest available estimate.

Finite p-variation and these rates do not follow from Jordan topology.
The all-branch variation allocation at a fixed scale is valid by
maximal-root disjointness; a summable bound across all scales has not
been shown. Uniform vanishing of the minimum of the actual dyadic
bounds suffices only conditional on PR165.

## 4. Radial winding identity and monotone-phase anticoncentration

For a genuine radial graph sqrt(x) exp(i theta(x)) with continuous
lift theta, close a passage [a,b] through the center by radial
segments. On a circle of squared radius u in (a,b), signed winding
counts the oriented angular interval from theta(u) to theta(b) modulo
2pi, by counting crossings of the outward ray (or homotopy of the
outside portion). Integrating absolute count in angle gives
|theta(b)-theta(u)|. For u<a substitute theta(a), and for u>b it is
zero. Polar integration gives exactly
  ||wind||_1 = [a|theta(b)-theta(a)|+int_a^b |theta(b)-theta(u)|du]/2.
The same argument for a=0 holds on each positive-radius circle.
This does not require phase monotonicity, but does require a genuine
monotone-radius graph and radial closure, not an arbitrary pocket.

For monotone nondecreasing theta on [a-2R,a+2R], R<=a/20, choose
middle squared radii m,n in [a-h,a+h], h<R/5, and d in an interval
[l,u] contained in [a-R,a+R]. Set p=m+n-d. All radii are positive
and close to a, so PR170 reconstruction supplies continuous
nondegenerate square offsets. Write M=theta(a+h)-theta(a-h),
K=theta(u)-theta(l). If u-l>4h and 8pi<K<M-8pi, choose angular
lattice values giving strict face signs for the m,n equations
(their available phase range exceeds K+8pi). On d=l, all p>=2a-2h-l;
on d=u, all p<=2a+2h-u. Thus every p on the first face is larger
than every p on the second. Monotonicity gives a decrease of at
least K in theta(p)-theta(d) between faces. Geometric angle offsets
have bounded range (<2pi in this near-centered reconstruction),
so a third lattice value gives strict opposite face signs.
Three-variable Miranda yields exact square contacts.

If T=theta(a+R)-theta(a-R)>48pi and a central band of halfwidth
h<R/5 carries >=2T/3, shrink h by continuity to equality.
At least one side band has K in [T/6,T/3], and length R-h>4h.
The preceding argument forces a square. Hence in a square-free
radial graph M_a(h)<=2/3 M_a(6h)+48pi at eligible scales.
This provides local equicontinuity after large-phase normalization
on intervals with bounded normalized total advance and sufficient
padding. It does not extract monotone phase or radius from PR175.

Thin-region oscillation transfer from PR170 similarly gives the
reflection identity p+d=m+n, target radius 2a-x for two middle
contacts near a and a reference near x. With halfwidths e,E,
allow target halfwidth E+3e; strict radial padding and bounded
angle lifts give loss <=8pi under square-freeness, provided
all genuine bands and nondegenerate reconstruction are available.
Two reflections translate by 2(b-a), widen by 6e, and lose at
most 16pi. These conditional operations do not establish radial
coverage or persistent winding centers. No general profile
classification is claimed here.

## 5. Quantitative transport and degree: conditional certificate

Assume an injective square-completion map T on a genuine pocket
and collar, fixing the base arc and preserving area, with intrinsic
coordinate s of total range L and s(Tz)>s(z) in the pocket.
The two exchanged regions have equal areas E and
  M=int_Omega(s(Tz)-s(z)) = int_(T Omega minus Omega)s
    - int_(Omega minus T Omega)s <= L E.
For a k<=1/4 small-slope base graph, in valid padded contact
coordinates the residual monotonicity and upper Lipschitz bound
give s(Tz)-s(z)>=(1-k)/(1+k)/(1+k^2) H(z)>=H(z)/2,
where H is height above the base. If horizontal extent <=D
and area S, layer cake gives int H>=S^2/(2D). Hence E>=S^2/(4DL).

Assume null boundary, that T extends injectively to the closed
pocket, maps the non-base side away from the base, and stays
within an admissible completion chart with inverse base contacts.
Positive area exchange in both directions then implies inside
and outside witnesses on T(C) by Jordan separation. Along a
compact upper-side parameter subinterval between such witnesses
the difference map G(t,u)=T(C(t))-C(u) has nonzero degree:
the winding difference of the two translated complete Jordan
boundaries is +/-1 and the base contributes no zero.
On this rectangle use small normal residual w and inverse
P(a,b)=A(a)+J(A(b)-A(a)) to parameterize a,b with P=C(t)+w.
The full contact map is (w,T(C(t)+w)-C(u)). Its degree equals
deg G by homotopy w->0 in the second component. Uniform
perturbations of the genuine parameterized paths preserve this
certificate on the same compact parameter domain, with
nondegenerate base contacts. The topology and inverse charts
are hypotheses, not formalized here.

Local smooth collars follow from the inverse function theorem
at the diagonal; in local small-slope Lipschitz charts the
contact inverse follows from PR169 monotonicity. We do not
assert that arbitrary nested winding pockets lie inside a
globally admissible collar or converge to such a pocket.

## 6. Open bridge

The full conjecture still requires unconditional integrated
winding noncollapse or genuine stable square contacts from
its failure. Neither a finite p-variation budget, admissible
radial graph, nor a suitable collar can be inferred merely
from PR175's opposite-winding strands. The scalar Lean
lemmas below do not certify these geometric and topological
claims. The new shared-chain and root-weighted estimates
are intended to avoid charging shared genuine sides as if
they were independent paths.
