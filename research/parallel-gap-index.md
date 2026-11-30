# Nearly parallel branches: gap transport and an odd-index obstruction

Let two disjoint graph branches f>g be e-Lipschitz, e<1/2, with exact first contact l=L(a)>0. Write H=f-g, q=f(a+l)-f(a), D=f(a+l)-l-g(a+l+q). The contact equation gives l=f(a)-g(a+q). Therefore
D-[H(a+l)-H(a)] = [g(a+l)-g(a+l+q)]+[g(a+q)-g(a)].
The absolute value of the right side is <=2e|q|<=2e^2 l. The same argument works with different Lipschitz constants, replacing e^2 by their product.

Consequently, if H(a+l)-H(a)>2e^2 l then D(a)>0; if the increment is <-2e^2 l then D(a)<0. In particular a uniform strictly positive gap secant bound above 2e^2 excludes zeros; a uniform negative bound below -2e^2 does likewise. At two cutoff points, the same strict sign gives zero local mod-2 index by the already established contact reduction, compact chart and scalar deformation. Negative endpoints use deformation to a negative scalar constant (the sign-reversed version of the positive case). Opposite strict signs instead give mod-2 index one by the scalar degree of a continuous map of an interval. These are conditional statements about the region consisting of two ordered graph branches; an arbitrary escaping-apex accumulation need not admit such a chart.

## Explicit counterexample to automatic pairing

Set f=0, g(x)=-(1+epsilon*x^2) on [-2,2], with 0<epsilon<1/8. Both graphs have Lipschitz constants <=4epsilon<1/2; globally extend them by constant endpoint values. For a in [-1,0], L=1+epsilon*a^2, and a+L is in [0,1+epsilon] (indeed <=1 for epsilon<1), so the polynomial formula applies. D=epsilon*L*(2a+L). At a=-1 the defect is negative, and at a=0 positive. The factor 2a+1+epsilon*a^2 is strictly increasing on this interval: for b>a its increment equals (b-a)(2+epsilon*(a+b))>0. There is exactly one zero, in the interior. Four square vertices are distinct and in the graph chart. The contact residual has odd mod-2 degree on an admissible centered box by the reduction to (u,v,w,-D(a)); the global residual has the same mod-2 index by the existing comparison homotopy. The construction can occur on a local portion of a Jordan curve: extend both graphs to a simple closed curve by joining their left endpoints and right endpoints outside the open strip (e.g. vertical segments at x=-2,2). We make no claim about all other square configurations on that closed curve.

As epsilon tends to zero the graphs converge uniformly on the fixed chart to exactly parallel lines, with slopes tending to zero. Thus arbitrarily good parallelism does not force the local index to vanish. The normalized local square family may retain odd index even when the unperturbed parallel model has a continuum of squares. The example is not a square-free Jordan curve or a counterexample to Toeplitz.

## Next step

A prospective tail argument must derive matching endpoint defect signs, or find a boundary pairing across different graph charts. It cannot assume that arbitrarily flat branches yield even index. The quantitative gap bound identifies a sufficient condition on the gap increments; proving such sign matching for a suitable aggregate tail of approximants remains open. The Lean additions formalize the gap estimate and the example's unique scalar crossing, not the local degree infrastructure or its global application.
