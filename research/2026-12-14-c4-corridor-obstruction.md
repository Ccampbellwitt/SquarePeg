# C4-G: Two-ended support-corridor exclusion

PAPER LEVEL, conditional on the connected essential triple-leg incidence theorem. C4/ROOT OPEN.

Let Gamma be the fixed Jordan curve, Omega its interior, and K an essential exact triple continuum as in connected-leg-incidence-sweep.md. For a compact connected P inside Omega there is a compact connected incidence C in K x P projecting onto P, with p in the open genuine leg AH. Set r(p)=dist(p,Gamma), x=|A-p|, y=|H-p|. The perpendicular genuine leg HB has length x+y. Thus

    |B-p|^2 = y^2+(x+y)^2 >= 5 r(p)^2.

If max_K |A-B|=M, also |B-p| <= M, since y <= x+y and |A-B|^2=2(x+y)^2.

## Support-corridor theorem

Let n(p) be a continuous unit vector field on P, m(p)=i n(p). Suppose there is a nonnegative bound h(p) on |(Y-p) dot m(p)| for all Y in Gamma with sqrt(5) r(p) <= |Y-p| <= M. Suppose h(p)^2 < 5 r(p)^2 for every p in P. Then the continuous function d=(B-p) dot n(p) on C obeys

    d^2 >= 5 r(p)^2-h(p)^2 > 0.

Hence it has constant sign on C. If at one p_- in P all such shell boundary points satisfy d > -sqrt(5 r(p_-)^2-h(p_-)^2), and at another p_+ all such points satisfy d < sqrt(5 r(p_+)^2-h(p_+)^2), then the incidence fiber over p_- forces d>0 and that over p_+ forces d<0. This contradicts connectedness. Non-strict endpoint support can be used with a strictly smaller bound than the displayed threshold. No continuous section is used, and no fixed handedness or winding label is required.

A special case: Gamma lies in [a,b] x [-h,h], h>0, and P is a compact connected centerline interval in Omega with r(p)>h/sqrt(5). If its left endpoint p_- has (p_{-,x}-a)^2+h^2 < 5r(p_-)^2 and its right endpoint p_+ has (b-p_{+,x})^2+h^2 < 5r(p_+)^2, the essential continuum is impossible. This follows directly from the full strip bound; the shell refinement can use local geometry instead of global width.

For a stadium of radius h around a horizontal segment of positive length, P can be that segment. Its distance to Gamma is h throughout; the two horizontal endpoint clearances are h. Thus both strict endpoint inequalities reduce to 2h^2<5h^2. This works at arbitrarily large aspect ratios, unlike the earlier global eccentricity test. It is not a new claim that stadiums have squares, nor a universal corridor existence claim.

## Remaining obstruction

A general Jordan domain need not have such a connected thick centerline or suitable varying support directions; even the global shell-bound criterion is only sufficient. The next target is to use actual nested-cap and winding restrictions to construct a connected shell-exclusion corridor or a more general separator of feasible B vertices for every hypothetical square-free curve, or else force the shorter exact triple contact descent. The local shell bound |B-p|<=M_* at critical scale may be useful where global strip geometry fails. No unrestricted proof, no descent and no Lean verification claimed. No prior branches discarded.
