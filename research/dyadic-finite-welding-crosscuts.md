# Finite-scale matched crosscuts without welding derivatives

## 1. Setting and scope

This is a paper-level extension of PR120, replacing its derivative weight by a dyadic finite-scale test, at the cost of an additional physical endpoint-drift term. It applies to continuous monotone weldings, even when their derivatives vanish. Use PR117's centered conjugate-Poisson reduction, PR118–119's semicircle crosscut energy and PR110's mixed-side regularity theorem. All square conclusions rely on those paper-level results and Asano–Ike's external Liouville regularity implication (arXiv:2609.11598). No general proof or priority claim.

In one conformal disk coordinate let f(t) be the physical boundary map. At pivot t and positive angular offset u let a(u)=f(t-u), b(u)=f(t+u), p=f(t), d(u)=max(|a-p|,|b-p|), q(u)=|a-b|, and D(u)=|a-p|²-|b-p|². Write J(u) for the own-side conformal semicircle crosscut, L(u) for its length. PR119 gives q<=L and
 integral_0^delta L² du/u <= pi E,
where E is the physical half-disk image area, tending uniformly to zero as delta tends to zero. Also |D|<=2d q. Use the opposite Cayley chart at the welded pivot. Its real endpoint positions for the matching boundary points are -A(u),B(u), where A,B are continuous strictly increasing positive functions vanishing at zero. Their labels may interchange under reversal of boundary orientation.

## 2. Dyadic blocks and derivative-free opposite energy

Fix sufficiently small delta and partition (0,delta) into blocks I_j=(u0,u1)=(delta*2^(-j-1),delta*2^(-j)), j>=0. Write A_i=A(u_i), B_i=B(u_i), R_i=(A_i+B_i)/2. Define the positive number
 kappa_j=sqrt((A_1-A_0)*(B_1-B_0))/R_1.
No derivatives of the welding appear. In the opposite chart consider the semicircles with endpoints
 -(A_0+s*(A_1-A_0)), B_0+s*(B_1-B_0), 0<s<1.
Each is an admissible crosscut with one physical endpoint on each of the two corresponding boundary connector arcs. The endpoints need not correspond to equal offsets in the original coordinate. The semicircles foliate the shell between the two nested endpoint half disks (disjointness suffices). Their center m and radius R depend affinely on s. Because both endpoint increments are strictly positive, |dm/dR|<1. The weighted Cauchy–Schwarz and area computation of PR120 now gives directly
 integral_0^1 T(s)^2 sqrt((A_1-A_0)*(B_1-B_0))/R(s) ds <= pi E_j^op,
where T is the length of the physical crosscut and E_j^op the physical area of that shell. This uses only affine interpolation in s; no substitution through the welding is necessary. The coefficient is at least kappa_j. Thus there exists a finite-length opposite crosscut K_j with endpoints at strictly interior offsets in the block and length T_j satisfying
 T_j² <= 2*pi E_j^op/kappa_j.                                      (1)
The factor two avoids needing a minimum. Indeed the mean-square bound supplies a positive-measure set below twice its upper bound; E_j^op>0 by injectivity on the open shell. For a fixed pivot choose one such K_j in each block. The shells of the opposite chart are pairwise disjoint, and their areas sum to at most E_op, the physical image area of the largest half disk. For sufficiently small delta all are in the pole-free collar and E_op tends uniformly to zero by the uniform continuity of the welding and chart. On the blocks with kappa_j>=k>0,
 sum_j T_j² log 2 <= (2*pi log 2/k) E_op.                         (2)

## 3. The geometric connector estimate

For u in I_j, connect the left endpoint of J(u) along Gamma to the corresponding left endpoint of K_j, and do the same on the right. Both connectors lie in their respective original angular side blocks. Define e_-(u),e_+(u) to be their physical diameters (zero for a singleton), and e=e_-+e_+. Define also the block drift
 e_j=diam(f([t-u1,t-u0]))+diam(f([t+u0,t+u1])),
so e<=e_j. All these boundary arcs are permitted to be nonrectifiable.

The two crosscuts and the two connectors form a Jordan loop, omitting a connector if it is a singleton. The local caps of the two domains cut off by J(u),K_j are bounded closed Jordan disks whose interiors are disjoint. They intersect exactly along the common closed boundary interval containing the pivot strictly between its endpoints. Gluing two closed Jordan disks along this boundary arc gives a closed disk: parametrizations by upper and lower closed half disks can be chosen with compatible homeomorphisms on the diameter, by extending the boundary parametrizations to the disks (Jordan–Schoenflies). The resulting piecewise parametrization is a homeomorphism by compactness and injectivity. Its boundary is precisely the stated loop and the pivot is in its interior. Equivalently, apply Jordan separation to this loop and the two caps. The small caps in the exterior are bounded because the conformal half disks avoid its pole. This argument does not require that the two pairs of endpoints coincide or even that one interval contain the other; both intervals contain the pivot.

The diameter of the loop is at most L(u)+T_j+e(u): join any two points along a chain of its at most four connected pieces in cyclic order, using their diameter bounds, or use the diameter of a single piece for two points in that piece. The bounded region lies in the convex hull of the loop, which has the same diameter. The pivot and original endpoints therefore satisfy
 d(u)<= L(u)+T_j+e(u) <= L(u)+T_j+e_j.                           (3)
This argument uses diameters, not lengths, of the two possibly nonrectifiable boundary connectors.

## 4. Stable finite-scale blocks suppress action

For fixed k>0 let S be the set of u with kappa_j>=k and e_j<=d(u)/2, excluding the null set where L is infinite. Then (3) implies d<=2(L+T_j), and |D|<=4L²+4LT_j. By Cauchy–Schwarz, (2), and the own-side energy estimate,
 integral_S |D| du/u <= 4*pi*[E+sqrt(2*log(2)*E*E_op/k)].         (4)
The normalized absolute conjugate-Poisson contribution on S is at most the right hand side divided by pi, since Q_r(u)<=2/u. In particular it tends to zero uniformly in radial depth r and pivot t when k is fixed and delta shrinks.

A sufficient local hypothesis for action-goodness is the existence of an angular neighborhood, a fixed k>0, and delta0>0 such that for every pivot t in the neighborhood and all dyadic blocks of (0,delta) for sufficiently small delta<=delta0, kappa_j>=k and e_j<=d(u)/2 for almost every u in the block. Then (4) controls the entire absolute weighted chord tail and PR117 gives action-goodness. If every physical point has such a neighborhood on either side, PR110 gives Liouville regularity and hence a square. This formulated sufficient hypothesis is not asserted to hold for arbitrary curves or to enlarge a known regular class. Crucially it uses finite-scale endpoint expansions and physical boundary drift, rather than derivatives of the welding.

## 5. Necessary degeneration or secondary excursion

Given a concentrating sequence from PR117, choose t_n,delta_n,r_n with signed normalized near integral of magnitude >=c>0. Write E_n,E_op,n for the two local areas and P_n=E_n E_op,n>0. Choose k_n=P_n^(1/4), tending to zero. Estimate (4) shows the absolute contribution of blocks with kappa_j>=k_n and stable drift tends to zero. Hence a nonvanishing signed contribution remains on the union of two bad sets: blocks with kappa_j<k_n, or offsets on the remaining blocks where e_j>d(u)/2.

There is a stronger conclusion using the actual connector arcs. For all balanced blocks kappa_j>=k_n choose K_j by (1). For any eps>0, on the set of those offsets where T_j>=eps*d(u), |D|<=2LT_j/eps. By (2) and Cauchy–Schwarz, the normalized absolute conjugate-Poisson contribution there is at most
 (2/eps)*sqrt(2*log(2)*P_n/k_n).
For example eps_n=P_n^(1/8) makes this bound tend to zero. Also discard the own-side non-narrow offsets using PR119's estimate with threshold sqrt(sup_t E(t,delta_n)), whose absolute contribution tends to zero. Thus, on the surviving signed-contribution set, either the finite-scale weight is small (kappa_j<k_n), or BOTH L/d and T_j/d tend uniformly to zero. In the latter case (3) for the actual connectors gives
 max(e_-,e_+) >= (d-L-T_j)/2 = (1-o(1))*d/2.
For all large n a signed contribution of magnitude at least c/2 remains on the union of these alternatives after the discarded contributions. By triangle inequality, on a subsequence at least one alternative has signed contribution bounded away from zero (reduce the constant). This does not force the finite-scale weights to degenerate on every scale, nor give a nonvanishing unweighted measure for any of these sets.

In the second alternative, if in addition the distance between corresponding left crosscut endpoints is o(d), then both connector endpoint chords are o(d): the right endpoint distance is at most L+T_j plus the left endpoint distance. At least one connector therefore has diameter bounded below by a fixed fraction of d but endpoint chord o(d). This is a secondary near-return in an original angular side block outside the common central interval of the two caps. Without the additional endpoint proximity there may instead be a substantial displacement of the neck between scales. We have not shown that either neck alignment or any specified nesting across successive blocks is unavoidable.

All selections are per pivot and per block; no joint measurable selection in t is required because the uniform bounds follow pointwise in t from uniform area decay. Application of PR111 provides the above necessary alternatives on both sides of a hypothetical square-free curve near a common physical point, with potentially different blocks and subsequences; one can take a common further subsequence for the finite list of alternatives. These conditions do not imply a square by themselves.

## 6. Verification boundary

Lean additions in QuantitativeStability.lean verify the scalar absorption of connector drift, stable-imbalance bound, secondary excursion bound, and long-opposite-crosscut estimate. The affine semicircle area integral, cap gluing, dyadic sum estimates and limiting concentration argument remain paper-level, dependent on prior results and requiring independent review. The general conjecture remains unresolved.
