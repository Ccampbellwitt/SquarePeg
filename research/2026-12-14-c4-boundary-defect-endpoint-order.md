# C4-G: Exact endpoint-order formula for remote boundary defects

2026-12-14. ROOT/C4 OPEN. Refines the nonzero-defect intervals of 2026-12-14-c4-remote-boundary-monodromy.md. Uses its actual active midpoint family, not the unverified collar theorem or conformal winding extraction. All topological arguments remain paper-level. Preserve all previous branches.

## 1. Order genuine endpoints relative to their midpoint

Assume the earlier square-free branch with no three odd interior groups, and keep its compact active disk N0, core lift L, remote locus R, and defect k_I. Fix one component I=(a,b) of R in the lifted positive parameter (0<b-a<1), and J=gamma([a,b]). For s∈I every x∈C_gamma(s) is a nondegenerate genuine chord whose midpoint gamma(s) lies on the genuine boundary. Neither endpoint equals its midpoint. Hence the two endpoint parameters can be uniquely ordered in the open interval (s,s+1):
   s < t_1(x) < t_2(x) < s+1.
They are continuous functions of the configuration and midpoint on the actual active graph H_I over I: the cut at the midpoint never meets an endpoint, and the two parameters never coincide. The graph is connected, because its restriction to each compact subinterval of I is compact with connected fibers over a connected base, and an increasing exhaustion of I by overlapping such intervals gives a connected union. Thus
   c_I = t_1(x)+t_2(x)-L(x)/(2π)
is an integer constant on H_I. It is not necessary to select a continuous chord over I.

For s∈{a,b}, put n(s)=2s-L(Δ(gamma(s)))/(2π), as in the previous note. Define the endpoint-order integer
   h_s=c_I-n(s).
We prove h_s∈{0,1,2} and describe its exact geometric meaning.

## 2. Audit of boundary limits, including noncollapsed symmetric arcs

Take any sequence of active chords with midpoints approaching the chosen endpoint s from I. By compactness of N0 pass to a converging subsequence x→x0 in the diagonal-containing fiber component B_gamma(s). If x0 is collapsed, each t_i tends (after a subsequence) to s or s+1. The limit of t_1+t_2-L/(2π) gives h_s=0,1 or 2, counting how many lifted endpoints tend to s+1.

If x0 is noncollapsed, the full ordered-direction preimage of B_gamma(s) is connected (it contains the fixed point zero, so cannot split into exchanged components). As established in the midpoint-degree note it is a centrally symmetric compact subarc or point of the original boundary, containing gamma(s). In the nontrivial case choose a real parametrization T of this proper arc with T(gamma(s))=s. Central reflection reverses the interval order and fixes its unique central point, so for each noncollapsed chord in B_gamma(s), one endpoint has T<s and the other T>s. Both differ from s by less than one turn, and the arc's parameter span is <1. On all of B_gamma(s), the real function 2π(T(A)+T(B)) lifts the core map. It differs from L by a constant multiple of 2π, since B_gamma(s) is connected; evaluate at the collapsed chord to see
   T(A)+T(B)-L(x0)/(2π)=n(s).
The limit of the canonical ordered parameters on H_I is obtained by adding one to the endpoint with T<s and leaving the other unchanged. Consequently c_I=n(s)+1, so h_s=1. This argument also covers boundary components with infinitely many possible limits: the integer is independent of the chosen convergent subsequence.

If h_s=0 or 2, no noncollapsed limit is possible, so all active chords collapse uniformly to gamma(s) as their midpoints approach it in I, by compactness. Moreover both endpoints approach the moving midpoint from the same parameter side: h=0 means their forward parameter differences t_i-s_midpoint both tend to 0; h=2 means both tend to 1 (equivalently both backward parameter differences tend to 0). These convergence assertions hold uniformly over the active fibers as the midpoint tends to that end; a violating sequence has a convergent subsequence and contradicts the integer sum limit. If h_s=1, a collapse limit has one endpoint from each side, or a noncollapsed limit lies on the genuine symmetric arc. This is a statement relative to the MOVING midpoint parameter; it does not assert that both endpoints are on a prescribed side of the fixed endpoint parameter s.

## 3. Exact formula and positive-defect endpoint

The earlier integer defect satisfies
  k_I=n(b)-n(a)=h_a-h_b.
In particular k_I∈{-2,-1,0,1,2}. A nonzero defect forces at least one same-side collapsing endpoint of I (h=0 or 2). A positive defect forces h_a=2 or h_b=0 (or both): at the left end a the collapsing endpoints are behind their moving midpoint in the positive parametrization, or at the right end b they are ahead. This is an oriented return constraint, not mere midpoint noncollapse.

Because the previous proof gives sum_I k_I=2, some I has positive defect, and either there is an interval with k_I=2 or at least two intervals have k_I=1. Negative defects are not excluded; the positive defects sum to at least 2. Thus the remote branch entails at least two same-side collapse ends counted across intervals (each positive unit is accounted for by one of h_a=2 or h_b=0; when k=1 there is exactly one of these unless other noncanonical cases, and k=2 has both). The actual boundary points may coincide as ends of different intervals, so no claim of two distinct points. At every such end no neighborhood of that fixed boundary point can have a strictly monotone linear projection along its parameter arc: the genuine midpoint lies strictly between two distinct endpoints in Euclidean space, but the endpoints are both before or both after it in the local linear parameter order. For any sufficiently small neighborhood the moving midpoint and its two endpoints lie in that neighborhood and in a single local parameter interval; strict monotonicity of any linear projection would contradict their average. This does not imply failure of differentiability at the fixed endpoint (tiny folds on nearby parameter intervals can accumulate at a differentiable point), nor does a collinear midpoint triple itself yield a square.

## 4. Extend ordered endpoint offsets over a compact active interval

There is a useful compact version of the offset matching. Over I retain C_P. At an end s with h_s=0 or 2 retain ONLY the collapsed chord Δ(gamma(s)); this is compatible with all active limits by section 2. At an end with h_s=1 retain B_gamma(s). Call the resulting compact family H*. Its fibers are connected and it maps onto J, so H* is connected. Compactness follows from N0 and the proved end limits. Extend t_1,t_2 to H* as follows. At h=0 assign (s,s); at h=2 assign (s+1,s+1). At h=1 use the parametrization T of the symmetric boundary subarc: for a noncollapsed chord assign the endpoint after s its T value and the endpoint before s its T value plus one, in increasing order. The order is indeed as written, since the subarc has parameter span <1. At the collapsed chord assign (s,s+1). These assignments are continuous on B_gamma(s), including at the collapsed point, and agree with all approaching limits from I by section 2. Thus the extensions are continuous on H*. At both ends the collapsed configurations have the following ordered offsets from the midpoint parameter:
  h=0: (0,0); h=1: (0,1); h=2: (1,1).
On all of H*, each offset t_i-s_midpoint belongs to [0,1]; in I both are strictly interior, and on each end fiber the extended t_i still labels a genuine endpoint.

For k_I>0, at least one label starts at offset 1 at a and ends at offset 0 at b (both labels do if k_I=2). For every prescribed θ∈(0,1), connectedness gives a genuine chord in H* with that label offset exactly θ. In particular θ=1/2 gives an actual chord with one endpoint gamma(s_midpoint+1/2) antipodal in PARAMETER to its genuine midpoint gamma(s_midpoint). This forces the half-length to be at least
  b_* = min_s |gamma(s+1/2)-gamma(s)| > 0
by compact injectivity, independent of the defect interval size. For k_I<0 the same reasoning uses an offset going from 0 to 1. This matching is at an exact parameter displacement, not an angular quarter-turn or a fixed midpoint. It may occur at an end of J in a symmetric arc B_P rather than in its open remote locus. For |k_I|=2 both labels separately realize every offset; the witnesses need not share a midpoint.

At positive defect the same label also starts with real endpoint parameter a+1 and ends with b. Its connected image therefore contains [b,a+1]; for k_I=2 BOTH labels separately cover the entire complementary boundary arc. At negative defect the relevant label starts at a and ends at b+1, so its real parameter image covers an entire turn. This refines the previous unordered endpoint coverage by a specified ordered label. Again it does not imply that two chosen labels can be matched at one configuration.

## 5. Remaining gap and audit

The new formula k_I=h_a-h_b eliminates arbitrarily large single-interval defects, and shows that the total boundary obstruction must be accompanied by genuine local same-side midpoint returns and protected antipodal-parameter chords. These are independent of a universal clearance rate. The exact required square is an equal-RADIUS quarter-turn pair at one physical midpoint, which is not the same as the parameter-offset match just proved. Neither the three odd interior groups nor the remote branch with these forced returns has been ruled out. The next target is to use K05/K06 and the existing actual winding constraints to exclude the same-side return patterns or obtain a second perpendicular chord at one of the protected antipodal-parameter midpoint witnesses. No implication from same-side returns to persistent area winding has been established. Full topology remains paper-level; elementary integer and real offset identities are formalized separately. ROOT/C4 OPEN.
