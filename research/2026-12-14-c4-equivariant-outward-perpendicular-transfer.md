# C4-G: Equivariant outward perpendicular transfer and finite square-clearance budget

2026-12-14. PAPER LEVEL. Continues the equivariant separating-winding returns and the surviving both-interior minimum-exchange branch. The preceding inward transfer can saturate at the original endpoints. This complementary OUTWARD transfer has a strict uniform length increase, preserves genuine endpoint-exchange symmetry, and forces a protected genuine triple with its missing fourth vertex INTERIOR in the selected-interior sign branch. It does not contradict the minimum exchange scale, since the length change is upwards. C4/ROOT OPEN.

## 1. Outward contact transfer for any genuine invariant both-interior continuum

Let Gamma be the fixed positively parametrized Jordan curve, Omega its interior, and let K be any nonempty compact connected swap-invariant continuum of distinct ordered genuine chords (A,B) on Gamma. Suppose both perpendicular completions
    C=O+i(B-A)/2, D=O-i(B-A)/2, O=(A+B)/2
are strictly in Omega throughout K. Put l=|AB|, lambda=min_K l>0, M=max_K l, and let D_G=diam Gamma. Define the unit direction u=i(B-A)/l. Then C=O+(l/2)u, D=O-(l/2)u. Choose R>D_G, fixed across K. The endpoints O+Ru and O-Ru lie strictly outside the convex hull of Gamma, hence strictly exterior: O belongs to conv Gamma and every point of conv Gamma is at distance <=D_G from O. This last bound follows by convexity from |A-Y|,|B-Y|<=D_G for every Y in Gamma, then extends to its convex hull. The same convex hull contains the closed Jordan interior (the complement of the convex hull is connected to infinity and avoids Gamma).

Use the two continuous outward ray sweeps
    Y_+(k,t)=O+((1-t)*l/2+t*R)u,
    Y_-(k,s)=O-((1-s)*l/2+s*R)u,
    0<=t,s<=1.
Both start strictly inside and end strictly outside; the initial and terminal distances from Gamma are uniformly positive on compact K. Let f be signed distance, positive inside. The compact full product zero relation
    Z={(k,t,s): f(Y_+(k,t))=f(Y_-(k,s))=0}
lies uniformly away from the boundary of the parameter square. At each k the localized mod-two zero degree of the two-variable product residual is one, by the one-dimensional degree for opposite endpoint signs on each ray and the product property. This does not require finite or transverse zeros.

Endpoint exchange sends O to O, u to -u, C to D and the two rays to one another. Thus Z has the free involution (k,t,s)->(swap k,s,t), and the two genuine outputs are exchanged. For each clopen subset of Z its localized mod-two degree is locally constant on K by compact isolation and homotopy stability, and is equal to the degree of its exchanged subset (exchange of parameter/target factors preserves mod-two degree). Nested finite invariant clopen chain partitions extract an invariant odd block at each refinement, since exchanged pairs contribute even degree. Their intersection is compact, connected, invariant and projects onto ALL K, as in equivariant-odd-contact-transfer.md. In particular this proof does not require a continuous choice of the first or last boundary crossing along either ray.

The physical output relation is a compact connected invariant family of (A,B,X,Y), X=Y_+(k,t), Y=Y_-(k,s) both genuine, projecting onto K. Its output pair projection K^+ is a compact connected swap-invariant genuine continuum, disjoint from equality. Each output is a perpendicular chord of the original in the same physical supporting line CD, extended strictly beyond BOTH C and D:
    |XY|=|AB|+|XC|+|YD| > |AB|.
Thus min_Kplus |XY| > min_K |AB| and max_Kplus |XY| > max_K |AB|, with a positive uniform gap for this fixed compact K. No assertion that the midpoint is unchanged: it shifts by half the difference between the two extension lengths. The direction is exactly rotated by a quarter turn, not merely approximate.

This transfer does not use a short-distance exterior lift. It remains valid even if the resulting length reaches or exceeds m_*. Swap invariance and avoidance of diagonal are preserved, but the resulting family's ordinary relative phase need not be essential. Do not label it an admissible competitor below e_*.

## 2. Uniform square-free budget across repeated outward transfers

Assume Gamma square-free. Fix the original positive lambda=min_K |AB|. On the compact space of all genuine ordered chords with length >=lambda, the continuous function
    max(dist(C,Gamma),dist(D,Gamma))
has a strictly positive minimum mu>0: a zero would give a nondegenerate genuine square. This is the same fixed-curve clearance as in minimal-exchange-completion-descent.md, and does not depend on which invariant continuum is used at later steps.

For EVERY output above, the extension endpoint distances obey
    |XC| >= dist(C,Gamma),
    |YD| >= dist(D,Gamma),
so
    |XY| >= |AB|+mu.
In fact the sum of the two completion clearances also gives a pointwise lower bound, but mu suffices uniformly. Projection onto all K gives
    min_Kplus l >= min_K l+mu,
    max_Kplus l >= max_K l+mu.
We can repeat this construction while the current genuine invariant family has both completions strictly interior throughout. Every subsequent chord length remains >=lambda, so the SAME mu applies at every step, even if the original clearance delta of a family tends to zero along the iterations. Since every output chord is genuine, its length is at most D_G. Thus at most
    floor((D_G-M)/mu)
successive outward steps from K are possible (using the maximal length bound M), and in particular an infinite chain of both-interior invariant continua is impossible. If K itself has both strict interior completions throughout, at least one step is possible, which also gives the necessary inequality M+mu<=D_G.

After finitely many steps there must be a genuine invariant family not entirely in the both-strict-interior completion region. More precisely, if each K_j for j=0,...,N were entirely both-interior, one could construct K_{N+1}, forcing M+(N+1)mu<=D_G; choose N=floor((D_G-M)/mu) to contradict this. The argument is an actual finite length budget, not a claim that there is a continuous family interpolating the different K_j in chord space.

For the surviving minimum exchange continuum of the preceding notes, K=K_0, M=e_*<m_*. This gives the new necessary strict bound
    e_*+mu<=D_G.
The older inward return transfer can saturate at e_*, whereas this outward one cannot saturate at its input length. It proceeds in the opposite direction, so the original minimum e_* is not contradicted.

## 3. Forced selected-side interior triple at the end of the chain

Under square-freeness recall the global antisymmetric completion phase h from c4-b-completion-phase.md. On every genuine compact connected invariant continuum disjoint from diagonal, h has a zero, at which both completions have the same strict selected sign sigma. If K_0 is entirely both-interior, necessarily sigma=+1 (interior). This sign is fixed for the entire curve, even on later longer continua.

Let K_j be the first output family that is not entirely both-strict-interior. It has some point with min(f(C),f(D))<=0. On the SAME connected family h=0 occurs with both residuals positive, hence min(f(C),f(D))>0 at that point. Connectedness yields a point where
    min(f(C),f(D))=0.
Square-freeness implies exactly one completion lies on Gamma and the other lies STRICTLY INSIDE Omega. Thus a genuine right-isosceles triple with missing interior fourth vertex is forced, at a diagonal length at least lambda+j*mu, at most D_G, and with missing-vertex clearance at least mu. This is a positive-scale exact triple of the selected sign (the opposite-exterior proper degree route gave exterior missing-vertex triples). In particular the no-short-triple, selected-interior minimum exchange branch cannot remain all-interior under successive perpendicular genuine contact extensions.

The exact triple can be linked to the original K_0 by a finite genuine geometric chain: K_j is the projection of the preceding compact output relation, so for that final triple choose a predecessor in K_{j-1}, then recursively one in each earlier family. Each step is a quarter-turn of the supporting chord direction, strictly extends past the two previous completions, and increases length by at least mu. These are actual genuine contacts on the SAME curve. This is only pointwise ancestor selection along a finite chain; no claim of a connected space of all such chains or a continuous predecessor choice (a fiber product of connected relations need not be connected). Nor does the final triple necessarily descend from an originally maximal chord of K_0.

## 4. Dual extremal consequence without assuming a subcritical exchange family

There always exists a noncollapsed invariant genuine continuum: choose a boundary parametrization gamma and the parameter-antipodal family (gamma(s),gamma(s+1/2)). Its lengths have positive minimum. For any fixed positive cutoff lambda_0 no larger than that minimum, maximize the MINIMUM length over all nonempty compact connected invariant genuine continua with every chord length >=lambda_0. The hyperspace compactness of Gamma² and closedness of connectedness, invariance and the length cutoff give an attained maximum E^up<=D_G. The functional min length is continuous under Hausdorff limits (uniform continuity of length). At any maximizing continuum the both-strict-interior alternative throughout is impossible, even without square-freeness, by section 1 and its uniform positive increase for that compact family. In the square-free selected-interior case, h=0 and connectedness then force an exact triple with missing interior vertex at length >=E^up. This dual maximum is not the same as the earlier minimum of maximal lengths; no equality between their values is assumed.

This establishes a genuine extremal selected-interior triple mechanism independently of the subcritical hypothesis, conditional only on the earlier paper-level global completion phase construction. When sigma is exterior, the global phase already excludes an entirely both-interior invariant family; this outward argument supplies no analogous exterior triple without further assumptions. The previously proved strict inward descent at a subcritical exchange minimum handles that selected-exterior branch.

## 5. What remains

The previous zero-winding branch now has two complementary actual operations: invariant separating-winding subsegment return (which may saturate), and invariant outward perpendicular extension (which cannot saturate and has a finite square-clearance budget). In the selected-interior branch there is an actual protected interior-missing triple reached by a finite perpendicular-contact chain from the short exchange family. This supplies interior-missing and exterior-missing triples on the same hypothetical curve, but their scales, centers and topological classes need not match. We have not forced an essential smaller exact triple, eliminated the saturation of the inward return, or produced a square. In particular an outward chain ending at a triple is not an infinite-growth contradiction, and the existence of triples of both missing signs is compatible with the current unproved square-free hypothesis. The next objective is to use the actual common-boundary winding and the opposite-exterior leg crossings to transfer an obstruction across this finite chain, or to exploit a genuine extremal configuration to remove the inward saturation. Preserve the earlier normalized/no-subcritical-exchange and odd reciprocal lens branches. All topology remains paper-level; Lean support is the elementary length-budget arithmetic.
