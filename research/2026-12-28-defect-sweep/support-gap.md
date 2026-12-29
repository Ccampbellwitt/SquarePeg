# Midpoint degree on two split arcs

December 28, 2026. Paper results. The Lean input for the first construction is [Quarter.quarter_pairs](../../SquarePeg/QuarterPair.lean). The degree and continuation arguments below are independent paper arguments. The unrestricted square peg conjecture remains open.

## 1. A prescribed line at positive size

Write Γ for a Jordan curve and fix a unit vector n. Choose any minimum point A and maximum point B for h(X) = n·X. For a chord p write m(p) for its midpoint, d(p) for its directed vector, L(p) for its length and τp for its reverse. Use both arcs α and β from A to B, parametrized in opposite senses around Γ. On the parameter square set

    f(s,t) = h(α(s)) + h(β(t)) − h(A) − h(B).

On the two edges s=0 or t=0 this is nonpositive, and on s=1 or t=1 it is nonnegative. The low and high corners (0,0),(1,1) have strict signs. A compact connected subset of the zero set joins (0,1) to (1,0). Indeed perturb by ε(s+t−1), approximate by a piecewise affine function on a fine triangulation keeping the corner zeros and the other boundary signs strict, and avoid all other zero vertices. The polygonal zero locus has one arc between the two corners, together with possible loops. At the two zero corners use a single incident triangle or a fan with exactly one change of sign. Pass to a Hausdorff limit of the arcs. This proof works for every continuous f with the same boundary signs.

Map this continuum to ordered chords (α(s),β(t)) and adjoin its reverse. These two compact connected sets meet at AB and BA. The only possible collapses on the split square are the excluded low and high corners. In fact there is a positive floor uniform over all n and all choices of supporting contacts. Otherwise take convergent subsequences of n,A,B and the chord endpoints. The limiting A,B are distinct since Γ has positive width in every direction. The two limiting arcs meet only at A,B. Collapse at either contradicts the midline equation by strict width.

Apply the quarter-pair theorem on this compact connected space with involution τ and odd unit vector d/L. On the resulting connected family of perpendicular pairs, R(p,q)=(q,τp) preserves the family. Each of

    L(q)−L(p),      (in)·(m(q)−m(p))

changes sign under R. Here i is counterclockwise rotation by a quarter turn. Thus there are equal perpendicular chords with both midpoints on the prescribed support midline. There are also centered perpendicular chords there, possibly of unequal lengths. Both results have the uniform floor. The two zeros need not come from the same application of the intermediate value theorem.

## 2. An integer degree that must change sign

Here is a sufficient criterion for a square, allowing more flexible scalar equations than the fixed support midline. Let A_r,B_r be distinct continuous marks on Γ, 0≤r≤1, interchanged at the end. Write α_r for the positive arc from A_r to B_r and β_r for the other arc in the same endpoint order. Use affine circle-parameter parametrizations along these arcs. Let f_r be a jointly continuous real reading on unordered chords, with

    f_r(A_r,X) ≤ 0 ≤ f_r(B_r,X)     for every X on Γ,
    f_r(A_r,A_r) < 0 < f_r(B_r,B_r).

Let g_r be another continuous real reading on unordered chords. Require f_1=−f_0 and g_1=−g_0. Suppose that for genuine p,q with d(q)=i d(p) the simultaneous equations

    f_r(p)=f_r(q)=0,     g_r(p)=g_r(q)

imply m(p)=m(q). Then Γ contains a positive-size square. In fact one occurs with both chords joining the two split arcs for some r and satisfying the two displayed tests.

**Proof.** Suppose no such configuration occurs. On the two split squares we may work in a sufficiently thin closed band around f_r=0. All chords in the band have a positive length floor. Put v=d/L, c=det(v(p),v(q)), a=max(c,0), b=max(−c,0). Define

    T_r(p,q) = ( v(p)·v(q),  a(L(q)−L(p)) + b,  a(g_r(q)−g_r(p)) ).

This vector is nonzero on all ordered pairs of chords in the band, including independent reversals. At negative cross the second entry is positive. At positive cross the only possible zero has c=1 and all the required equations. Nonvanishing on a common band now follows from compactness. Normalize T to the two-sphere. On c>0, R sends the normalized map to its antipode. On c≤0 the map misses both poles ±(0,0,1). We only need the equivariance on c>0.

For oriented 1-cycles E,F of admissible chords define B_r(E,F) to be the degree on E×F, by pushing the product cycle to the sphere and reading the coefficient of its fundamental class. This is bilinear and invariant under homologies within the admissible band. The identity

    B_r(E,F) = B_r(F,τE)

follows by computing the first degree at (0,0,1), the second at (0,0,−1), and excising c≤0. On the remaining open region R reverses the product orientation and the antipodal map reverses sphere orientation. The two signs cancel. This computation also works with singular cycles by naturality of the relative fundamental class at each pole.

Use the oriented polygonal zero locus from §1 for an arbitrarily close approximation on the split square. Orient it as the interior boundary of the negative region. Add its image under τ with transported orientation to form a closed cycle C. The two ends of the spanning arc cancel against those of its reverse-chord image. Its integer

    b_r = B_r(C,C)

is independent of the sufficiently fine approximation. Indeed two negative regions have identical outer boundary along the low edges, and their difference is supported in the band. The difference of their interior boundary chains therefore bounds there. This argument can use a common refinement of the triangulations. It also works when f itself has zeros on boundary intervals. A single sufficiently accurate approximation on the parameter square remains admissible for all nearby r by uniform continuity. With the same parameter cycle the chord maps then vary continuously, making b_r locally constant and hence constant.

At the end, the change on the parameter square is (s,t)↦(1−t,1−s), and the chord is reversed. Reversing the sign of f interchanges the two regions and reverses the interior boundary orientation, cancelling the orientation reversal of the parameter change. In any case a common orientation reversal in both factors would not affect B. Reversal of g reflects the third coordinate of T. Thus b_1=−b_0.

**Parity check.** Write C=P+E+τE, where P is the spanning arc completed by its reverse-chord copy and E is the sum of the remaining closed curves. Then

    B(C,C) = B(P,P) + 4 B(P,E) + 4 B(E,E).

Indeed τP=P, and the preceding bilinear identity gives equality of the four mixed terms and separately of the four terms involving E alone. The main loop can be parametrized by u modulo 2π so P(u+π)=τP(u). Its direction v(u) has odd degree k by antipodality.

For B(P,P), compare the last two coordinates of T, viewed as a complex number, with the reference

    a (v(u)² − v(w)²) + b.

Keep the first coordinate. The reference is nonzero as a three-vector. Its degree is ±2k². To see this, first use unit directions exp(iu),exp(iw), so the positive-cross equator has w=u+π/2 and the last two coordinates there are 2 exp(2iu). The first coordinate crosses zero transversely with constant sign as w−u increases. The other equator branch misses the evaluation pole (0,0,1). Precomposing with v×v multiplies degree by k².

Linearly interpolate to the reference before normalizing. Any zeros of this vector homotopy lie in c>0, where the order-four map

    (u,w,t) ↦ (w,u+π,t)

acts freely and reverses orientation. It negates the vector there. The total integer local zero index is a multiple of four. One justification is to take a compact invariant neighborhood of all zeros in the interior of c>0 and away from the time endpoints. On that open free quotient, the vector defines a section of the bundle associated to the sign representation on real three-space. Approximate by a smooth transverse section near the compact zero set, with the perturbation vanishing outside the neighborhood. This can be done by local smooth approximation and finitely many bump-supported coordinate perturbations on the quotient, keeping the transition collar nonzero. Upstairs the isolated zeros occur in four-element orbits. Reversing source and target orientations together preserves every index. The boundary degree difference is the total index up to sign.

It follows that b_r is 2 modulo 4. This contradicts b_1=−b_0 for a constant integer. No alternating-order assumption about the four parameters is used. In particular the proof cannot discard folded pairs when computing the degree. A simultaneous zero has four distinct points because genuine centered perpendicular chords of equal length do.

## 3. What changing supports would have to do

Under square exclusion define b(n,A,B) as above using

    f(p)=n·(m(p)−(A+B)/2),      g(p)=(in)·m(p)

for support contacts A,B. This function is locally constant on the compact incidence space of such triples. The same parameter square and approximate cycle work for all sufficiently close triples, with nonvanishing along a short interpolation by uniform closeness. It changes sign under (n,A,B)↦(−n,B,A). Consequently some change of a single support contact at fixed n must change b by 4 modulo 8. Otherwise b modulo 8 would be independent of both contacts, descend to a continuous function on the circle by compactness, and be constant. Negation exchanges the only two possible residues 2 and 6.

The two contacts with different residues may be chosen at the ends of one missing interval on a support line. Indeed, order the contacts linearly on that line. Two nonempty compact color classes have a closest opposite-colored pair. Their intervening open segment is disjoint from Γ. Moving the minimum contact suffices by changing n to −n if necessary.

Here is the precise cross term for such a jump. Label the minimum contacts A,A′ so that the positive circle order is A,A′,B and write J,X,Y for the successive positive arcs. Approximate the common height on Γ by a piecewise affine function with precisely these two minima and the one maximum B. Keep their heights exact and perturb all other vertex heights into the open range, avoiding complementary vertex heights. This works by mesh refinement and uniform continuity. Write Z_UV for the oriented interior zero chain of the sum-of-heights equation on U×V in the positive parameter orientations. The reversal τ carries Z_UV to −Z_VU. On the two split squares one obtains

    C_A  = −Z_JY − Z_XY + Z_YJ + Z_YX,
    C_A′ = −Z_XJ − Z_XY + Z_JX + Z_YX.

Here the minus signs come from reversing the second parameter in each split square. At an extra extreme on a low or high edge the two incident interior branches meet tangentially in the topological sense of a return to the same side. These chains still compute the same cycles as in §2. Their negative regions have the same outer boundary as strict approximations, and their difference from those regions is supported in the thin band. On J×(X∪Y) the zero chain D=Z_JX+Z_JY is closed. Its only outer-edge contacts are at (A,B),(A′,B), each with both branches returning inside. No collapse occurs since J avoids B and its endpoints have minimum height. All pairs between cycles here are admissible by taking the approximation sufficiently close and using compactness on this finite union of split squares.

Thus C_A′−C_A=D+τD and

    b(n,A′,B) − b(n,A,B) = 4 [ B(C_A,D) + B(D,D) ].

The bracket must be odd at some gap if Γ is square-free. The factor four alone is insufficient to force a contradiction. The missing argument is to exclude an odd bracket for genuine support gaps, or to bypass those gaps by a different sweep. This is an actual restriction even with infinitely many supporting contacts. It gives an obstruction located on one genuine omitted segment of the convex hull boundary.

## 4. A flexible sufficient condition involving only anchored chords

For the continuous exchanging anchors in §2 choose continuous unit vectors n_r with n_1=−n_0 and n_r·(B_r−A_r)>0. Suppose that whenever p is a chord from A_r and q is a chord from B_r with d(p)⁴=d(q)⁴ in complex notation, one has

    n_r·m(p) ≤ n_r·m(q).                                      (*)

Allow zero chords. Then Γ contains a square.

To see this, fix the compact base of (r,z) with |z| at most diam(Γ)⁴. In each fiber z=d⁴ form the maximum of the left reading over chords from A_r, and minimum of the right reading over chords from B_r. For empty fibers use respectively a constant below all readings or its negative above all readings. The lower bound is upper semicontinuous and the upper bound lower semicontinuous by compactness. At z=0 replace both bounds by n_r·(A_r+B_r)/2. This increases the lower and decreases the upper bound on a closed set in a way preserving semicontinuity. At the ends of the time interval require opposite choices of the interpolating threshold. First choose a continuous intermediate function at r=0 by the continuous insertion theorem for semicontinuous bounds on a compact metric space, and use its negative at r=1. Tighten both bounds to those chosen values on these closed faces, retaining semicontinuity. A second insertion gives a continuous function H(r,z) between the bounds with all the specified values. Now use

    f_r(p)=n_r·m(p)−H(r,d(p)⁴),       g_r(p)=(in_r)·m(p).

The first reading has all boundary signs, and its correction is shared by equal perpendicular chords. Hence the hypotheses of §2 hold. In particular, no global selection of a point on Γ maximizing each linear functional is needed for this criterion.

For n directed from A to B, write l=|B−A|. Comparing two anchored chords of common length s and perpendicular directions, their projected midpoint difference is at least l−s/√2. For identical directed vectors it is l. For opposite directed vectors the comparison can fail when the first vector projects beyond B and the opposite vector based at B projects beyond A. This last obstruction genuinely occurs for arbitrary marked Jordan curves. For instance on the boundary of the rectangle [−1,2]×[0,1] take A=(0,0), B=(1,0), and chords from A to (2,0) and B to (−1,0). Their midpoint projections are in the reverse order for every n with n·(B−A)>0. The rectangle has squares, so this example only rules out automatic feasibility of the criterion for arbitrary anchor choices. Neither a sweep satisfying (*) nor the evenness of the bracket in §3 has been proved for arbitrary Jordan curves.

## 5. The odd gap forces a strict perpendicular reversal

There is a useful extra conclusion at the specific gap from §3. Keep B fixed at its true maximum and move the other anchor U continuously along J from A to A′, keeping n fixed. Throughout J one has h(U)<h(B). To see this, close each of the two complementary arcs from A to A′ by the missing support segment. The two Jordan interiors lie in the same closed support strip, and both contain the inward half of a sufficiently small disc at an interior point of the segment. One open arc lies in the interior of the other closed loop. Indeed each open arc lies wholly inside or wholly outside the other loop by connectedness and disjointness. If both were outside, the two interiors would avoid the other boundary, and their intersection would imply mutual containment, hence identical boundaries. An open arc inside the other loop cannot reach the maximum support line. Thus it is J that lies inside, since the complementary arc contains B.

If (*) held for the anchors U,B along J, the same insertion proof would give a continuous threshold H with both terminal values equal to the original midpoint height (h(A)+h(B))/2 for all z. Those terminal values satisfy the anchor inequalities at the two true supports. The proof of local constancy in §2, now with these two endpoint values and g=(in)·m throughout, would give the same integer at A and A′. Hence (*) must fail strictly somewhere.

In this particular application parallel chords are harmless. If d(p)=d(q), their midpoint projections differ by h(B)−h(U)>0 in the desired order. If d(p)=−d(q), then

    n·(m(p)−m(q)) = h(U+d(p))−h(B) ≤ 0,

since B is a true maximum. Consequently a square-free Γ must admit a genuine omitted support segment AA′, an interior point U of its inner arc J, and points P,Q on Γ with

    P−U = ±i(Q−B),       h(U)+h(P) > h(B)+h(Q).

In particular h(Q)<h(U), and the common chord length is strictly greater than √2(h(B)−h(U)). This is a positive, gap-dependent lower bound because J is compact and avoids the maximum line. The ordered pair of midpoints has reversed strictly in the normal projection. The two chords here are not asserted to share a midpoint.

For example, the degree argument proves the conjecture for any curve on which every omitted support segment, at either choice of support direction, has its inner arc at projected distance at least diam(Γ)/√2 from the opposite support line. This follows directly from the strict length inequality. More generally one may replace diam(Γ)/√2 by half the maximum over all chords with vector d of |n·d|+|(in)·d|. No such estimate for all Jordan curves has been established.

## 6. Prescribing the direction of the reversal

The comparison in §5 can be sharpened. This is still a paper argument. Fix the gap with different endpoint degrees, its opposite maximum B, and an arbitrary continuous real function λ of the moving point U on J. Write h(m)=n·m and t(m)=(in)·m. For each U compare the two readings

    g_U(p) = t(m(p)) − λ(U) h(m(p)),
    f_U(p) = h(m(p)) − H(U,d(p)⁴,g_U(p)).

For equal perpendicular chords with both f values zero and equal g, the two H values agree, so the two h values agree as well. Equality of h and g then forces the two midpoints to agree.

Suppose every pair p=UP and q=BQ with the same fourth power **and the same g** satisfied h(m(p)) ≤ h(m(q)). On the compact product of J, a closed disk containing all fourth powers and a closed interval containing all g values, take lower and upper bounds as in §4. Use the fibers of the pair (d⁴,g) in place of d⁴. Compactness again makes the maximum of the U-readings upper semicontinuous and the minimum of the B-readings lower semicontinuous, allowing the same empty-fiber conventions. At d⁴=0 set both bounds to (h(U)+h(B))/2 for every g. This is admissible because the only actual chords there are collapsed. At U=A and U=A′ set both to the original constant midline height. These changes preserve semicontinuity since on each of those closed sets the lower bound only increases, the upper only decreases, and the new values are continuous and agree on intersections. Continuous insertion gives H.

The resulting f has the sign constraints and strict corner inequalities of §2. Its endpoint values coincide with the original cut functions. To compare the endpoint degrees to those in §3, continuously vary the constant shear from zero to the endpoint shear, keeping the original f fixed. On the zero level both midpoints have the same h, so this shear preserves the test for a zero of the three-vector. The local degree argument of §2 therefore equates the two endpoint degrees, a contradiction.

It follows that some pair has a strictly reversed projection and

    m(p) − m(q) = s [n + λ(U) in],      s>0.

Identical or opposite vectors are excluded as in §5. Both chords have positive length, and U is interior to J. Take λ(U)=t(B−U)/h(B−U), continuous because J stays strictly below the upper support. Writing w=B−U, there is then a number r>0 with m(p)−m(q)=rw. The equal perpendicular vectors have difference 2(1+r)w. Solving gives, for one common sign,

    P = B + r w ± (1+r) i w,
    Q = U − r w ± (1+r) i w.

These are four distinct points. Relative to U=0 and B=1, the upper or lower pair has real coordinates 1+r and −r and common nonzero height of magnitude 1+r. Thus an obstructive support gap requires an isosceles trapezoid with **one base joining its recessed arc to a true opposite maximum**. Its common diagonal length is √2(1+r)|w|. The two base lines are separated by (1+r)|w|. The midpoint distance of the diagonals is r|w|. This is positive size uniformly in U, because min on J of h(B−U) is positive. The upper support also forces (1+r)|t(w)| ≥ r h(w) by h(P)≤h(B).

Taking different λ may select different chords and different U. Nothing here forces r to vanish. For a fixed gap with a positive floor, a sequence with r tending to zero would suffice by compactness.

## 7. Two further restrictions from the support lines

Write H=h(B−U), T=t(B−U), and let ε be the common sign in §6. Reading the heights of P and Q at the two support lines gives

    (1+r) ε T ≥ r H,
    h(U) − h(A) ≥ r H + (1+r)|T| > |T|.

In particular every obstructive gap must have an interior point U with

    0 < |t(B)−t(U)| < h(U)−h(A).

Consequently the degree argument gives a square if, for every missing support segment and every opposite maximum B, its recessed arc avoids this strict inequality. This condition concerns projected distances on the original curve. It is not assumed for the unrestricted conjecture.

There are also pairs at the limiting tangential directions, potentially with different bases. Take λ constant and tending to positive infinity or to negative infinity. For each chosen pair the normal component of the midpoint difference is positive and tends to zero by boundedness of the curve. The common length stays above √2 times the minimum of H on J by §5. Compactness gives a limit of positive-length equal perpendicular chords, one from J and one from B. Their midpoint difference cannot vanish under square exclusion. Thus the limit is strictly tangential, in the chosen sign. This argument does not place the two signs at the same U or in a connected family of equal perpendicular chords. Obtaining an intervening zero at that protected size remains the missing step.
