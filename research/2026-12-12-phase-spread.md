# C4 · Phase separation across genuinely returning passages

This paper-level refinement of [cluster degree](2026-12-12-cluster-degree.md)
charges only the number of distinct phase intervals visited. There is no
bound on the number of visits within an interval. In particular the many
nearly coincident passages in the [folded-return construction](2026-12-12-folded-return.md)
cannot by themselves supply the required separation.

## Count distinct starts on the stopped path

Use the hypotheses, notation, first exit, stopping rule and decomposition
of [cluster degree, §1](2026-12-12-cluster-degree.md#statement-and-stopping-rule).
In particular \(P=ku-\arg z\) uses the continuous lift matched to the exact
arm, and
\[
 q=100(h/k+h^3),\qquad \eta=10^{-8}h^2,\qquad
 W(u)=h^2\,4^{\operatorname{dist}(u,[0,h])/(.04h)} .
\]
The decomposition stops at the first radial exit or first equality
\(|P|=W(u)\), whichever comes first. Use the intervals
\(I_j=[jq,(j+1)q)\), \(j\in\mathbb Z\). Let \(M\) be the number of
intervals containing zero or a **middle-segment starting phase of
magnitude at most \(\eta\)**. Include a trailing middle segment if
present. The cutoff ensures that even if phases later escape, the
count concerns starts at which the middle estimate applies.

**Claim.** On a square-free curve, the inequality
\[
                       100 M^4 q\le\eta                         \tag{1}
\]
implies \(|P|<4^Jh^2\) throughout the path to the radial exit,
irrespective of the return count.

### A uniform bound for one excursion

Assume (1), so \(q\le\eta/100\). This suffices for the numerical box
estimates and the middle-segment estimate of cluster degree. Suppose
an excursion starts with \(|\phi_0|\le\eta\), and all earlier middle
segments have starting phases of magnitude at most \(\eta\). We show
that at **every** point of this excursion with \(0\le u\le h\) its
phase \(\phi_1\) satisfies
\[
                         |\phi_1-\phi_0|\le40M^3q.              \tag{2}
\]

Use the same reference, cuts and five-residual degree as in
[the excursion argument](2026-12-12-cluster-degree.md#excursions-and-cancellation).
At the two tested times the three targets are in \((.10h,.90h)\).
Thus at those times only the exact piece and complete earlier middle
segments can enter the degree sum. These pieces have representative
phases \(P_i\) (zero or the starting phase), with every actual phase
within \(4q\) of its representative. Their signed radial degrees \(d_i\)
sum to \(+1\) or \(-1\). For the step function
\[
 S(x)=\sum_{i,j,l}d_i d_j d_l\,
             {\bf1}_{\{x+P_i+P_j-P_l>0\}},
\]
the same restricted degree invariance yields
\(S(\lambda-\phi_0)=S(\lambda-\phi_1)\) for \(|\lambda|\le10\eta\)
provided both arguments avoid the closed \(14q\)-neighborhoods of all
\(-P_i-P_j+P_l\). **Every triple stays in this test**, even one with
zero signed product. We do not combine or discard degrees of repeated
visits before taking the sign restriction.

Replace each representative in the exceptional set only by the left
endpoint of its phase interval. The three replacements change a center
by at most \(3q\). Consequently the exceptional set is covered by at most
\(M^3\) intervals of radius \(17q\), total length at most \(34M^3q<\eta\).
If \(\Delta=\phi_1-\phi_0>40M^3q\), choose
\(x\in(4\eta,4\eta+\min(\eta,\Delta))\) whose residue class modulo
\(\Delta\) avoids the cover. The projected cover has length at most
\(34M^3q\), less than the length of this projected interval. Subtract
\(\Delta\) until below \(-4\eta\), each time taking \(\lambda\) equal to
the current argument plus \(\phi_0\). Its magnitude is at most \(6\eta\).
The equality preserves \(S\), impossible since the two tails have
values \((\sum d_i)^3\ne0\) and zero. For negative displacement start
on the negative side and move upward. This gives (2), including at
central levels of the last, possibly incomplete excursion.

### A chain with repeated visits

Record zero followed by the middle-segment starts in time order. As long
as earlier starts are within the cutoff, the middle estimate bounds
the phase change on each such segment by \(4q\). On the next excursion
use (2) whenever its initial phase is within the cutoff. Thus consecutive
recorded values differ by at most \(4q+40M^3q\), with just the excursion
term for the first transition from zero. Their interval indices differ
by at most \(45M^3\), since taking floors costs at most one.

Here is the induction that prevents a first failure of the cutoff.
For a prefix of the record already verified, draw an edge between each
pair of consecutively visited indices. The graph is connected on at
most \(M\) vertices. A simple path from index zero to any visited
index uses at most \(M-1\) edges, so its absolute index is at most
\(45(M-1)M^3\). Hence every verified starting phase has magnitude at
most \(46M^4q\). This holds initially for the single value zero.
The middle estimate now keeps the following segment within \(50M^4q\)
in magnitude. The next excursion starts within the cutoff, and all
its phases with \(0\le u\le h\) are bounded in magnitude by
\(50M^4q+40M^3q\le90M^4q<\eta\). For the initial excursion one uses
(2) directly from zero. In particular any new recorded start qualifies
for the count \(M\); its edge satisfies the required index bound.
This proves the induction. An unfinished segment or excursion needs
no further transition.

Every central phase on the stopped path therefore has magnitude at
most \(\eta\). Equality with \(W\) is impossible there. Outside the
central band the [terminal test of cluster degree](2026-12-12-cluster-degree.md#completing-the-induction-and-treating-a-possible-early-stop)
applies verbatim: the three initial target levels are central, the
terminal matched phases have magnitude at most \(W(u_{\rm end})/4\),
and \(10h/k\le10^{-6}h^2\) by (1). The two restricted degrees would
differ, excluding equality even at the radial exit. This proves the
claim.

## Separation along entire crossings

On one fixed hypothetical square-free Jordan curve take the physical
squared radius \(R^2(1+u)\), with \(R\to0\), \(L=1+\log(1/R)\) and
\(kh/L^2\to\infty\). As in [the fixed-curve calculation](2026-12-12-cluster-degree.md#fixed-curve-consequence-and-limits),
the full exit bound would imply \(kh=O_\Gamma(L^2)\). Applying the
nearby-band estimate directly to the exact arm gives \(kh^2\to0\),
so eventually \(q\le200h/k\) and \(q\le\eta/100\). Thus (1) must
fail and
\[
                        M^4>10^{-8}kh/20000.
\]

Discard the interval containing zero and, if needed, the interval of
a trailing middle start without a following excursion. For each
remaining occupied interval take one qualifying middle start \(P_i\).
From that start through the first hit of \(.95h\) on the following
upper excursion or \(.05h\) on the following lower excursion the
whole path stays in \([.05h,.95h]\). The exact-reference
[middle estimate](2026-12-12-cluster-degree.md#middle-segments)
therefore keeps this entire combined portion within \(4q\) of \(P_i\).
It uses only \(|P_i|\le\eta\) and \(q\le\eta/100\), independent of (1).
Take the last departure from the nearer gate endpoint before that hit.
This gives a genuine proper crossing of \([.90h,.95h]\) or
\([.05h,.10h]\). Different chosen starts use different excursions.

Select one residue class of the occupied indices modulo 12 and one
of the two gates by pigeonhole. There are at least \((M-2)/24\)
crossings of that gate with pairwise disjoint parameter interiors.
Their starting representatives differ by at least \(11q\), hence
their **entire lifted phase images** are pairwise separated by at
least \(3q\). They all lie in \([-\eta-4q,\eta+4q]\), so there is
no angular wrap ambiguity when comparing points at the same squared
radius. The conclusion is \(\Omega((kh)^{1/4})\) phase-separated
crossings on a common gate. It gives no scale-independent Euclidean
clearance.

The folded-return construction permits arbitrarily many local returns
with \(|P|<\epsilon\) on each continuation using its own slope.
Choosing \(\epsilon<q\) for that slope places all these phases in
just two intervals. Those folds cannot account for the separation
required here before a global radial exit. The construction supplies
no such exit, so there is no contradiction. Excluding genuinely
phase-separated returns and extracting an exact arm from general
paired winding both remain open.
