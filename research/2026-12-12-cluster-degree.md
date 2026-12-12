# C4 · A polynomial cost for two-sided radial excursions

This paper-level argument builds on [two-sided returns](2026-12-12-phase-returns.md).
It counts excursions through **either of two edge intervals**, including
bounces on the same side. The earlier logarithmic bound counts crossings
of a different, middle interval. The new ingredient is cancellation in
a restricted degree at the two ends of an excursion. The curve need
not stay outside the hollow core.

## Statement and stopping rule

Use the normalization and hypotheses of the two-sided result. In particular
\(0<h\le .01,\ kh\ge10^7,\ u=|z|^2-1,\ P=ku-\arg z\).
The genuine exact arm runs from \(u=0\) to \(u=h\) with \(P=0\).
Continue from its outer endpoint to the first hit of \(-w\) or \(h+w\),
where \(J=\lfloor\log(1/h)\rfloor,\ w=.04Jh\), assuming such a hit.
Continue the angle lift. Set
\[
 q=100(h/k+h^3),\qquad \eta=10^{-8}h^2,\qquad
 W(u)=h^2\,4^{\operatorname{dist}(u,[0,h])/(.04h)}.
\]
On the external continuation count components of \(u>.90h\) reaching
\(.95h\) or higher and of \(u<.10h\) reaching \(.05h\) or lower.
Include the initial upper component and an unfinished terminal component
if it qualifies. Let \(N\) be their total. They are finite by uniform
continuity. Each except possibly the initial one supplies a proper
crossing of \([.90h,.95h]\) or \([.05h,.10h]\), by last departure
before first arrival, with pairwise disjoint parameter interiors.

**Claim.** On a square-free curve, if
\[
                    100(N+2)^4 q\le\eta,                         \tag{1}
\]
then the entire path through the first exit has \(|P|<4^Jh^2\).
As a consequence, on one fixed hypothetical square-free Jordan curve,
along the large-winding sequence specified below, some one of the two
edge intervals must have order at least \((kh)^{1/4}\) genuine crossings.

Stop the prefix earlier if necessary at the first equality \(|P|=W(u)\),
including that point. As in the two-sided argument, \(w<.002\) and all
phases on this prefix have magnitude at most \(4^Jh^2<.07\).
Recount the qualifying components on this prefix; their number cannot
increase. Call their closures **excursions**. Extend the initial upper
one back to the last \(.90h\) on the exact arm. The remainder of the
external path between excursions, including any trailing part, consists
of **middle segments** in \([.05h,.95h]\). A middle segment between two
excursions has both endpoints in \(\{.10h,.90h\}\). A common endpoint
may give a singleton segment. All intervals in this description are
parameter intervals. In particular a middle segment may cross the same
level many times.

## A tunable phase test

Use the square and five equations in [the two-sided box](2026-12-12-phase-returns.md#a-box-for-measuring-phase-change).
For clarity rotate the anchor to \(A=r>0\), retaining its phase \(\phi\).
Let \(B=r+v,\ D=r+iv,\ C=r+(1+i)v,\ v=\sigma(X-iY)\).
Take \(\sigma=-1\) for upper excursions and \(+1\) for lower excursions.
Let \((a,b)=2r(X,Y)+\sigma(X^2+Y^2)(1,1)\) in vector notation.
The three target levels are \(u+\sigma a,u+\sigma b,u+\sigma(a+b)\).
Choose \(c=.235\) on excursions and \(c=.02\) on middle segments.
For any \(|\lambda|\le10\eta\) use independent intervals of half-width
\(10/k\) for \(a,b\), centered at
\[
                  ch+\lambda/(ch),\qquad ch-\lambda/(ch).
\]
By (1) each differs from \(ch\) by less than \(.001h\).
The contraction in the two-sided box still works on \([0,.14h]^2\):
subtract the signed quadratic term from each input and divide by \(2r\).
The inputs exceed \(.019h\), the quadratic is at most \(.04h^2\),
and the sup-norm Lipschitz constant is less than \(.29h\).

For independent parameters on a reference path let \(p_B,p_D,p_C\)
be their phases. Set three residuals equal to actual minus target levels.
The other two residuals are
\[
 \phi+\sigma ka-\beta-p_B-2\pi l,\qquad
 \phi+\sigma kb-\delta-p_D-2\pi n,
\]
where \(\beta,\delta,\gamma\) are the small arguments of \(B,D,C\).
Round the signed central values of \(ka,kb\) to the nearest lattice
points. The strict opposite signs on the corresponding faces follow
from the margin 10, rounding cost at most \(\pi\), and the phase and
argument bounds. Denote the five residuals by \(F\), taking the three
parameters first, then \(a,b\). The last quantity is
\[
 G=\Psi-\phi+p_B+p_D-p_C,\qquad \Psi=\beta+\delta-\gamma.
\]
At \(F=0\), a zero of \(G\) gives a genuine square by squared-radius
balance and addition of the angle equations. Its side is positive since
\(a>0\). Thus on a square-free curve \(G\ne0\) at every zero of \(F\).

At any anchor with \(0\le u\le h\) and all targets in this same range,
\[
                        |\Psi-\lambda|\le q.                    \tag{2}
\]
Indeed \((a^2-b^2)/4\) equals \(\lambda\) at the box center and differs
from it by at most \(6h/k\) throughout by the derivative bound.
Write \(Z=BD\overline C\). Then \(\Im Z=(a^2-b^2)/(4r)\) and
\(BD=rC+iv^2\). Hence \(|r\Re Z-1|\le 5h\), since
\(r^2,|C|^2\in[1,1+h]\) and \(|v|^2\le .04h^2\).
The arguments have magnitude below \(.01\), so
\(\Psi=\arctan((a^2-b^2)/(4r\Re Z))\).
Using \(|\arctan x-x|\le |x|^3/3\), \(|\lambda|\le10^{-7}h^2\)
and \(kh\ge10^7\) gives (2).

Whenever the three targets lie strictly between the reference endpoint
levels throughout an anchor path, the degree of \(F\) restricted to
\(G>0\) is constant along that path. Indeed there are no zeros on the
spatial faces, and the selected compact set of zeros is separated from
the other zeros. Local excision and homotopy invariance apply as in
[the common-root argument](2026-12-12-common-root.md#proof). We only
compare anchor times for each fixed \(\lambda\); lattice rounding need
not depend continuously on \(\lambda\).

## Middle segments

Suppose the starting phase \(P_i\) has magnitude at most \(\eta\).
The whole segment has phase within \(4q\) of \(P_i\). Otherwise take
the first displacement of \(4q\) and choose \(\lambda\) halfway between
the two phases. Use \(c=.02,\ \sigma=+1\) with just the exact arm as
reference. The increments sum to less than \(.042h\), so every target
is strictly in \((0,h)\). By (2), \(G\) has strict opposite signs on
the two anchor end faces, while the degree of \(F\) is one by the
coordinate face signs. This contradicts restricted degree invariance.

## Excursions and cancellation

Fix an excursion starting with phase \(\phi_0\) of magnitude at most
\(\eta\). Assume all preceding middle segments have starting phases
of magnitude at most \(\eta\), so the preceding estimate applies.
For any point of this excursion with level in \([0,h]\), write
\(\phi_1\) for its phase. We claim
\[
                   |\phi_1-\phi_0|\le 40(N+2)^3q.               \tag{3}
\]
The point need not be the end of the excursion.

For an upper excursion use as reference the entire prefix from the arm
start through a maximum level attained up to the excursion end. For
a lower excursion use the path from the original outer endpoint through
a minimum up to the excursion end if that minimum is negative, and the
exact arm alone otherwise. Here the end can be the earlier stop or the
radial exit. Upper anchors have \(u\ge .90h\), lower anchors \(u\le .10h\);
the changes have sizes in \((.234h,.236h)\) with sum in
\((.468h,.472h)\). Thus throughout the excursion all targets are strictly
between the endpoints of the respective reference. At both tested anchor
times **all targets are strictly between \(.10h\) and \(.90h\)**.
This is also true at an arbitrary central point of an unfinished
excursion. It is the reason for using these two edge intervals.

Cut the reference into its exact arm part, middle segments and excursion
parts, using the same cuts at both anchor times. A cut at an extremum
beyond the original band lies inside an excursion. If the exact arm
alone suffices, take it as one piece. In all cases no middle segment is
cut in its interior: the lower reference can start at the outer endpoint
inside the initial excursion, and the upper reference can include the
exact arm up to that excursion. No excursion part can contribute to a
radial match at the two tested times. The remaining pieces \(i\) are
the initial exact piece if present and complete earlier middle segments,
at most \(N+2\) in number. Their endpoint levels are below or at
\(.10h\) or above or at \(.90h\). Each has phases within \(4q\) of
a fixed \(P_i\), using zero for the exact piece.

Let \(d_i\) be the final minus initial indicator of level at least
\(.90h\) on piece \(i\). The sum of the \(d_i\) is \(+1\) or \(-1\)
by telescoping, since the discarded excursion pieces stay on one side
and the two reference endpoints are on opposite sides. On a triple
of pieces \(i,j,l\) the full degree of \(F\) equals \(d_i d_j d_l\)
at either tested anchor time. Indeed each radial coordinate has fixed
strict face signs determined by the two endpoint levels. If a pair
has equal signs the degree is zero by homotopy to a constant in that
coordinate; otherwise homotope to signed coordinate maps. The two
change coordinates each have orientation \(\sigma\), with product one.
There are no zeros at the cuts. Singleton pieces can be omitted.

Define the integer step function
\[
 S(x)=\sum_{i,j,l} d_i d_j d_l\,
       {\bf1}_{\{x+P_i+P_j-P_l>0\}} .
\]
It is zero below \(-3\eta\) and equals \((\sum d_i)^3\ne0\) above
\(3\eta\). Let \(E\) be the union of closed intervals of radius \(14q\)
around **every** \(-P_i-P_j+P_l\), including triples of degree zero.
Its total length is at most \(28(N+2)^3 q\). By (2), on each triple
the sign of \(G\) at a tested time with phase \(\phi\) agrees with
the sign in \(S(\lambda-\phi)\) whenever \(\lambda-\phi\notin E\):
the error is at most \(q+12q\). Additivity and the restricted degree
invariance therefore give
\[
 S(\lambda-\phi_0)=S(\lambda-\phi_1)
 \quad\text{if both arguments avoid }E,\quad |\lambda|\le10\eta.
\]

Suppose \(\Delta=\phi_1-\phi_0>40(N+2)^3q\). Choose
\(x\in(4\eta,4\eta+\min(\eta,\Delta))\) whose residue class modulo
\(\Delta\) misses \(E\). Such a choice exists because projection
modulo \(\Delta\) preserves the length of the proposed open interval, cannot increase the total length of the forbidden intervals, and (1)
makes \(|E|<\eta\). Starting at \(x\), subtract \(\Delta\) repeatedly
until strictly below \(-4\eta\). At each step choose \(\lambda\)
equal to the current argument plus \(\phi_0\), of magnitude at most
\(6\eta\). The displayed equality preserves \(S\), contradicting its
two tails. For negative displacement start in
\((-4\eta-\min(\eta,|\Delta|),-4\eta)\) and move upward. This proves
(3), without a bound assumed on \(\phi_1\) beyond the stopping rule.

## Completing the induction and treating a possible early stop

Starting with phase zero, apply (3) and the middle estimate alternately.
All starts and all phases in the central band \(0\le u\le h\) have
magnitude at most
\[
       40N(N+2)^3q+4(N+1)q\le 100(N+2)^4q\le\eta .
\]
This uses only previous middle segments in (3). A trailing incomplete
middle segment uses the exact reference and needs no endpoint
condition. Thus equality with \(W\) cannot occur in the central band.

An equality outside it lies in a qualifying excursion, possibly cut
short by that very equality. Use the same excursion reference and
anchors through the equality. Choose the box of the two-sided result
with \(D_0=10^{-6}h^2\), namely changes centered at
\(.235h\pm32D_0/h\) of half-width \(D_0/h\), ordered for the terminal
phase sign. Then \(6D_0<|\Psi|<9D_0\) with that sign, and the same
five face conditions hold since (1) ensures \(10h/k\le D_0\).
At the start, on \(F=0\), all three reference phases and the anchor
phase have magnitude at most \(\eta\), so \(G\) has the sign of
\(\Psi\). At the final anchor each target is central or closer to the
central band by more than \(.04h\), without overshooting to the other
side. Hence on \(F=0\) each matched phase has magnitude at most
\(W(u_{\rm end})/4\), by the central estimate or the stopping rule.
As \(9D_0<W(u_{\rm end})/4\), the sign of \(G\) there is the opposite.
The full degree is \(+1\) or \(-1\); restricted invariance excludes this
change. This also excludes simultaneous equality and radial exit.
The claim follows.

## Fixed-curve consequence and limits

Use physical squared radius \(R^2(1+u)\) on the same fixed curve with
\(R\to0\), and put \(L=1+\log(1/R)\). If \(kh/L^2\to\infty\), (1)
must eventually fail by the [fixed-curve cost](2026-12-12-phase-returns.md#cost-on-the-fixed-curve)
applied to the full exit bound. Moreover \(kh^2\to0\): apply that same
two-band calculation directly to quarter and three-quarter levels of
the original exact arm, replacing \(w\) by \(h\). The initial angular
ranges are \(kh/(6300T)\), and the preliminary doubling count is
\(O(1+\log(1/h))\), giving
\(kh=O_\Gamma(L(L+\log(1/h)))\). Consequently
\(\log(1/h)/\sqrt{kh}\to\infty\). Thus \(q\le200h/k\) eventually,
and failure of (1) gives \((N+2)^4>10^{-8}kh/20000\).
At least one of the two edge intervals then has
\(\Omega((kh)^{1/4})\) crossings on the external continuation.

The argument supplies no upper bound on this count. It neither
extracts an exact arm from general paired winding nor proves C4.
