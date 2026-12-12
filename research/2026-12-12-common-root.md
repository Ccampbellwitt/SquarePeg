# C4 — matching two inner passages to a single point of a backtracking outer passage

2026-12-12. Paper-level degree argument extending [PR205, §3](2026-12-11-connector-continuation-audit.md). The new step uses the last radial hit to localize a degree change. It needs no monotonicity or narrow angular corridor on the outer passage. The two inner passages may start at the same noncentral point. Existence of passages satisfying the hypotheses on an arbitrary hypothetical square-free Jordan curve remains open.

## The common-root constraint

Work in oriented Euclidean coordinates about a chosen origin. All passages below are continuous parametrized subarcs of the same square-free curve. Use squared radii. Let
\[
 0<e,\qquad 4e<h^2\le a/100,\qquad 2e<p<h^2-2e.
\]
Use a reference in \([a-e,a+e]\) with lifted angular oscillation \(\Theta\). Use an outer passage \(D\) confined to
\([2a-h^2-3e,2a+3e]\), from the lower to the upper endpoint, of lifted angular oscillation \(W\). Parametrize it on \([0,1]\). Fix the **last** parameter \(s\) with \(|D(s)|^2=2a-p\), and write \(D_*=D(s)\).

Take any family of inner passages \(B_i\), each parametrized on \([0,1]\), from one common point \(P\) with \(|P|^2<p-2e\) to radius \(h\), confined to the closed disk of radius \(h\). Write
\[
 E_i=\{t: p-2e\le |B_i(t)|^2\le p+2e\},\qquad
 d_i(t)=\det(D_*,B_i(t)).
\]
If \(W<\Theta-3\pi\), at least one of the following holds for the **entire family**.

* Every \(E_i\) contains a point with \(d_i\le e\).
* Every \(E_i\) contains a point with \(d_i\ge -e\).

In particular one passage uniformly above \(e\) and another uniformly below \(-e\) on their respective windows force \(W\ge\Theta-3\pi\). These are tests against the one actual point \(D_*\), even when the rest of the outer passage turns many times. No angular lift of the inner passages is needed.

## Proof

Use the diagonal \(B=B_i(t),D=D(u)\) with \(u\in[s,1]\). The other vertices are
\[
 A=(B+D+J(B-D))/2,\qquad C=(B+D-J(B-D))/2
\]
where \(J\) is the positive quarter turn. Then
\[
 |A|^2+|C|^2=|B|^2+|D|^2,\qquad |C|^2-|A|^2=2\det(D,B).
\]
Use two independent reference parameters \(v,w\) for \(A,C\), with corresponding squared radii \(m,n\). The same argument allows two different references in the band, each of angular oscillation at least \(\Theta\). Choose each parameter interval from an angular minimum to a maximum, reversing if required and rescaling to \([0,1]\).

For a continuous lift \(d\) on the outer passage use the predicted arguments
\[
 d-\pi/4+\arg(1+iB/D),\qquad d+\pi/4+\arg(1-iB/D).
\]
Both principal corrections have absolute value below \(0.11\), since \(|B/D|\le h/\sqrt{2a-h^2-3e}<0.1\). Thus each target is in a fixed interval of length at most \(W+0.22\), uniformly in the whole disk. Its translates by \(2\pi\mathbb Z\) include one strictly inside the corresponding reference range because the excess length exceeds \(2\pi\). Fix these choices **once** for all the passages. Let \(L_A,L_C\) be the actual lifted reference arguments minus these shifted targets.

On the fixed box \(X=[s,1]\times[0,1]^2\) in coordinates \((u,v,w)\) set
\[
 R=(|B|^2+|D|^2-m-n,L_A,L_C),\qquad G=2\det(D,B)-(n-m).
\]
On \(R=0\), equality \(G=0\) would give both correct squared radii and arguments, an exact square of diagonal at least \(\sqrt{2a-h^2-3e}-h>0\). Thus \(G\ne0\) there. The angular faces always have strict outward signs. On the upper face \(u=1\) the first residual is at least \(e\). At \(t=0\) its lower face value is at most \(|P|^2-p+2e<0\). Hence at the common root the full Brouwer degree is \(+1\) by straight-line homotopy to the coordinate map centered in the box. At \(t=1\) the first residual is everywhere at least \(h^2-p-2e>0\), since the last-hit choice gives \(|D(u)|^2\ge2a-p\) throughout the retained passage.

At the common root split the degree into integers \(q_+,q_-\) on the two open subsets of the interior where \(G>0\) and \(G<0\), respectively. They sum to one by additivity and are independent of the chosen inner passage. Choose any sign of nonzero degree. Along **each** passage a zero of \(R\) with that sign of \(G\) must meet \(u=s\). Otherwise the entire set of zeros with that sign in \([0,1]\times X\) is compact, disjoint from the other zeros and avoids all spatial faces. Its degree is constant by excision and homotopy invariance. Explicitly, near any time slice isolate its selected zeros in an open set compactly contained in the box interior with closure disjoint from the other zeros. By compactness the same set isolates exactly the selected zeros for nearby times, with no boundary zeros. Empty slices persist locally by compactness as well. This contradicts zero degree at \(t=1\). This uses ordinary finite-dimensional Brouwer degree as in [Smets, *Brouwer Degree and Applications*](https://www.ljll.fr/~smets/ULM/Brouwer_Degree_and_applications.pdf).

At that face \(|B|^2=p+(m+n-2a)\), so \(t\in E_i\). A positive sign gives \(d_i>(n-m)/2\ge-e\), and a negative sign gives \(d_i<(n-m)/2\le e\). This proves the alternatives, including strict inequalities for the selected witnesses.

## Same-side cusps with radially ordered references

For one reference, same-side narrow rays can satisfy the common-root constraint. The [disconnected cusp of PR205, §2](2026-12-11-connector-continuation-audit.md) illustrates this limitation. Suppose now that two genuine references in the band each have angular oscillation at least \(\Theta\), and all squared radii on the upper one exceed all those on the lower one by at least \(g>0\). Assume
\[
 2\sqrt{2a+3e}\,|P|<g,
\]
which is automatic at the origin. Use the lower reference for \(A\) and the upper for \(C\). At the root \(G<0\) everywhere, so \(q_-=1\). Swapping the assignments gives \(q_+=1\). For each passage there are therefore witnesses to **both** inequalities on its window, possibly at different parameters. No intermediate-value inference within a disconnected window is intended.

In particular for two straight rays from zero of directions \(b_1,b_2\), each reaching \(h\), both witnesses imply
\[
 |\sin(b_i-\arg D_*)|\le\frac{e}{\sqrt{(2a-p)(p-2e)}}.
\]
The sine subtraction formula bounds \(|\sin(b_1-b_2)|\) by twice the right-hand side. A larger opening forces \(W\ge\Theta-3\pi\), independently of the direction of the outer point. For a single affine spiral \(\sqrt{x}\exp(ikx)\) filling the band, one may use the two subbands \([a-e,a-e/2]\) and \([a+e/2,a+e]\) with \(\Theta=|k|e/2\).

For example \(h^2=12e, p=6e, e\le a/1200\) gives an opening threshold \(\sqrt{e/(2a-6e)}\). The forced outer band then has center \(2a-6e\) and half-width \(9e\), suitable together with the original band for the [two-band recurrence, §3](2026-12-11-winding-turnaround-consolidation.md) when its width, winding budget and radial coverage hypotheses hold. This implication need not spend a number of angular turns logarithmic in the inverse gap between the original two references. It still needs genuine inner passages and the stated separation or projection tests. No such extraction from general hollow concentration is established.

## Thin hollow collars

The same alternatives apply without a deep inner disk. Use squared radii
\(0\le l\le |P|^2<p-2e<p+2e<H<a-3e/2\) and keep each inner
passage in \([l,H]\), ending at squared radius H. Take D across
\([2a-H-3e,2a-l+3e]\). The angular corrections are strictly within
\((-\pi/2,\pi/2)\) since \(2a-H-3e>H\). Hence the common angular
target interval has length at most \(W+\pi\), still allowing the same
strict lattice choice. The upper radial face is at least
\(l+(2a-l+3e)-2(a+e)=e\). The root and final estimates and the
last-hit window are unchanged. This proves the claim with positive
diagonal even for inner radii approaching the reference band.

For example set \(l=a-12e>0, |P|^2=l, p=a-8e, H=a-4e\).
The test uses only the two continuations up to H and an outer crossing
of \([a+e,a+15e]\). Opposite strict projections force winding on this
specific outer crossing. All points can lie outside the open disk of
squared radius l. The new band has half-width \(7e\) at separation
\(8e\), too wide to invoke the nearby-band recurrence directly.
This is a geometric restriction on the same curve, with no demonstrated
iteration for arbitrary hollow layers.

[CommonRoot.lean](../SquarePeg/CommonRoot.lean) verifies the face and
window arithmetic and derives the common alternative from the two
degree exit implications. The topological implications remain paper-level.
