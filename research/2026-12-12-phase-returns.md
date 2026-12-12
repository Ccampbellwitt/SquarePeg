# C4 · Two-sided returns forced on each external continuation

This paper-level argument extends the [outward cascade](2026-12-12-outward-cascade.md).
It concerns an exact affine arm on the original curve. The external
continuation may enter the hollow core, backtrack or pass through the
center later. Only a short radial range around the arm is used.

## Statement

Use the normalization
\[
 u=|z|^2-1,\qquad P=ku-\arg z,\qquad
 J=\lfloor\log(1/h)\rfloor,\qquad w=.04Jh .
\]
Assume \(0<h\le .01\), \(kh\ge10^7\). A genuine arm runs from 0
to \(h\) in the coordinate \(u\), with \(P=0\). Follow a genuine
continuation from its outer endpoint until its first hit of either
\(-w\) or \(h+w\), continuing the lift. This first hit exists for
an external continuation reaching a point of radius 2.

Start the first **high** episode at the last hit of \(.51h\) on
the original arm, including the remaining exact arm in that episode. Switch to **low** at
the first subsequent hit of \(.49h\), then back to high at the first
hit of \(.51h\), and repeat. There are finitely many switches by
uniform continuity. Put
\[
 m=\left\lfloor\log_{16^{3}}(kh/10^7)\right\rfloor .
\]
On a square-free curve, if fewer than \(m\) switches occur, the whole
path through that first exit satisfies \(|P|<4^J h^2\).

In physical coordinates with squared radius \(R^2(1+u)\) on one fixed
hypothetical square-free Jordan curve \(\Gamma\), this implies
\(kh=O_\Gamma((1+\log(1/R))^2)\) as \(R\to0\), uniformly in \(h\).
Thus along a sequence with \(kh/(1+\log(1/R))^2\to\infty\), at
least \(m\) switches are necessary for all sufficiently small \(R\).
They give at least \(m\) proper traversals of the same interval
\([.49h,.51h]\) with disjoint parameter interiors, by taking last departure
before each arrival. This applies separately to both arms of the
[shared-tip example](https://github.com/Ccampbellwitt/SquarePeg/blob/257751772c9847dacc6f3db96ceac8660f07be84/research/2026-12-12-connected-return.md)
with their respective slopes. It supplies no upper bound on these
returns and does not extract exact arms from general paired winding.

## A box for measuring phase change

Let \(10h/k\le D\le10^{-6}h^2\). Rotate each anchor to \(A=r>0\)
and retain its original phase \(\phi\). Write
\[
 B=r+v,\quad D'=r+iv,\quad C=r+(1+i)v,\quad v=\sigma(X-iY).
\]
Here \(\sigma=-1\) on high episodes and \(+1\) on low episodes.
Choose independent positive squared-radius changes \(a,b\) in boxes
of half-width \(D/h\) about the two centers
\[
 .235h+32D/h,\qquad .235h-32D/h.
\]
Swap centers for negative terminal phase. Set
\(a=2rX+\sigma(X^2+Y^2)\), \(b=2rY+\sigma(X^2+Y^2)\).
These equations give continuous solutions by contraction on
\([0,.14h]^2\): subtract the signed quadratic term from each input
and divide by \(2r\). The map preserves the box since
\(.234h<a,b<.236h\), and its sup-norm Lipschitz constant is at most
\(.29h\). The three targets in the radial coordinate are
\(u+\sigma a,u+\sigma b,u+\sigma(a+b)\).

Write \(\beta,\delta,\gamma\) for the small arguments of \(B,D',C\)
and \(\Psi=\beta+\delta-\gamma\). Directly,
\[
 \Im(BD'\overline C)=(X-Y)(r(X+Y)+\sigma(X^2+Y^2))
                       =(a^2-b^2)/(4r).
\]
Since \(.99\le r\le1.01\), \(|v|<.002\) and \(BD'=rC+iv^2\),
the real part is in \((.95,1.05)\) and each argument has magnitude
below \(.01\). In either direction \(|a-b|\) is between \(62D/h\)
and \(66D/h\), and \(a+b\) differs from \(.47h\) by at most
\(2D/h\). Hence the absolute imaginary part lies between \(7D\)
and \(8D\). The arctangent bound gives \(6D<|\Psi|<9D\)
with the terminal sign.

Use three independent reference parameters to match target radii,
with phases \(p_B,p_{D'},p_C\). When the targets are strictly
between the reference endpoints, these equations have strict opposite
face signs. For the two change variables use
\[
 \phi+\sigma ka-\beta-p_B-2\pi l,\qquad
 \phi+\sigma kb-\delta-p_{D'}-2\pi n .
\]
Round the signed central values of \(ka,kb\) to the nearest lattice
points. The face margin \(kD/h\ge10\) beats rounding by \(\pi\)
and the remaining terms whenever anchor and reference phases
have magnitude below \(.1\).

The last equation is
\[
 \Psi-\phi+q_B+q_{D'}-q_C=0,
\]
where each \(q\) is its reference phase clipped to a continuous
symmetric bound depending on the anchor parameter. Choose the bounds
below so clipping leaves matched phases intact and \(|q|\le D\)
on both anchor end faces. If \(|\phi|\le D\) initially and
\(|\phi|\ge16D\) finally, the initial error is at most \(4D\)
and the terminal opposing terms at most \(12D\). The signs are
strict and opposite. Poincaré–Miranda gives all six zeros, hence the
four genuine contacts by adding the phase equations and using radial
balance. The side is positive since \(a>0\).

## Simultaneous stopping and control on the central band

Suppose fewer than \(m\) switches occur. On the path up to the stated
exit, stop earlier if necessary at the first equality
\[
 |P|=W(u),\qquad
 W(u)=h^2\,4^{\operatorname{dist}(u,[0,h])/(.04h)} .
\]
Include that point. All phases on this stopped prefix have magnitude
at most \(4^Jh^2\le h^{2-\log 4}<.07\).
Also \(w\le .04h\log(1/h)<.002\), giving the radius bounds used above.
Count a switch exactly at the stopping time in the episode just ending.

For every high test take as reference the prefix from the original
arm start through a point of **maximum** \(u\) on the whole stopped
prefix. High anchors lie at \(u\ge .49h\), and the decrements lie
between \(.234h\) and \(.471h\), including the sum. Thus all targets
are strictly inside the reference range. For every low test take the
path from the original outer endpoint to a point of minimum \(u\)
on the stopped continuation if this minimum is negative, and the
exact arm otherwise. Since low anchors lie at \(u\le .51h\), all
targets are strictly inside the corresponding range by the changes
between \(.234h\) and \(.471h\). The reference may revisit levels
and may contain points later than the tested anchor. To avoid using
future episodes in the induction below, **for each episode restrict
the stopped prefix to the end of that episode** before choosing its
extrema and references. This still covers the entire episode.

Number episodes from zero. At the start of episode \(n\) put
\(D_0^*=16^{3n}10h/k\). Inductively assume that the initial phase
and all earlier phases at \(0\le u\le h\) have magnitude at most
\(D_0^*\), true at the first start. For steps \(i=0,1,2\)
put \(D=16^iD_0^*\). These values and even the final \(16D\) are
at most \(10^{-6}h^2\) by \(n<m\). We prove that the current episode
has phase magnitude at most \(16D\) on the following central portions:

* On high episodes put \(v=u\), and on low episodes put \(v=h-u\)
  (this temporary radial variable is unrelated to the square edge).
  Both start at \(v=.51h\) and stay at \(v\ge .49h\). In either
  orientation every target decreases this coordinate by strictly
  between \(.234h\) and \(.471h\).
* At step \(i\) cover the portion
  \(.49h\le v\le\min(1,.49+.20(i+1))h\). Use anchors from the
  episode start to a proposed violation there. Initial targets are
  strictly between 0 and \(.49h\). Terminal targets lie strictly
  between 0 and \((.49+.20i)h\). Hence at step zero only the exact
  arm or earlier episodes can contribute at either face. At later
  steps any matching target in the current episode satisfies the
  preceding bound \(D\), independently of temporal order. The
  third step covers the whole central portion.

In both cases the inequalities hold in neighborhoods of the anchor
endpoints by their strict margins, uniformly in the box variables.
Thus every matched reference phase there has magnitude at most \(D\).
Use clipping bound \(D\) on the two end faces, raising it continuously
to \(.1\) within those neighborhoods and keeping it there elsewhere.
The box excludes each violation. This proves the induction since
a switch lies in the central band and \(16^{3}D_0^*\) is the next
starting allowance. In particular **all** central phases on the
stopped prefix have magnitude at most \(10^{-6}h^2\).

## Excluding an early stop

An equality with \(W\) could now occur only outside the central band.
Apply the box to the final episode through that equality, using
\(D=10^{-6}h^2\). At its start both the anchor and all target
levels are central, with targets strictly interior, so the initial
sign persists. At the terminal face put \(W_*=W(u_{\rm end})\).
For a high exit the decrements move each target toward the central
band by more than \(.04h\), without going below 0. For a low exit
the increments do the same without going above \(h\).
Every target still outside the band therefore has phase magnitude
at most \(W_*/4\) by the stopping rule, and the central ones have
the stronger fine bound. This holds in a neighborhood of the terminal
face by the strict margin on the changes. Use terminal clipping bound
\(W_*/4\), interpolating as before. The terminal opposing terms are
at most \(3W_*/4+9D<W_*\). The same six equations force a square,
excluding equality even at the radial exit itself.

## Cost on the fixed curve

Put \(L=1+\log(1/R)\). In the outward case take the interval of
\(u\)-levels \([h,h+w]\), and in the inward case \([-w,0]\).
The path crosses this interval in either case. Take its quarter
and three-quarter levels as band centers in the physical squared
radius coordinate, giving \(b<a\) with \(g=a-b=R^2w/2\).
Use the [nearby-band argument](2026-12-11-phase-rank-global-winding.md)
as in the outward cascade, with \(T=O_\Gamma(L)\) the least power of
two at least \(16(M+1)\), where
\(S=\operatorname{diam}(\Gamma)^2/16\) and
\(M=\lceil\log_{4/3}(2S/R^2)\rceil\).
Both half-widths are \(g/(6300T)\).
Confined crossings exist by last departure before first arrival
in either direction. Each has angular range at least
\(kw/(6300T)-.14\). All outward target bands are covered by
continuity from the lower starting band to a point at squared
distance at least \(4S\). As in the cascade, the preliminary step
count is \(O(1+J)\), the remaining count at most \(M\), the loss
per step at most \(4\pi\), and the final angular range uniformly
bounded by the fixed curve at squared radii above \(S/2\). Thus
\(kw=O_\Gamma(L(J+L))\). Since \(w=.04Jh\) and \(J\ge4\),
we obtain \(kh=O_\Gamma(L^2)\) as claimed. The possibility of the
required number of returns remains open, as does C4.
