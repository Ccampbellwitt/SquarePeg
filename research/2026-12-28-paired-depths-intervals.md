# Fixed shifts, equal diagonals and the remaining contact

**Lean checkpoint, December 28.** The local implications use the hypotheses and notation in the [paired-depth guide](../docs/paired-depths.md). In particular the outer field has a `CornerLift` on a chart of size $L$, the profiles are continuous and satisfy `InCone`, and their primitives have the stated derivatives. Take $T>0$ with $12T\le L$. All conclusions below are conditional on these inputs. The unrestricted conjecture remains open.

## What the new alternatives say

[The fixed-shift theorem](../SquarePeg/PairedDepthsForcedPassage.lean) gives an exact reference placement $(s,t,h)$ with $W=0$. At the same signed shift $D=t-s$, a whole interval of inner marks produces placements with $q=0$, outer depths below $6T$ and one strict sign of $p$. The image contains both endpoint directions $A=0$ and $B=0$. By [continuity](../SquarePeg/PairedDepthsShiftPassage.lean) it meets any continuous request for $A/p$ on that image, even one depending on the retreat. The reference placement can lie outside this image. The interval does not preserve zero action.

[The equal-diagonal theorem](../SquarePeg/PairedDepthsBalancedFamily.lean) gives one of the following.

1. There is a placement with $q=0$, $p>0$ and equal diagonal lengths. The chosen diagonal vectors have negative dot product and distinct midpoints.
2. At one **nonzero** shift, a compact connected equal-diagonal family meets $p=0$ and $q=0$ separately. The family stays in $p\le0$ and avoids simultaneous zeros. It has a point with $p<0$ and $|p|=|q|$. For $q=-p$ that point gives a nonsquare rectangle. For $q=p$ the diagonals are perpendicular but their midpoints differ.

The alternatives need not be exclusive. In both results all four graph marks have positive depth. The second theorem does not assert that the equal-diagonal witness belongs to the share interval in the first.

## How the interval is forced

Write $k(y)=f(s-y)+g(t-y)$, $M(y)=y-k(y)$ and $R(u)=u+k(u)$. The inner equation puts the outer marks at $s-M(y),t-M(y)$. On that line $P(y)=R(M(y))-y=A(y)+B(y)$ is precisely the outer gap. At a stationary point $P=0$, the lifted field excludes $A=B=0$.

[Prior roots](../SquarePeg/PairedDepthsPrior.lean) retain every stationary point reached from an exact retreat while $P$ stays nonnegative. The joint set over the exact contacts is compact. This avoids choosing a continuous first root. The [signed share comparison](../SquarePeg/PairedDepthsSignedShares.lean) forces a mismatch at an endpoint share or opposite stationary signs over common outer marks. A mismatch gives a positive passage. If no positive passage exists, the stationary signs extend to a [continuous label](../SquarePeg/PairedDepthsRootLabel.lean) nonzero on the whole nonnegative locus. A change of label forces a negative excursion strictly between two retreats. Its stationary endpoints have opposite first changes. An earlier point supplies the third stationary placement in [the fixed-shift alternative](../SquarePeg/PairedDepthsShiftArc.lean).

For the [action surface](../SquarePeg/PairedDepthsShiftAction.lean) in coordinates $(y,u)$ the partial derivatives are $u-M(y)$ and $y-R(u)$. On a negative excursion the product of the endpoint action increment and the increment of $M$ is strictly positive. On a positive excursion it is strictly negative. [The rectangle comparison](../SquarePeg/PairedDepthsExcursion.lean) locates a maximum on the lower edge and uses an intermediate level to keep the last inequality strict. This avoids differentiating the graph of a continuous profile. The [return to the outer equation](../SquarePeg/PairedDepthsDualArc.lean) recovers the same endpoints. The intervening placements can differ.

## From two retreats to a connected family

Use $m$ for the mean vertical span and $d$ for the rise between the transverse side centers. [The test](../SquarePeg/PairedDepthsDiagonalTest.lean) $\Psi=md-hD$ equals minus one quarter of the difference of the squared diagonal lengths. At a stationary point it equals $hA$. At an exact contact $|D|<h$, so the zero and unit shares give opposite signs. If there is no exact zero of this test, [the share formula](../SquarePeg/PairedDepthsDiagonalShare.lean) orders two retreats at the same outer marks. The sign of the test at the shorter retreat agrees with the sign of $D$.

Between them, either the moving inner equation has a positive-gap test zero or the test supplies a nonvanishing label wherever $P\ge0$. In the latter case fill the strip $u=\tau M(y)$ for $0\le\tau\le1$. The [strip crossing](../SquarePeg/PairedDepthsTransverseStrip.lean) blends a separating test with the label and applies a scalar continuum theorem. Trimming the resulting set to $p\le0$ gives [a connected family](../SquarePeg/PairedDepthsTransverseFamily.lean) meeting both gap equations. Each separating test may give a different family. The [balance calculation](../SquarePeg/PairedDepthsDiagonalTestBalance.lean) distinguishes midpoint coincidence from orthogonality.

## Localization components

[The global inputs](../SquarePeg/PairedDepthsRays.lean) include a positive winding assumption, a signed boundary function, a square-free hypothesis and an essential half-gap test. A [corrected strip](../SquarePeg/PairedDepthsCorrectedStrip.lean) exists for a continuous real correction off the diagonal. Corrected hits alone need not be physical contacts. [Direction selection](../SquarePeg/PairedDepthsSlit.lean) also requires finite coverage and avoidance of the selected tips. At a supporting ray the graph description yields a [signed patch](../SquarePeg/PairedDepthsPatch.lean). At index zero the [axis comparison](../SquarePeg/PairedDepthsTipAxis.lean) produces a real argument for the rotated residual in the same quadrant on both axes. The argument accounts for the auxiliary lower graph at branch cuts.

A global construction that uses these components to force index one remains unfinished. The local fourth contact also remains open. A connected family reaching the two equations separately cannot give a common zero just by applying continuity twice.

## Review record

The lead integrated the proofs. Degree and Turn developed the corrected strip and local branch comparison. Scale, Cusp, Gauss and Ramanujan covered the graph signs, cap coverage, supporting projections and locality. Scale and Gauss contributed the action comparison. Euclid proposed the return interval and equal-diagonal crossing. Connector independently checked the crossing and supplied the scalar proof used in Lean. Erdős reviewed the excursion argument and challenged the inference from all shares to a connected zero-action interval. The final independent review of the combined snapshot was interrupted. No claim of independent review of every declaration is made.

The next objective is to force both midpoint coincidence and orthogonality at one positive size, or rule out the surviving alternatives using variation of the signed shift. See the [roadmap](../docs/proof-roadmap.md) and the [Lean audit](../scripts/lean/PairedDepthsChecks.lean).
