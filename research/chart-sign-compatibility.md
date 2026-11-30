# Chart compatibility of contact signs (conditional local theorem)

Assume two disjoint graph arcs f>g with e-Lipschitz extensions and e<1/3. All contact points and auxiliary projections must lie in the intended chart or in compatible extensions. These are local hypotheses, not a theorem that arbitrary singular regions admit such charts.

## Rotation
The upper first contact triple P,Q,S satisfies S=P+J(Q-P) for the clockwise quarter-turn J. This relation commutes with every orientation-preserving Euclidean rotation. At the same physical anchor P, if the original triple remains in the second chart with positive forward horizontal displacement, it is the unique first contact there by contraction. The predicted fourth corner R*=Q+J(Q-P) is therefore independent of the chart.

In the old chart let the signed vertical residual D be the height of R* above the lower graph at its horizontal coordinate. Under a rotated frame, let the vertical displacement (0,D) have components (sD,cD), c=cos(theta), s=sin(theta) in the chosen convention. If the lower graph in the new chart is G and x is the new horizontal coordinate of the old graph foot, then the new defect is E=cD+G(x)-G(x+sD). Consequently |E-cD|<=e'|s||D|. If c>e'|s|, the sign is preserved, including the zero case. For two sufficiently flat co-directed charts, the required inequality follows from a common nonzero chord making an angle at most arctan(e) and arctan(e') with their respective forward axes, provided these angle bounds give c>e'|s|. Chart overlap and the admissibility of the same contact triple must be established separately.

## Exchange of upper and lower anchors
Write a for the original upper anchor, l for its exact first width, q=f(a+l)-f(a), b=a+q for the matched lower anchor, so f(a)-g(b)=l. Let D=q-[g(b+l)-g(b)] be the original second defect. Starting at the lower anchor b and moving in the same horizontal direction, use the counterclockwise quarter-turn. Its width k solves k=f(b-[g(b+k)-g(b)])-g(b). This operator contracts with constant e². At k=l its residual is f(a+D)-f(a). Hence (1-e²)|k-l|<=e|D|.

Set r=g(b+k)-g(b). The lower-anchored defect, measured as the upper graph height minus the predicted upper corner height, is E=f(b+k-r)-f(b-r)-r. The upper-contact and lower-contact conventions have thus been chosen to agree in the horizontal straight-strip example. By the Lipschitz bound, |r-[g(b+l)-g(b)]|<=e|k-l|, |q-r|<=|D|+e|k-l|, and |b+k-r-(a+l)|<=|D|+(1+e)|k-l|. Combining both endpoint errors gives
|E-D|<=2e|D|+(2e+2e²)|k-l|.
Combining the width estimate yields
(1-e)|E-D|<=2e|D|.
For e<1/3, 2e/(1-e)<1, so E and D have exactly the same sign, including simultaneous vanishing.

This is a matched-anchor law, not a claim that arbitrary independent cuts have the same sign. At a zero the two contact constructions give the identical square. Away from a zero the anchors are matched by the original exact first triple; the second construction can use a different width.

## What this buys and what remains
Within a system of compatible flat charts, same-direction admissible rotations preserve sign and exchanging branches with the prescribed sign convention preserves sign. The previously studied horizontal reflection reverses sign with a matched endpoint. These laws constrain transition bits of a finite chain. They do not show that an arbitrary singular accumulation admits such charts, that the matching maps close into cycles, that the total transition parity is even, or that odd index cannot escape through the deleted diagonal. In particular, orientability of the parameter circle alone does not imply orientability of a chosen contact-label system. The geometric coverage, overlap and accumulation-tail arguments are still missing.

The Lean additions formalize the scalar rotation estimate, contraction of the lower contact, width and defect error bounds, and the numerical sign conclusion. Full Euclidean chart construction and global topology are not Lean-certified by this submission.
