# Two simultaneous boundary contacts under a common dilation

## Result

Let Γ be a Jordan curve, O any point of its open interior, and r its distance to Γ. Suppose Γ has no inscribed square. There must be four boundary points on successive rays at angles t, t+45°, t+90°, t+135° about O. Write their distances as b, f, d, a in that order. They satisfy

    d = k(√2 a + b),       f = k(a + √2 b).

One such quadruple exists with 0 < k < 1 and another with k > 1. The angle t and the outer two contacts can change between the two. In fact the outer contacts of both quadruples can be chosen from one compact connected family of ordered chords at the prescribed 225° turn. No claim is made that the quadruples themselves belong to one connected family.

For k > 1 both d and f exceed (1+√2)r. In addition

    √2 f − d = k b > 0,       √2 d − f = k a > 0.

Thus the two distant radii must have ratio strictly between 1/√2 and √2. If no such pair occurs at even one interior point, the curve inscribes a square. The full test also requires both transformed distances to match the two outer contacts with the very same k.

## Proof

Use the winding inputs in ChordFamilies.md and the same angular family C from angular_carrier. Write U,V for the ordered boundary points and Y = U+i(V−U), Q = V+i(V−U). On C the turn from U to V about O is 225° modulo 360°. If U−O = a e, with |e| = 1, and V−O = b λ e with λ = exp(5πi/4), then

    Y−O = (√2 a + b)iλ e,     Q−O = (a + √2 b)(−i)e.

The direction of the pair of signed distances at Y,Q has no continuous real argument on C. Deform the predictions to Yₖ = O + k(Y−O), Qₖ = O + k(Q−O). At k = 0 both lie at the interior point O. For an expansion take R = max{|X−O| : X ∈ Γ}, and s = 1 + R/r. Then |Yₛ−O| ≥ sr > R, because |Y−O| ≥ r. At either terminal scale 0 or s the first residual is nowhere zero. Hence the terminal direction misses the upward vertical direction and admits a continuous real argument.

On either path of scales from 1 to a terminal scale, the two residuals must vanish together somewhere. Otherwise the directions would give a homotopy from a map without a continuous argument to one with such an argument. Neither endpoint of this homotopy allows a simultaneous zero. Thus a common zero occurs strictly inside each interval. The resulting points V,Qₖ,Yₖ,U lie on four distinct rays with the asserted radii. The argument allows arbitrarily many radial intersections and does not select a continuous first hit.

A useful symmetry exchanges the two sides. The predicted vertices from the new ordered pair Qₖ,Yₖ are O + k(V−O) and O + k(U−O). Applying the inverse dilation restores V,U. This does not join the two solutions at k = 1. In particular the new directed base subtends 45° at O, whereas the original one subtends 225°.

## An example separating the tests at a fixed center

Around O take the radial graph with radius 1 except on the two angular intervals [−10°,10°] and [43°,47°]. In the first interval take radius 5 on [−5°,5°] and interpolate linearly down to 1 at both ends. In the second take a triangular peak of height 3 at 45°, also linear on each side.

The rays at −45°, 0°, 45°, 90° have radii 1, 5, 3, 1. They satisfy the earlier four-ray inequalities. Yet the only possible distant pairs at separation 45° use a direction within 2° of 0° and one within 2° of 45°. The first radius is 5 and the second is at most 3, so their ratio exceeds √2. The common-dilation criterion therefore certifies a square at this center. Indeed the four unit-radius points at angles 22.5° + 90°j, j = 0,1,2,3, form one. This example distinguishes the tests at O only.

## Lean scope

SquarePeg/ArcReturnScaling.lean imports Rays. The two winding results remain explicit inputs. PhaseSet.deform_hits handles arbitrary joint deformations for which the first prediction ends off the boundary. PhaseSet.scale_hits gives a simultaneous boundary hit at a scale strictly between the initial and terminal factors. The theorems scaled_carrier and common_scales prove the two asserted branches, scaled_swap checks the inverse formula, and common_ratio proves the two strict inequalities. The ray ordering, distinctness of the four boundary points by their directions, and the illustrative example are paper deductions.
