# Quantitative two-ray obstruction at collapsing square scales

## Claim (paper proof, supporting Lean declarations submitted)

Let P0,P1,P2,P3 form a square of side s>0. Suppose two rays have common apex O with |O-P0|<=Ms, M>=0. If every corner lies at Euclidean distance at most eps*s from their union and eps<=1/[32(M+2)], a contradiction follows. The estimate is uniform in the directions, including coincident or opposite rays.

Translate, rotate or reflect, and scale so the corners are (0,0),(1,0),(1,1),(0,1). Write the apex as (x,y). Each true corner vector relative to the apex has coordinate magnitudes <=M+1. Choose a nearest point on one of the two closed rays for each corner; the coordinate errors are <=eps, and the ray vectors have coordinate magnitudes <=M+2, since eps<=1. Color each corner by its assigned ray.

For any same-color pair, the two ray vectors have determinant zero and nonnegative dot product (both are nonnegative multiples of the same direction). If each input coordinate has error at most eps and the relevant original and approximating coordinates are bounded by B=M+2, the error in each product is at most 2B eps, by ab-cd=a(b-d)+(a-c)d. Thus each determinant and dot product changes by at most 4B eps<=1/8.

The six true determinants, with indices increasing, are:
01: y; 02: y-x; 03: -x; 12: 1-x; 13: 1-x-y; 23: 1-y.

If three corners share a color, the signed sum of their three determinants is +/-1 (twice the triangle area), contradicting the bound 3/8. Otherwise both colors have exactly two corners. For the adjacent-pair partitions (01,23) or (03,12), the two determinants force a contradiction since y+(1-y)=1 or x+(1-x)=1. For the opposite partition (02,13), the inequalities |y-x|<=1/8 and |1-x-y|<=1/8 imply |x-1/2|,|y-1/2|<=1/8. But the dot product of vectors 0 and 2 is (x-1/2)^2+(y-1/2)^2-1/2<=-15/32<-1/8, contradicting the same-ray dot bound.

The Lean declarations in TwoRays.lean encode the finite coloring obstruction, product error, determinant/dot error and exact same-ray pair properties separately. Full metric normalization and application to the actual curve family are not formalized by this PR.

## Consequences for accumulation

Let s_n be the side of a putative collapsing square on approximants, let h_n be the distance from its first corner to the apex of a candidate two-ray model, and let E_n be an upper bound for the corner-to-model distances. The theorem forces
  E_n(h_n+2s_n) > s_n^2/32.
In particular if h_n/s_n stays bounded and E_n/s_n tends to zero, collapse of this type is impossible. If E_n/s_n tends to zero for a sequence of squares, h_n/s_n must diverge.

The latter alternative is real even for exact square geometry: take the two rays from (0,-H) through (0,0) and (1,0), H>0, and the unit square above that base. Three corners lie exactly on the rays, and the fourth lies within 1/sqrt(H^2+1) of the second ray (its orthogonal projection is on that ray). Apex distance H diverges. Hence a uniform two-ray exclusion cannot hold without accounting for relative apex scale.

This is a geometric obstruction, not a proof that all Jordan curves admit such local models. Even an apex escaping at square scale does not itself imply the curve has two nearby parallel branches; additional control of the curve and model is required. No claim is made that the accumulated small-scale index vanishes. The next task is to handle the escaping-apex regime, or find a more general geometric decomposition of arbitrary singular accumulations.

