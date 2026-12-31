# Zero-sum marker charges and the midpoint subdivision obstruction

**Conditional paper-level consequences.** Use the midpoint-free broken-chord count, actual marker-pair metric recut and marked gap-color theorem. Every retained selection is the SAME globally clopen actual root class.

For positive original order and the opposite-arc open diagonal marker M, denote the complementary YM-loop windings at X,Z by a,b, the split Y windings by p,r and the split M (leg-loop) windings by alpha,beta. Both subtriangles remain nondegenerate even at the midpoint. With N=n_Y and ell the broken complementary loop winding, a+p+alpha=0, b+r+beta=0, p+r=N, alpha+beta=ell. Refine to s=a+b=0, fixed a=-b nonzero. All these labels are clopen without midpoint clearance. X,Z are protected.

If an original true-pair degree is odd then Y cannot be protected, so p=r=N=0, alpha=-a, beta=a. M is protected. Colors give d_X=d_Z=d_YM and d_Y=0. If d_YM is odd, Y and M cannot both be protected. A support hit at Y gives the preceding mode. A support hit at M forces alpha=beta=ell=N=0, p=-a,r=a, so all original X,Y,Z are protected, all three true-pair degrees vanish, and only marker-pair charge is odd. A support M must be in lambda>1/2 in this mode, since on the smaller half M is in the convex triangle with strictly interior wide vertices.

More generally, any open diagonal marker M at a support of H=conv Gamma forces W outside H: a supporting functional e obeys e(Y)<=e(M). Equality in this inequality would imply e(W)=e(M) from M=(1-lambda)Y+lambda W, then e(X)=e(Z)=e(M) from X+Z=Y+W; noncollinearity excludes this. Therefore e(W)>e(M), all original q_i vanish (loops in convex H contract away from W), and prediction is exterior. Thus q!=0 makes M protected even for an exterior prediction. On s=0 with N!=0, ell=-N also nonzero, hence Y,M both protected and d_YM even.

Under the strong q-refined no-wide auxiliary diagonal hypothesis, each complete threshold pair j=2a,k=1+2a has even total d_YM; it fixes positive-order opposite-arc marker placement and s=0. Split into finitely many actual full-label refinements on a compact row. By the dichotomy the mod-two masses in the Y-narrow and M-narrow modes agree. Odd NET original true-pair charge of the complete nonzero-a class forces a marker-only charge in the second mode, necessarily exterior q=0, N=0, three protected true vertices. Odd degree of ONE refinement does not suffice, as other refinements can cancel first.

Under the sole narrow right-hot pattern, the entire globally complete s=0 marker space has original true-pair parities (1,0,1) by the broken-chord fiber formula: narrow E contributes its odd s=0 fiber; narrow I right-hot contributes zero; other fixed original labels are even by the pattern hypothesis. Complete s=0 marker-pair degree even gives alternating four colors and all four odd break sectors already in this midpoint-free subset. Nonzero-a classes can cancel in the two modes; a=b=0 remains open.

## Uniform finite binary midpoint refinement

A nondegenerate right-isosceles triangle whose hypotenuse midpoint belongs to Gamma splits along the right-vertex-midpoint segment into two smaller right-isosceles triangles of side s/sqrt(2), each with actual boundary vertices. If every binary descendant also has its hypotenuse midpoint on Gamma, all triangular mesh vertices at every depth lie on Gamma. Mesh diameter is at most sqrt(2)*s*2^(-m/2) at depth m. Closedness would force the entire initial triangle into Gamma, contradicting a Jordan curve's empty interior.

For a fixed Gamma and a fixed s0>0 there is even a uniform finite maximum complete binary subdivision depth over all actual triangles of side >=s0. Their parameter space is compact and nondegenerate; max distance from the closed triangle to Gamma is continuous by Hausdorff continuity and strictly positive by empty interior, hence has positive minimum. Choose mesh diameter below that minimum using s<=diam Gamma. Some proposed dyadic midpoint must miss Gamma at or before that depth. No universal depth independent of Gamma or s0 follows.

Missing implication: preserve odd degree with the original sign/winding class through a child or joint binary refinement. The parent normal contact test can cross zero while a midpoint normal test merely touches zero; inclusion of root sets is insufficient. First missing midpoint need not belong to the original label. No fourth square corner is forced here.

Lead paper integration; scalar support, affine and integer lemmas in BrokenChord.lean separately pending CI.
