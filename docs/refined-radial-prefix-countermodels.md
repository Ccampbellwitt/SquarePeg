# Refined radial-prefix parity obstruction at an exposed narrow right vertex

**Exact finite countermodels; not a square-free curve or global degree counterexample.** Independent retarget audit supplied these examples after [the narrow-right retarget](rectangle-narrow-right-retarget.md); Lead independently checked polygon incidences.

Coordinates scaled by 100: X=(-100,0), Z=(100,0), P=(0,100), predicted Q=(0,-100). Positive order X,Z,P. Let C be the directed opposite arc X→Z. At a bisector point Y on C with x=0, set u=wind(X→Y+YX;Z), v=wind(Y→Z+ZY;X). Horizontal crossing sign is +1 for left to right. The complete scalar fiber theorem gives total signed +1 for (u,v)=(0,0). At support P all roots have lambda=(100-y)/200>0. Inner prefix is y>-100, beyond y<-100. Set q_P=wind(C+ZX;Q). By a downward ray from Q, the unrefined beyond signed sum equals q_P; the chord ZX lies above this ray. Total unrefined mass is +1. Refinement by u=v=0 does not preserve this partial identity.

## Exact examples
Cyclic vertices, closing last to first:

A: (-100,0),(-100,50),(200,50),(200,-200),(-20,-200),(-20,-50),(100,0),(-90,0),(-140,-10),(-300,-300),(300,-300),(300,80),(0,100),(-110,65),(-110,0).

B: (-100,0),(-100,-200),(100,-200),(100,0),(300,-300),(300,80),(90,10),(50,-150),(-70,-150),(-70,20),(0,100),(-300,80),(-300,-300),(-110,10).

No nonadjacent edge intersections; no adjacent backtracks. Exact twice areas 270050,217900. P uniquely highest. CCW hull A=[(-300,-300),(300,-300),(300,80),(0,100),(-110,65)]; B replaces (-110,65) by (-300,80). All C vertices and Q strictly in hull. Both full Q winding zero, and initial true n_X=n_Z=n_P=0.

| Polygon | crossing y | sign | u | v | band |
|---|---:|---:|---:|---:|---|
| A | 50 | +1 | 0 | 0 | inner |
| A | -200 | -1 | -1 | 0 | beyond |
| A | -125/3 | +1 | -1 | 0 | inner |
| B | -200 | +1 | 0 | 0 | beyond |

A: q_P=-1, unrefined inner +2, beyond -1; refined inner +1, beyond 0. B: q_P=+1, refined inner 0, beyond +1. Both have odd q_P and exterior Q but opposite refined prefix parities. Signed q_P differs; thus this only refutes a pointwise identification with q_P parity and Q exterior status, not a potential dependence on the full signed integer or further data.

## Impose exact nonzero acute labels

Choose two nested small convex closed disk neighborhoods of conv(C∪{Q}), outer disk strictly inside H. An integer annular Dehn twist between their boundaries fixes C and Q pointwise and P outside. It preserves hull H (support interior, hull vertices fixed), positive simplicity, exterior Q, all root labels u,v and q_P. C remains in one support-free cell.

For a unit twist, an arc from inside to outside gains one turn about any inner observer (choose sign convention accordingly); an arc from outside to inside gains minus one. Lift the annular angular coordinate: crossings have net transverse count determined by the endpoints, independent of extra excursions. The observer lies strictly inside the inner disk; the incremental winding is around that disk. Chord closures remain fixed. Hence old n_X (Z→P loop about X) and n_Z (P→X loop about Z) change by opposite integers, n_P unchanged. Obtain n_X=a,n_Z=-a,n_P=0 for every prescribed nonzero a. The complete zero-prefix roots have exact matching retarget split labels by the supporting-halfplane winding identity in the retarget note. The twist can make arcs nonpolygonal; its topological argument is paper-level.

The entire opposite arc is used, not a truncated fiber. Thus unrefined radial half-degree at an individual support cannot establish refined parity. These examples may have squares elsewhere; they do not instantiate complete globally odd square-free carriers or disprove a genuine global coupling. Exact finite checks: tests/test_refined_radial_prefix.py. No Lean topology claimed.

## Stronger pair: identical signed q_P

The independent auditor subsequently found two seven-hit arcs with identical q_P=+1, not merely the same parity. Scale as above, set heights h=(-150,-75,-10,10,30,50,70). Starting X→(0,h[p0]), join each successive pair of axis hits by three rectangular arch segments via x=+w_i for even i and x=-w_i for odd i (i=0..5), then join last hit→Z.

- A': rank permutation p=(2,1,0,4,5,6,3), widths w=(50,50,200,50,50,200).
- B': p=(2,4,0,6,5,1,3), widths w=(200,300,300,50,250,200).

Each arc is simple (exact nonadjacent determinant checks); all points below y=100. The signs alternate +,-,+,-,+,-,+. Exact (u,v) sequence for A' is (0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0); B' has (0,0),(1,0),(1,-1),(2,-1),(2,-1),(1,-1),(1,0). Exactly rank 0 lies below Q; it has sign +1 in both. Thus q_P=+1, unrefined inner mass zero, refined inner mass zero for A' and +1 for B' (refined beyond +1 and zero, respectively). Lead checked both full tables independently; tests verify exact rational intersections and windings.

To complete either arc into a positively oriented Jordan polygon, thicken a sufficiently thin PL collar on its left side, with C as one boundary arc and a return arc close to C, avoiding Q. Such a collar exists by simplicity of the finite PL arc. From points of the *return arc* attach successively thin exterior polygonal fingers whose tips include (±M,90),(±M,-M), for large M, and finally P=(0,100). Each intermediate disk is compactly below y=100; its exterior in that open halfplane is path connected, and removing the single Q preserves path connectedness. For a target not already in the disk, choose a simple exterior PL path from a return edge to it avoiding Q and C, and take a sufficiently thin closed ribbon with a pointed tip, attached along a short return-edge interval. This enlarges the disk without making a hole or including Q; the fixed C remains a boundary arc. Add P last with unique highest tip (the path approaches P from below). The resulting oriented Jordan curves contain C∪{Q} strictly inside their hulls, keep Q exterior, and have P uniquely exposed. As P support, n_P=0 and the positive triangle winding sum gives n_X=-n_Z, so the preceding annular twist sets both to the identical prescribed nonzero labels. The same complete bisector table persists. This refutes dependence of refined prefix parity on even the full signed q_P plus Q exterior status and true acute windings, while still not testing full global degree or square exclusion.

## Signed exact prefix need not be binary

An auditor's small-pattern experiments suggested the signed refined prefix was always 0 or 1. This is false. An explicit 21-hit arc uses heights h_i=-265+10i, rank sequence (6,14,19,1,11,9,3,17,16,4,8,12,0,20,13,7,5,15,18,2,10), alternating right/left rectangular arches of width 20(|i-j|+1) for rank endpoints i,j, and short horizontal endpoint segments from X'=(-5,h_6) to the axis and from the axis to Z'=(5,h_10). Right arches nested about rank 10; left arches form disjoint nested blocks [0,12] about 6 and [13,20] about 16.5. Exact determinant checks give no nonadjacent intersections. The chronological (u,v) labels are (0,0),(1,0),(1,0),(0,0),(0,1),(-1,1),(-1,0),(0,0),(0,0),(-1,0),(-1,1),(0,1),(0,0),(1,0),(1,0),(0,0),(0,-1),(1,-1),(1,-1),(0,-1),(0,0). Signs alternate +,-,...,+. Refined rank/sign sequence: 6+,1-,17-,16+,0+,7-,10+. Q=(0,-100) cuts between ranks 16 and 17. Unrefined inner mass 0; refined inner signed mass -1, beyond 2, total +1.

Move X' and Z' to X=(-100,0) and Z=(100,0) by separate orientation-preserving PL homeomorphisms supported in the open left/right halfplanes below y=100. Moving one interior point along a compact interior polygonal path in successive small disks gives such a map. Axis fixed pointwise; labels preserved because each transformed chord closure is homotopic to its new straight chord inside its own closed halfplane, avoiding the opposite observer. Root signs and labels persist; ZX now above Q, downward-ray rule gives q_P=+1. Complete to a positive polygon with P uniquely exposed, Q exterior, C and Q inside H using the collar/fingers construction, then annular twist to any prescribed nonzero acute labels. Reflect rank heights and reassign the cut before rank 4, all still below support; zero-label membership and horizontal signs persist, new inner prefix is the old complement of mass 2. Complete as before. Thus signed refined prefix is not binary. Exact finite checks independently verified by Lead; no arbitrary-integer theorem or global square-free example.
