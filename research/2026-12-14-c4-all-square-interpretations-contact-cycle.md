# C4-G: All three square interpretations of a shortened chord — exact contact-cycle alternative

2026-12-14. PAPER LEVEL. Directly addresses third-contact inheritance after opposite-exterior-boundary-charge.md and essential-subedge-contact-pasting.md. The aim is to avoid losing a valid smaller exact triple merely because the returned chord is a square SIDE rather than a diagonal. Gives a precise overlap-cycle obstruction or a uniform six-candidate gap. Neither alternative is yet excluded. C4/ROOT OPEN.

## 1. Setup with the original exact-triple size bound (no new extremal scale)

Let K be a compact actual original three-contact family on the fixed hypothetical square-free Jordan curve, original diagonal bound M>0, exterior missing vertex Q, genuine endpoint V adjacent to Q, original collapse set Z, and missing-edge phase F=alpha_e(Q)/alpha(V). Assume the relative phase obstruction (no real lift zero on Z), or the stronger absolute obstruction on the full proper exterior boundary proved in opposite-exterior-boundary-charge.md.

By compactness and Q off Gamma at noncollapse, the maximum length of the genuine straight missing-edge return chords VX is strictly below M/sqrt(2). Fix an r with
    max_straight_contact |VX| <= r < M/sqrt(2).
The argument applies to any path family from V to Q, constant at original collapse in the relative case, with ALL its genuine contact chords at length <=r. It does not assume that all possible path families meet this cutoff. Put
    W={(k,X): k in K, X in Gamma, |X-V(k)|<=r},
    G(k,X)=alpha(X)/alpha(V),
    Z_W={X=V}.
This is compact. Contact pasting says the pullback/restriction of G to every such physical contact relation has no relative lift zero on its Z_W subset (in the absolute version, no real lift at all).

All smaller exact-triple configurations in the following proof have diagonal <=sqrt(2)*r<M, including collapse. If their full compact sublevel does not admit the standard relative leg lift, compact component extraction gives a genuinely smaller essential exact-triple family. This is a valid exact-triple descent in the sense of minimal-essential-triple-scale.md, not merely a chord descent. Thus in the case of a minimum essential original triple family at M=M_*, its entire smaller triple sublevel does admit a real leg lift ell_< normalized to zero on collapsed triples. For a general original family, e.g. the whole proper exterior boundary, we treat failure of that sublevel lift as a genuine strict descent below ITS size bound, not necessarily a contradiction to the global minimum M_*.

## 2. Use every square containing a short chord, and retain actual triple equations

Write P=V(k), R=X and v=R-P. There are exactly three Euclidean squares containing both distinct points P,R as vertices. Their other vertex pairs are
    diagonal square:       D_+ = P+(1+i)v/2, D_- = P+(1-i)v/2;
    positive side square:  S_+ = P+i v, T_+ = R+i v;
    negative side square:  S_- = P-i v, T_- = R-i v.
All six are distinct at v!=0 (after normalization P=0,R=1, their real coordinates are 0,1/2,1 and their nonzero imaginary coordinates have the stated signs). At v=0 they all equal P. Define the three closed good loci E_d,E_+,E_- in W where at least one member of the corresponding pair lies in Gamma. They include Z_W. Under square-freeness exactly ONE member of a good square's pair is genuine when v!=0, since both would yield a square. The genuine completion is continuous on each good locus, by uniqueness at noncollapse and coalescence at collapse. This does NOT imply uniqueness across different square interpretations.

Assume the smaller triple lift ell_< exists as in section 1. On E_d let Y be the unique genuine completion. Then the actual triples (P,R,Y) and (R,P,Y), with their genuine diagonals P,R, supply the real relative lift
    l_d=ell_<(P,R,Y)-ell_<(R,P,Y)
of G. This is the previous diagonal contact descent.

On E_e for e=+1 or -1 the genuine third point is either P+e i v or R+e i v. In the first case the true right angle is at P and the true diagonal joins R to P+e i v; set
    l_e=-ell_<(R,P+e i v,P).
In the second case the right angle is at R and the diagonal joins P to R+e i v; set
    l_e=ell_<(P,R+e i v,R).
Both exponentials equal G, since ell_< on a triple (A,B,H) lifts alpha(H)/alpha(A). The diagonal lengths are sqrt(2)|v|<=sqrt(2)r<M. Off Z_W the cases are disjoint relatively clopen, and the formulas extend by zero at Z_W because all actual triple vertices coalesce there and ell_< vanishes at collapse. Thus l_d,l_+,l_- are genuine continuous relative lifts on their respective E_j. In particular every one of the three possible square interpretations individually cannot retain the original obstruction on its good locus at minimum M_*.

The point of the enlarged test is that the two adjacent-vertex formulas give smaller exact triples even when neither of the shorter chord's DIAGONAL completions is genuine. In the straight missing-edge geometry P->Q, the side square with the original inward handedness is exactly the homothetic original square anchored at P. Its two other vertices move along the original genuine leg and genuine diagonal, and either genuine return suffices for a strictly smaller exact triple, not only simultaneous return of both.

## 3. The complete good locus has an exact finite lift-compatibility test

Put E=E_d union E_+ union E_-. It is compact. A real lift on each E_j does NOT automatically paste to a real lift on E. The differences
    delta_{j,k}=l_j-l_k : E_j intersect E_k -> Z
are continuous integer-valued functions with finite images on these compact overlaps, and are zero on Z_W. The following graph criterion makes the remaining issue exact, including disconnected or wild contact sets.

For EACH j choose any finite partition of E_j into relatively clopen nonempty blocks (the one-block partition is allowed; omit empty loci). Make a finite directed multigraph: one vertex for each block B of each label j. For every ordered pair of blocks B,B' with different labels and each integer q attained by l_j-l_k on B intersect B', include an edge B->B' of weight q and its reverse of weight -q. Thus every edge is supported by an ACTUAL common contact configuration; parallel edges can carry different integers. In the relative case add a root vertex *, and zero-weight edges in both directions between * and every block meeting Z_W. In the absolute case omit the root. A finite cycle means a closed walk and its signed weight sum; the graph need not be connected.

For a fixed partition, integer corrections c_B on the blocks can make all lifts l_j+c_B agree on every overlap iff every graph cycle has weight sum zero. Indeed the required equality is c_{B'}-c_B=q on each directed edge. Necessity telescopes around a closed walk. Conversely, if all cycles have weight zero, assign corrections by a path sum from a chosen base vertex in each graph component; independence of path is exactly the cycle condition. In the relative case choose c_*=0 in its component, so corrections on blocks meeting Z_W are zero. The finite corrected lifts paste continuously on the finite closed cover of E, with the prescribed normalization. There is no path selection in the physical parameter relation; the paths here are combinatorial graph paths.

Moreover the converse across all partitions holds: if E admits a continuous (relative or absolute as appropriate) real lift l, then l-l_j is a continuous integer on compact E_j, with finite image. Partition E_j by its integer values, which are clopen. These integer corrections satisfy every edge equation, and the relative normalization on root blocks. Hence a suitable finite clopen partition has ALL cycle weights zero. Consequently
    E has no lift  iff  EVERY finite clopen block partition graph has a nonzero-weight cycle.
In the relative case cycles may run through the root (incompatible prescribed collapse branches); in the absolute case genuine overlap cycles already suffice. This distinguishes an artificial mismatch from a normalization-independent obstruction: the existence of some mismatch for one arbitrary normalization or one coarse partition is not enough.

Each nonzero cycle has at least one edge with q!=0. Such an edge cannot involve the root, and comes from two distinct square interpretations at the SAME genuine short chord. There are at least four distinct genuine points at that witness: the endpoints P,R and one distinct genuine completion from each of two different squares. All its participating exact triples have diagonal <=sqrt(2)r<M. There is a uniform positive lower cutoff on |PR| for nonzero edge weights, independent of the finite partitions: continuity of the finite three l_j and their zero values on Z_W gives a lambda>0 such that |l_j|<1/4 turns on E_j whenever |PR|<lambda. A difference there has absolute value <1/2 and is integer, hence zero. Therefore every nonzero graph cycle has a protected genuine short overlap witness of length >=lambda. This is not a conclusion that all four points form a square; square-freeness excludes two completions in the SAME square, not in two different squares.

The four-contact overlap geometries, up to similarity, swapping the anchor pair and reflection, are exactly the following four possible patterns for P=0,R=1: one diagonal and one side completion on the same half-plane (e.g. (1+i)/2,i); one diagonal and one side completion on opposite half-planes (e.g. (1+i)/2,-i); one completion in each side square at the same anchor (i,-i); or one in each side square at opposite anchors (i,1-i). The two diagonal completions together and two completions of one side square together are excluded by square-freeness. This list is purely geometric; it does not assert any pattern is realized on a globally square-free curve, nor that their lift defects are genuine arc winding indices. The latter would require an additional comparison with the earlier actual paired-return winding calculations.

## 4. A uniform gap across all six candidate completions, OR an actual protected overlap-cycle obstruction

If the appropriate lift on the complete E exists, extend it as a real function to W by Tietze, then principal-correct on an open neighborhood N of E to obtain an exact lift of G there (agreeing with the given lift on E). In the relative case it is zero on Z_W, which lies in E. Put
    g_6(k,X)=min of the six distances dist(D_+,Gamma),dist(D_-,Gamma),
                         dist(S_+,Gamma),dist(T_+,Gamma),
                         dist(S_-,Gamma),dist(T_-,Gamma).
It is continuous and g_6^{-1}(0)=E. Compactness of W gives c>0 with {g_6<c} subset N (if W minus N is empty then any positive c works, and contact pasting immediately contradicts the existence of the lift). Every admissible path family's genuine contact relation must therefore contain a chord with g_6>=c. Otherwise the neighborhood lift contradicts contact pasting. The same c works for every admissible path family, since W and its neighborhood lift are fixed. In particular the actual obstruction can force a genuine returned chord separated by c from ALL six possible third square vertices, rather than only the perpendicular completions of its diagonal square. This assertion is conditional on lift compatibility of E, not on each E_j being individually liftable.

If E has NO appropriate lift, section 3 gives a nonzero cycle for every finite clopen partition graph, with a protected actual short four-contact overlap witness. In the full proper exterior boundary application the absolute obstruction can be used; if E has an absolute lift the six-gap conclusion holds, otherwise the overlap graph needs no collapse root at all. No actual essential exact triple follows merely from an overlap cycle: its nodes are clopen blocks, not necessarily connected physical paths, and its edges identify different triples sharing a chord. A proof of a genuine contact-cycle implication C4b requires the actual planar winding/return comparison, not only this integer bookkeeping.

Thus the correct direct conclusion is:
1. either the smaller actual triple sublevel itself supplies an essential exact triple continuum (leg lift failure);
2. or there is a protected six-vertex gap obstruction for every admissible short path family;
3. or there are persistent nonzero-weight overlap cycles of actual shorter exact triple configurations, with protected four-genuine-contact witnesses of two distinct square interpretations.

At a minimum original M_* the first alternative is impossible by minimality. On the full opposite-exterior proper-degree boundary it would be an actual strict exact-triple descent below that family's maximum length, not a proof of the global minimum contradiction. The relative zero missing-edge and interior-Q branches remain separate.

## 5. Exact next objective, unchanged

The actual third-contact test now includes all square roles of the shortened chord, with a rigorous normalization compatibility criterion. The previous diagonal-only gap test missed possible side-square inheritance; this note repairs that restriction without inventing another scale. To close C4, use the earlier real arc winding and paired return geometry to force the six-vertex gap to disappear OR convert the persistent overlap cycles into an essential smaller ACTUAL triple family (or protected square). The four overlap shapes do not automatically force squares. The finite graph cycle is not an actual connected path of genuine triples and is not yet the disjoint-witness index difference required by C4b/C5. No C4 closure, no universal exact triple descent, and no new scalar Lean lemma claimed. The substantive topology remains paper-level.
